/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.Exec.MigrateCompactBack
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.Exec.Resample

/-!
# Post-Resample Streaming Rebuild and Compaction (`migrateFinishCode`)

Internal deterministic finish half of `migrateActiveCode` after `resampleHashCode`: clears resample
scratch registers, initializes the new epoch's tables/metadata at `mNewMeta`, streams all `n`
entries from the right-aligned old item suffix (`streamAllItemsProg`), and compacts back to `base`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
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

/-- First half of `migrateFinishCleanCode`: initializes new-epoch table/metadata and streams all
`n` entries from the right-aligned old item suffix into `(mNewMeta, mArena)`. -/
private noncomputable def migrateStreamBuildCode : SCode rResize :=
  .seq (.op (.copy mTmpA mNewMeta)) <|
  .seq (AddressSpace.Code.ofCode () sCanWrite
    (wInitNewMeta.code mFr srcInitNewMeta tmpInitNewMeta)) <|
  .seq (.op (.const mZero 0))
       (AddressSpace.Code.ofCode () sCanWrite (wStreamAll.code mFr srcStreamAll tmpStreamAll))

/-- Deterministic finish body after `zeroResampleRegsCode`. -/
noncomputable def migrateFinishCleanCode : SCode rResize :=
  .seq migrateStreamBuildCode migrateCompactBackCode

/-- Deterministic finish half of `migrateActiveCode` after `resampleHashCode`. -/
@[expose] noncomputable def migrateFinishCode : SCode rResize :=
  .seq zeroResampleRegsCode migrateFinishCleanCode

theorem not_readsWidth_migrateFinishCode : ¬migrateFinishCode.ReadsWidth := by
  simp [migrateFinishCode, migrateFinishCleanCode, migrateStreamBuildCode,
    AddressSpace.Op.ReadsWidth, not_readsWidth_migrateCompactBackCode]

theorem migrateFinishCode_exec {U V w N_old n base : ℕ}
    {θ_old : QuotHashSeed U N_old} {θ_new : QuotHashSeed U (targetCap U n)}
    {s_abs : Dictionary.State U} {x y_set y_rs : SData rResize}
    (hn : 1 ≤ n) (hev : EpochValid U n N_old)
    (hcard : (Dictionary.dom s_abs).card = n)
    (hvals : Dictionary.ValuesBounded V s_abs)
    (hfit_peak : Fits w (base + migratePeakWords U V w N_old n))
    (hy_set_b : SingleBounded w y_set)
    (hy_set_fr : y_set.frontier = base + migratePeakWords U V w N_old n)
    (habi_set : abiPreserved x y_set)
    (hbelow_set : ∀ addr < base, y_set.mem addr = x.mem addr)
    (hhdr_set : RootHeaderValid U V w (targetCap U n) n n (base + offCompItems U w N_old)
      y_set.mem)
    (hpar_set : EpochParamsStored U V w (targetCap U n) (base + offCompItems U w N_old) y_set.mem)
    (hrep_old : ReducedKWise.Rep (base + epochHdrWords) w (qBits U N_old) (hashB N_old)
      (totalMicroBits N_old) 3 θ_old y_set.mem)
    (hcpl_old : ∃ s_fix_old : Memory.State,
      DictStateInv U V (ghostW w) N_old 0 θ_old s_abs s_fix_old ∧
      totalSlots N_old (compGmAt base U w N_old y_set.mem) = n ∧
      FixedCoupled base
        ((base + offCompItems U w N_old + offCompItems U w (targetCap U n)) +
          (migrateArenaWords U V w N_old (targetCap U n) n - compactedItemWords U V w N_old n))
        U V w N_old s_fix_old ⟨y_set.mem, y_set.frontier⟩)
    (hr_base : y_set.regs mBase = base)
    (hr_cnt : y_set.regs mCnt = n)
    (hr_fr : y_set.regs mFr = base + migratePeakWords U V w N_old n)
    (hr_nm : y_set.regs mNewMeta = base + offCompItems U w N_old)
    (hr_off : y_set.regs mOffNew = offCompItems U w (targetCap U n))
    (hr_iwn : y_set.regs mIwNew = compactedItemWords U V w (targetCap U n) n)
    (hr_ar : y_set.regs mArena = base + offCompItems U w N_old + offCompItems U w (targetCap U n))
    (hr_pf : y_set.regs mPeakFront = base + migratePeakWords U V w N_old n)
    (hr_oid : y_set.regs mOldItemDst =
      (base + offCompItems U w N_old + offCompItems U w (targetCap U n)) +
        (migrateArenaWords U V w N_old (targetCap U n) n - compactedItemWords U V w N_old n))
    (hr_ohp : ∀ i : Fin 19, y_set.regs (mOldHp i) =
      mkHashParams w (epochQBits U N_old) (epochHashB N_old) (totalMicroBits N_old) 3 i)
    (hr_ocp : ∀ i : Fin 36, y_set.regs (mOldCp i) = mkCompParams U V w N_old i)
    (hr_nhp : ∀ i : Fin 19, y_set.regs (mNewHp i) =
      mkHashParams w (epochQBits U (targetCap U n)) (epochHashB (targetCap U n))
        (totalMicroBits (targetCap U n)) 3 i)
    (hr_ncp : ∀ i : Fin 36, y_set.regs (mNewCp i) = mkCompParams U V w (targetCap U n) i)
    (hrs_fr : y_rs.frontier = y_set.frontier) (hrs_b : SingleBounded w y_rs)
    (hrs_seed : ReducedKWise.SeedRep (base + offCompItems U w N_old + epochHdrWords)
      (qBits U (targetCap U n)) (hashB (targetCap U n)) (totalMicroBits (targetCap U n)) 3
      θ_new y_rs.mem)
    (hrs_mem : ∀ a,
      (a < base + offCompItems U w N_old + epochHdrWords ∨
        base + offCompItems U w N_old + epochHdrWords +
          ReducedKWise.seedWords (qBits U (targetCap U n)) (hashB (targetCap U n))
            (totalMicroBits (targetCap U n)) 3 ≤ a) →
      y_rs.mem a = y_set.mem a)
    (hrs_reg : ∀ j, j ∉ ([mCur, mIdx, mK, mOne, mRes] : List (Fin rResize)) →
      y_rs.regs j = y_set.regs j) :
    let N_new := targetCap U n
    let peakF := base + migratePeakWords U V w N_old n
    ∃ (z : SData rResize) (steps_clean : ℕ),
      SingleExec w peakF migrateFinishCleanCode
        (((((y_rs.set mCur 0).set mIdx 0).set mK 0).set mOne 0).set mRes 0)
        steps_clean (· = z) ∧
      SingleBounded w z ∧
      z.frontier = base + compactedEpochWords U V w N_new n ∧
      CompactedSplitRep base (base + offCompItems U w N_new) U V w N_new n n θ_new s_abs
        ⟨z.mem, z.frontier⟩ ∧
      abiPreserved x z ∧
      (∀ addr < base, z.mem addr = x.mem addr) ∧
      (5 + steps_clean) + inEpochPotential U w N_new base z ≤
        (93500 * migFactor + 10000) * n := by
  intro N_new peakF
  obtain ⟨hw, hU, hV⟩ := rootHeaderValid_bounds hy_set_b hhdr_set
  obtain ⟨hn_old, _, hNU_old⟩ := epochValid_iff_capacity_bounds.mp hev
  have hnU : n ≤ U := hn_old.trans hNU_old
  obtain ⟨hN_new_pos, hn_new, hN_new_2n, hNU_new⟩ := targetCap_bounds_of_pos hn hnU
  set newMeta := base + offCompItems U w N_old
  set offNew := offCompItems U w N_new
  set iwOld := compactedItemWords U V w N_old n
  set iwNew := compactedItemWords U V w N_new n
  set arenaW := migrateArenaWords U V w N_old N_new n
  set arenaB := newMeta + offNew
  set oldItemDst := arenaB + (arenaW - iwOld)
  have hpeak_raw : base + migratePeakWords U V w N_old n = arenaB + arenaW :=
    base_add_migratePeakWords base U V w N_old n
  have hfit_ar : Fits w (arenaB + arenaW) := hpeak_raw ▸ hfit_peak
  have hfit_nm : Fits w (newMeta + offNew) := hfit_ar.of_le (Nat.le_add_right _ _)
  obtain ⟨z₁, z₂, hex_c1, hex_im, hc_im, hfr_im, hz₂b, hz₂f_eq, hz₂_fr_reg, hz₂_mem_eq,
      hrep_new_im, _, hpot_im, h_empty_im, hf_2, hz₂_not_im⟩ :=
    exec_postResample_initMeta mNewMeta (by simp)
      hw hU hN_new_pos hNU_new hhdr_set.fits_U hV hy_set_fr
      ((Nat.le_add_right _ _).trans hpeak_raw.symm.le) hfit_nm
      hr_nm hr_fr hr_nhp hr_ncp hrs_fr hrs_b hrs_seed hrs_mem hrs_reg
  obtain ⟨hex_z3, hz₃b⟩ := SingleExec.const_bdd mZero 0 hz₂b hz₂f_eq.le (fits_zero w)
  set z₃ := z₂.set mZero 0
  have hf_3 : MigFrame _ y_set z₃ := hf_2.set_right
  let d_sa := (((((mkHashParams w (qBits U N_old) (hashB N_old) (totalMicroBits N_old) 3,
      mkCompParams U V w N_old), (base, oldItemDst)),
    ((mkHashParams w (qBits U N_new) (hashB N_new) (totalMicroBits N_new) 3,
      mkCompParams U V w N_new), (newMeta, arenaB))), 0), n)
  have hin_sa : z₃.regs ∘ srcStreamAll = WordEncoding.encode d_sa :=
    (regs_pairSrc
      (regs_pairSrc
        (regs_pairSrc
          (regs_pairSrc
            (regs_pairSrc (regs_hp_eq fun i => (hf_3.oldHp rfl i).trans (hr_ohp i))
              (regs_cp_eq fun i => (hf_3.oldCp rfl i).trans (hr_ocp i)))
            (regs_pairSrc (regs_reg1_eq mBase ((hf_3 _ rfl).trans hr_base))
              (regs_reg1_eq mOldItemDst ((hf_3 _ rfl).trans hr_oid))))
          (regs_pairSrc
            (regs_pairSrc (regs_hp_eq fun i => (hf_3.newHp rfl i).trans (hr_nhp i))
              (regs_cp_eq fun i => (hf_3.newCp rfl i).trans (hr_ncp i)))
            (regs_pairSrc (regs_reg1_eq mNewMeta ((hf_3 _ rfl).trans hr_nm))
              (regs_reg1_eq mArena ((hf_3 _ rfl).trans hr_ar)))))
        (regs_reg1_eq mZero (by simp [z₃])))
      (regs_reg1_eq mCnt ((hf_3 _ rfl).trans hr_cnt))).eq
  have heh_val : epochHdrWords = 225 := rfl
  obtain ⟨s_fix_old, hinv_old, htot_old, hcpl_old_set⟩ := hcpl_old
  have hz₂_below {a : ℕ} (ha : a < base + offCompItems U w N_old + 225) : z₂.mem a = y_set.mem a :=
    hz₂_not_im a (fun h => absurd ha (not_lt.mpr h.1))
  have hrep_old_z₂ := epochHashRep_congr hrep_old (mem' := z₂.mem) fun a _ hhi =>
    hz₂_below (by have := offCompLM_le_offCompItems U w N_old; omega)
  obtain ⟨hcpl_old_z₂, hgm_old_z₂⟩ := fixedCoupled_of_shift (s₀ := ⟨y_set.mem, y_set.frontier⟩)
    (s₁ := ⟨z₂.mem, peakF⟩) (dstItemBase := oldItemDst) hw hcpl_old_set htot_old
    (fun _ ha => hz₂_below (Nat.lt_of_lt_of_le ha.2 (Nat.le_add_right _ _)))
    (fun j _ => hz₂_not_im (oldItemDst + j) fun h =>
      h.2.not_ge ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have henv_sa : StreamRebuildEnv U V w N_old N_new n base newMeta arenaB θ_old θ_new s_abs
      ⟨z₂.mem, peakF⟩ :=
    ⟨hw, hn, hn_old, hNU_old, hn_new, hNU_new, hhdr_set.fits_U, hV, hvals,
      le_rfl, le_rfl, hpeak_raw.ge, hfit_nm, hrep_old_z₂,
      ⟨s_fix_old, hinv_old, (congrArg (totalSlots N_old) hgm_old_z₂).trans htot_old, hcpl_old_z₂⟩,
      hrep_new_im, hpot_im, h_empty_im⟩
  obtain ⟨hpre_sa, hvp_sa, hc_sa, hfr_sa, hrep_sa, _, hcpl_sa, hlo_sa, hmid_sa⟩ :=
    streamAllItemsProg_spec henv_sa
  obtain ⟨z₄, hex_sa, hz₄b, hz₄f, hz₄_fr, hz₄_mem_eq, hs_z₄_eq, -, hf_sa⟩ :=
    execWitness_mig wStreamAll factor_wStreamAll_le srcStreamAll ![9] (fun i => by fin_cases i; rfl)
      tmpStreamAll_inj srcStreamAll_ne_tmp tmpStreamAll_ne_mFr srcStreamAll_ne_mFr
      d_sa hz₃b le_rfl hz₂f_eq (by simp [z₃, hz₂_fr_reg]) hin_sa hpre_sa
      (hvp_sa ⟨⟨hfit_peak, hz₃b.mem_fits⟩, Nat.zero_le _⟩) hfr_sa
  dsimp only [z₃, SData.set_mem] at hex_sa hz₄_mem_eq hs_z₄_eq
  have hf_4 := hf_3.trans hf_sa
  have hlow_z₄ : ∀ a, newMeta ≤ a ∧ a < newMeta + 63 → z₄.mem a = y_set.mem a := fun a ha => by
    rw [hz₄_mem_eq, hmid_sa a ha]
    exact hz₂_not_im a (fun h => by clear * - ha h heh_val; omega)
  have hhdr_z₄ : RootHeaderValid U V w N_new n n newMeta z₄.mem :=
    rootHeaderValid_congr hhdr_set fun a ha =>
      hlow_z₄ a ⟨ha.1, ha.2.trans_le (Nat.add_le_add_left (by decide) _)⟩
  have hpar_z₄ : EpochParamsStored U V w N_new newMeta z₄.mem :=
    epochParamsStored_congr hpar_set hlow_z₄
  obtain ⟨z, steps_back, hex_back, hc_back, hzb, hzf, hsplit_z, hgm_z, habi_4z, hbelow_4z⟩ :=
    migrateCompactBackCode_exec hw hn hev hNU_new hN_new_2n hcard hvals hfit_peak hpeak_raw
      hz₄b hz₄f hz₄_fr ((hf_4 _ rfl).trans hr_nm) ((hf_4 _ rfl).trans hr_base)
      ((hf_4 _ rfl).trans hr_off) ((hf_4 _ rfl).trans hr_ar)
      ((hf_4 _ rfl).trans hr_iwn) ((hf_4 _ rfl).trans hr_pf)
      hhdr_z₄ hpar_z₄ (hz₄_mem_eq ▸ hrep_sa)
      (hcpl_sa.imp fun _ ⟨hi', hc'⟩ => ⟨hi', (hz₄f ▸ hs_z₄_eq) ▸ hc'⟩)
  have hc_im_mul := Nat.mul_le_mul_left migFactor
    ((Nat.add_le_add_right hc_im 1).trans
      (by clear * - hc_im hN_new_2n; omega : _ ≤ 512 * n + 476))
  have hpot_le : inEpochPotential U w N_new base z ≤
      (98 * migFactor) * slotPotential N_new (compGmAt newMeta U w N_new z₄.mem) := by
    rw [inEpochPotential, hgm_z]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 98 inEpochFactor_le_migFactor)
  have hsa_pot : migFactor * (memoryCost (streamAllItemsProg d_sa) ⟨z₂.mem, peakF⟩ + 1) +
      inEpochPotential U w N_new base z ≤ (90540 * migFactor) * n + migFactor := by
    have hmul := hz₄_mem_eq ▸ Nat.mul_le_mul_left migFactor hc_sa
    dsimp only [d_sa, oldItemDst, arenaW, iwOld]
    clear * - hmul hpot_le
    simp only [mul_add, mul_one, mul_assoc, Nat.mul_left_comm migFactor] at hmul hpot_le ⊢
    omega
  have hex_clean :=
    (hex_c1.seq_eq ((hex_im.mono hc_im_mul fun _ h => h).seq_eq (hex_z3.seq_eq hex_sa))).seq_eq
      hex_back
  refine ⟨z, _, hex_clean, hzb, hzf, hsplit_z,
    abiPreserved_trans habi_set (abiPreserved_trans (hf_4.abi rfl) habi_4z),
    fun addr haddr => ?_, ?_⟩
  · exact (hbelow_4z addr haddr).trans <| (congrFun hz₄_mem_eq addr).trans <|
      (hlo_sa addr (Nat.lt_add_right _ haddr)).trans <|
      (hz₂_below (Nat.lt_add_right _ (Nat.lt_add_right _ haddr))).trans <| hbelow_set addr haddr
  · have hmn := Nat.le_mul_of_pos_right migFactor hn
    have hf1 := one_le_migFactor
    dsimp only [peakF] at hsa_pot
    clear * - hsa_pot hc_back hn hmn hf1
    simp only [mul_add, add_mul, mul_assoc, Nat.mul_left_comm migFactor] at hsa_pot hc_back ⊢
    omega


end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
