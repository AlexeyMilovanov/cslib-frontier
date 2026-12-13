/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.Exec.Registers
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.Exec.Witness
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Deterministic Singleton Deletion and Empty-Epoch Collapse (`deleteLastOneCode`)

Compiles singleton deletion (`n = 1 → 1` or `1 → 0`) on `delete u` into the parameter-free
(`¬ReadsWidth`) native `RCode .exact rResize` subroutine `deleteLastOneCode`, proving its `O(1)`
deterministic `RDemonicExec` specification `deleteLastOneCode_demonicExec`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.deleteLastOneCharge`: parameter-free
  `O(1)` deterministic instruction charge for `n = 1` deletion and empty-epoch collapse.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.deleteLastOneCode`: parameter-free
  `RCode .exact rResize` singleton-epoch deletion and empty-header collapse subroutine.

## Main results

* `not_readsWidth_deleteLastOneCode`: `deleteLastOneCode` does not inspect the ambient word width.
* `deleteLastOneCode_demonicExec`: deterministic `RDemonicExec` specification collapsing to the
  8-word empty `CompactedRep` on key match and preserving `CompactedSplitRep` and `inEpochPotential`
  on key miss within `deleteLastOneCharge` instructions.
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

/-- Parameter-free $O(1)$ deterministic instruction charge for `n = 1` deletion and empty-epoch
collapse (`deleteLastOneCode`). -/
noncomputable def deleteLastOneCharge : ℕ :=
  46000 * migFactor + 6500

private noncomputable def deleteLastReadCode : RCode .exact rResize :=
  .seq (loadBlockUpTo mBase mCur mOldHp offHashParams 18 (by decide)) <|
  .seq (loadBlockUpTo mBase mCur mOldCp offCompParams 35 (by decide)) <|
  .seq (.op (.const mCnt 1)) <|
  .seq (.op (.const mFr 0)) <|
  .seq (RCode.ofCode (wItemWords.code mFr srcOldIw tmpOldIw)) <|
  .seq (.op (.exactBin .add mItemBase mBase (mOldCp ⟨34, by decide⟩))) <|
  .seq (.op (.exactBin .add mFr mItemBase mIwOld)) <|
  .seq (.op (.const mZero 0))
       (RCode.ofCode (wReadOldKV.code mFr srcReadOldKV tmpReadOldKV))

private noncomputable def deleteLastHitTailCode : RCode .exact rResize :=
  .seq (.op (.const mZero 0)) <|
  .seq (storeAtOffCode mBase mZero mCur 5) <|
  .seq (storeAtOffCode mBase mZero mCur 6) <|
  .seq (storeAtOffCode mBase mZero mCur 7) <|
  .seq (.op (.const mCur 8)) <|
  .seq (.op (.exactBin .add mCur mBase mCur)) <|
  .seq (.op (.exactBin .sub mK mFr mCur))
       (shrinkCode mK mIdx mZero mOne)

/-- Singleton deletion (`n = 1 → 1` or `1 → 0`) on `delete u`: reconstructs the sole live key
`u₀` at dense slot `0`, and on `u₀ = u` zeros `(N, n, n_init)` at `base + 5..7` and shrinks back
to the 8-word empty header (`¬ReadsWidth`). -/
noncomputable def deleteLastOneCode : RCode .exact rResize :=
  .seq deleteLastReadCode
       (.branch (.eq mU0 mArgU)
         deleteLastHitTailCode
         (.op (.copy mZero mZero)))

private theorem not_readsWidth_deleteLastReadCode : ¬deleteLastReadCode.ReadsWidth := by
  have hb1 := not_readsWidth_loadBlockUpTo mBase mCur mOldHp offHashParams 18 (by decide)
  have hb2 := not_readsWidth_loadBlockUpTo mBase mCur mOldCp offCompParams 35 (by decide)
  simp [deleteLastReadCode, RCode.ReadsWidth, Op.ReadsWidth, Op.exactBin, hb1, hb2]

/-- `deleteLastOneCode` does not inspect the ambient word width `w` (`¬ReadsWidth`). -/
theorem not_readsWidth_deleteLastOneCode : ¬deleteLastOneCode.ReadsWidth := by
  simp [deleteLastOneCode, deleteLastHitTailCode, RCode.ReadsWidth, Op.ReadsWidth, Op.exactBin,
    not_readsWidth_deleteLastReadCode, not_readsWidth_storeAtOffCode,
    shrinkCode_not_readsWidth]

private theorem deleteLastReadCode_exec {U V w N n_init base : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} {x : RData rResize}
    (hx : x.Bounded w) (hev : EpochValid U 1 N)
    (hfr : x.frontier = base + compactedEpochWords U V w N 1)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N 1 n_init θ s_abs
      ⟨x.mem, x.frontier⟩)
    (hbase : x.regs mBase = base) :
    let u₀ := reconstructKeyAt base (base + offCompItems U w N) U V w N 1 θ x.mem 0
    ∃ (y : RData rResize) (steps_r : ℕ),
      RDemonicExec w x.frontier deleteLastReadCode x steps_r (· = y) ∧
      steps_r ≤ 45182 * migFactor + 170 ∧
      y.Bounded w ∧
      y.frontier = x.frontier ∧
      y.regs mFr = x.frontier ∧
      y.regs mBase = base ∧
      y.regs mArgU = x.regs mArgU ∧
      y.regs mU0 = u₀ ∧
      (∀ a, ¬(base + 63 ≤ a ∧ a < base + 225) → y.mem a = x.mem a) := by
  intro u₀
  obtain ⟨hw, hU, hV⟩ := rootHeaderValid_bounds hx hsplit.root_hdr
  obtain ⟨_, h1N, _, hNU⟩ := hev.resolve_left (by simp)
  set off := offCompItems U w N
  set iw := compactedItemWords U V w N 1
  have hfr_eq : x.frontier = base + off + iw := by
    simp [hfr, compactedEpochWords, off, iw, Nat.add_assoc]
  have h225 : 225 ≤ off := le_offCompItems_225 U w N
  have hfit_fr : Fits w x.frontier := hx.frontier_fits
  obtain ⟨x₂, hcont_op, hx₂b, hx₂m, hx₂f, hx₂_hp, hx₂_cp, hf₂⟩ :=
    loadOldParams_exec hx le_rfl hbase hsplit.params_stored (by rw [hfr_eq]; omega)
  obtain ⟨hex_c1, hx₂ab⟩ := RDemonicExec.const_bdd mCnt 1 hx₂b hx₂f.le (by fits)
  obtain ⟨hex_zfr, hx₃b⟩ := RDemonicExec.const_bdd mFr 0 hx₂ab hx₂f.le (fits_zero w)
  set x₃ := (x₂.set mCnt 1).set mFr 0
  have hf_2_3 : MigFrame _ x₂ x₃ := MigFrame.of_set.set_right
  obtain ⟨x₄, hex_iw, hx₄b, hx₄m, hx₄f, -, hx₄_iw, hf₄⟩ :=
    exec_wOldItemWords hx₃b hx₂f.le (by simp [x₃, RData.set]) hw hNU hU hV
      (show Fits w (4 + iw) by fits)
      (fun i => (hf_2_3.oldCp rfl i).trans (hx₂_cp i)) (by simp [x₃, RData.set])
  have hf_2_4 := hf_2_3.trans hf₄
  have hx₄_base : x₄.regs mBase = base := ((hf₂.trans hf_2_4) _ rfl).trans hbase
  let idx34 : Fin 36 := ⟨34, by decide⟩
  obtain ⟨hex_ib, hx₅b⟩ := RDemonicExec.add_bdd mItemBase mBase (mOldCp idx34) (base + off) hx₄b
    (hx₄f.trans hx₂f).le
    (by
      rw [hx₄_base, (hf_2_4.oldCp rfl idx34).trans (hx₂_cp idx34)]
      exact congrArg (base + ·) (cpOffItems_mk U V w N)) (by fits)
  set x₅ := x₄.set mItemBase (base + off)
  obtain ⟨hex_fr, hx₆b⟩ := RDemonicExec.add_bdd mFr mItemBase mIwOld x.frontier hx₅b
    (hx₄f.trans hx₂f).le (by simp [x₅, RData.set, hx₄_iw, hfr_eq, iw]) hfit_fr
  set x₆ := x₅.set mFr x.frontier
  obtain ⟨hex_z, hx₇b⟩ := RDemonicExec.const_bdd mZero 0 hx₆b (hx₄f.trans hx₂f).le (fits_zero w)
  set x₇ := x₆.set mZero 0
  have hf_2_7 : MigFrame _ x₂ x₇ := hf_2_4.set_right.set_right.set_right
  have hx₇m_eq : x₇.mem = x.mem := hx₄m.trans hx₂m
  let d_ro := (((mkHashParams w (qBits U N) (hashB N) (totalMicroBits N) 3,
    mkCompParams U V w N), (base, base + off)), 0)
  have hin_ro : x₇.regs ∘ srcReadOldKV = WordEncoding.encode d_ro :=
    (regs_pairSrc
      (regs_pairSrc
        (regs_pairSrc (regs_hp_eq fun i => (hf_2_7.oldHp rfl i).trans (hx₂_hp i))
          (regs_cp_eq fun i => (hf_2_7.oldCp rfl i).trans (hx₂_cp i)))
        (regs_pairSrc (regs_reg1_eq mBase (((hf₂.trans hf_2_7) _ rfl).trans hbase))
          (regs_reg1_eq mItemBase (by simp [x₇, x₆, x₅, RData.set]))))
      (regs_reg1_eq mZero (by simp [x₇, RData.set]))).eq
  obtain ⟨s_fix, hinv, htot, hcpl⟩ := hsplit.coupled
  obtain ⟨L_b, hb_inv⟩ := hinv.hbucket
  have hslot : SlotStoreInv N (compGmAt base U w N x.mem) := hcpl.gm_eq ▸ hb_inv.hslot
  obtain ⟨hrec_val, _, _⟩ := reconstructKeyAt_spec hsplit.vals_lt hNU hinv hcpl htot
  obtain ⟨hu₀_lt, _, _⟩ := hrec_val 0 zero_lt_one
  obtain ⟨hpre_ro, hvp_ro, hc_ro, hres_ro, hfr_ro, hout_ro⟩ :=
    readOldItemKeyValGenProg_spec (s₀ := ⟨x.mem, x.frontier⟩) hw h1N hNU hsplit.root_hdr.fits_U hV
      le_rfl (by change base + off + iw ≤ x.frontier; rw [hfr_eq]) (by fits) hsplit.hash_rep
      hslot hcpl.tailDenseInv htot zero_lt_one hu₀_lt
  obtain ⟨y, hex_ro, hyb, hyf_eq, hy_fr_reg, hym_ro, -, hout_reg_ro, hf_ro⟩ :=
    execWitness_mig wReadOldKV factor_wReadOldKV_le srcReadOldKV ![158, 159]
      (fun i => by fin_cases i <;> rfl) tmpReadOldKV_inj srcReadOldKV_ne_tmp tmpReadOldKV_ne_mFr
      srcReadOldKV_ne_mFr d_ro hx₇b le_rfl (hx₄f.trans hx₂f) (by simp [x₇, x₆, RData.set])
      hin_ro (hx₇m_eq.symm ▸ hpre_ro)
      (hx₇m_eq.symm ▸ hvp_ro ⟨⟨hx.frontier_fits, hx.mem_fits⟩, Nat.zero_le _⟩)
      (hx₇m_eq.symm ▸ hfr_ro)
  have hf_all := (hf₂.trans hf_2_7).trans hf_ro
  have hc_ro_mul :
      migFactor * (memoryCost (readOldItemKeyValGenProg d_ro) ⟨x₇.mem, x.frontier⟩ + 1) ≤
        migFactor * 45181 :=
    hx₇m_eq.symm ▸ Nat.mul_le_mul_left migFactor (Nat.add_le_add_right hc_ro 1)
  have hex_all :=
    hcont_op (hex_c1.seq_eq (hex_zfr.seq_eq (hex_iw.seq_eq
      (hex_ib.seq_eq (hex_fr.seq_eq (hex_z.seq_eq
        (hex_ro.mono hc_ro_mul (fun _ h => h))))))))
  refine ⟨y, _, hex_all,
    by clear * -; have := one_le_migFactor; rw [Nat.mul_comm migFactor 45181]; omega,
    hyb, hyf_eq, hy_fr_reg,
    (hf_all _ rfl).trans hbase, hf_all _ rfl,
    (hout_reg_ro 0).trans (by rw [hx₇m_eq, hres_ro]; rfl),
    fun a ha => by rw [hym_ro, hx₇m_eq]; exact hout_ro a ha⟩

private theorem deleteLastHitTailCode_exec {U V w N n_init base : ℕ} {x y : RData rResize}
    (hev : EpochValid U 1 N)
    (hfr : x.frontier = base + compactedEpochWords U V w N 1)
    (hhdr : RootHeaderValid U V w N 1 n_init base x.mem)
    (hyb : y.Bounded w)
    (hyf : y.frontier = x.frontier)
    (hy_fr_reg : y.regs mFr = x.frontier)
    (hy_base : y.regs mBase = base)
    (hy_mem : ∀ a, ¬(base + 63 ≤ a ∧ a < base + 225) → y.mem a = x.mem a) :
    ∃ (z : RData rResize) (steps_h : ℕ),
      RDemonicExec w x.frontier deleteLastHitTailCode y steps_h (· = z) ∧
      steps_h ≤ 5830 ∧
      CompactedRep U V w 0 0 0 base (Dictionary.empty U) z ∧
      z.regs mBase = base ∧
      (∀ addr < base, z.mem addr = x.mem addr) := by
  obtain ⟨hw, hU, hV⟩ := rootHeaderValid_bounds hyb
    (rootHeaderValid_congr hhdr fun a ha => hy_mem a (fun h => by omega))
  obtain ⟨_, _, hN4, hNU⟩ := hev.resolve_left (by simp)
  set off := offCompItems U w N
  set iw := compactedItemWords U V w N 1
  have hfr_eq : x.frontier = base + off + iw := by
    simp [hfr, compactedEpochWords, off, iw, Nat.add_assoc]
  have h225 : 225 ≤ off := le_offCompItems_225 U w N
  have hfit_fr : Fits w x.frontier := hyf ▸ hyb.frontier_fits
  obtain ⟨hex_z0, hy₁b⟩ := RDemonicExec.const_bdd mZero 0 hyb hyf.le (fits_zero w)
  set y₁ := y.set mZero 0
  obtain ⟨hex_st5, hy₂b⟩ := storeAtOffCode_exec (rAddr := mBase) (rSrc := mZero) (rTmp := mCur)
    (base := base) (off := 5) (val := 0) hy₁b hyf.le (mReg_ne (by decide)) (mReg_ne (by decide))
    (by simp [y₁, RData.set, hy_base]) (by simp [y₁, RData.set]) (by fits)
    (by change base + 5 < y.frontier; rw [hyf, hfr_eq]; omega)
  set y₂ := (y₁.set mCur (base + 5)).write (base + 5) 0
  obtain ⟨hex_st6, hy₃b⟩ := storeAtOffCode_exec (rAddr := mBase) (rSrc := mZero) (rTmp := mCur)
    (base := base) (off := 6) (val := 0) hy₂b hyf.le (mReg_ne (by decide)) (mReg_ne (by decide))
    (by simp [y₂, y₁, RData.set, RData.write, hy_base])
    (by simp [y₂, y₁, RData.set, RData.write])
    (by fits) (by change base + 6 < y.frontier; rw [hyf, hfr_eq]; omega)
  set y₃ := (y₂.set mCur (base + 6)).write (base + 6) 0
  obtain ⟨hex_st7, hy₄b⟩ := storeAtOffCode_exec (rAddr := mBase) (rSrc := mZero) (rTmp := mCur)
    (base := base) (off := 7) (val := 0) hy₃b hyf.le (mReg_ne (by decide)) (mReg_ne (by decide))
    (by simp [y₃, y₂, y₁, RData.set, RData.write, hy_base])
    (by simp [y₃, y₂, y₁, RData.set, RData.write])
    (by fits) (by change base + 7 < y.frontier; rw [hyf, hfr_eq]; omega)
  set y₄ := (y₃.set mCur (base + 7)).write (base + 7) 0
  have hy₄_base : y₄.regs mBase = base := by
    simp [y₄, y₃, y₂, y₁, RData.set, RData.write, hy_base]
  have hy₄_fr : y₄.regs mFr = x.frontier := by
    simp [y₄, y₃, y₂, y₁, RData.set, RData.write, hy_fr_reg]
  obtain ⟨hex_c8, hy₅b⟩ := RDemonicExec.const_bdd mCur 8 hy₄b hyf.le (by fits)
  set y₅ := y₄.set mCur 8
  obtain ⟨hex_add, hy₆b⟩ := RDemonicExec.add_bdd mCur mBase mCur (base + 8) hy₅b hyf.le
    (by simp [y₅, RData.set, hy₄_base]) (by fits)
  set y₆ := y₅.set mCur (base + 8)
  have hb8_le : base + 8 ≤ x.frontier := by rw [hfr_eq]; omega
  obtain ⟨hex_sub, hy₇b⟩ := RDemonicExec.sub_bdd mK mFr mCur (x.frontier - (base + 8)) hy₆b hyf.le
    (by simpa [y₆, y₅, RData.set, hy₄_fr] using hb8_le)
    (by simp [y₆, y₅, RData.set, hy₄_fr])
  set y₇ := y₆.set mK (x.frontier - (base + 8))
  obtain ⟨hex_sh, hzb, hfr_sub, hz_lt8, hf_sh⟩ :=
    exec_shrink hy₇b (by fits) hyf le_rfl hb8_le (by simp [y₇, RData.set])
  set z := shrinkPost mK mIdx mZero mOne y₇
  have hy₄_lt5 : ∀ a < base + 5, y₄.mem a = x.mem a := fun a ha => by
    update_simp [y₄, y₃, y₂, y₁, RData.write, RData.set]
    exact hy_mem a (fun h => by clear * - ha h; omega)
  have hhdr_z : RootHeaderValid U V w 0 0 0 base z.mem :=
    ⟨hhdr.fits_U, hhdr.pos_U, hhdr.pos_V,
      (hz_lt8 base (by clear * -; omega)).trans
        ((hy₄_lt5 base (by clear * -; omega)).trans hhdr.hdr_U),
      (hz_lt8 (base + 1) (by clear * -; omega)).trans
        ((hy₄_lt5 (base + 1) (by clear * -; omega)).trans hhdr.hdr_V),
      (hz_lt8 (base + 2) (by clear * -; omega)).trans
        ((hy₄_lt5 (base + 2) (by clear * -; omega)).trans hhdr.hdr_w),
      (hz_lt8 (base + 3) (by clear * -; omega)).trans
        ((hy₄_lt5 (base + 3) (by clear * -; omega)).trans hhdr.hdr_keyBits),
      (hz_lt8 (base + 4) (by clear * -; omega)).trans
        ((hy₄_lt5 (base + 4) (by clear * -; omega)).trans hhdr.hdr_valBits),
      (hz_lt8 (base + 5) (by clear * -; omega)).trans
        (by simp [y₇, y₆, y₅, y₄, y₃, y₂, RData.write, RData.set]),
      (hz_lt8 (base + 6) (by clear * -; omega)).trans
        (by simp [y₇, y₆, y₅, y₄, y₃, RData.write, RData.set]),
      (hz_lt8 (base + 7) (by clear * -; omega)).trans
        (by simp [y₇, y₆, y₅, y₄, RData.write, RData.set])⟩
  have hoff_lin : off ≤ 1447 :=
    (offCompItems_le_linear hw hNU hhdr.fits_U).trans (by clear * - hN4; omega)
  have hiw_lin : iw ≤ 4 :=
    (compactedItemWords_le_linear (U := U) (V := V) (w := w) (N := N) (n := 1) hw hU.le hV).trans
      (by decide)
  have hc_sh : 4 * (x.frontier - (base + 8)) + 5 ≤ 5810 := by
    clear * - hfr_eq hoff_lin hiw_lin; omega
  have hex_tail :=
    hex_z0.seq_eq (hex_st5.seq_eq (hex_st6.seq_eq (hex_st7.seq_eq
      (hex_c8.seq_eq (hex_add.seq_eq (hex_sub.seq_eq
        (hex_sh.mono hc_sh (fun _ h => h))))))))
  exact ⟨z, _, hex_tail, by clear * -; omega, compactedRep_empty hzb hfr_sub hhdr_z,
    (hf_sh _ rfl).trans (by simp [y₇, y₆, y₅, RData.set, hy₄_base]),
    fun addr haddr =>
      (hz_lt8 addr (Nat.lt_add_right _ haddr)).trans (hy₄_lt5 addr (Nat.lt_add_right _ haddr))⟩

/-- **Deterministic Singleton Delete (`deleteLastOneCode_demonicExec`):**
From an active singleton epoch (`n = 1`, `EpochValid U 1 N`) at `base` with seed `θ`:
* when `(s_abs u).isSome` (`Function.update s_abs u none = Dictionary.empty U`), `deleteLastOneCode`
  collapses to the 8-word empty `CompactedRep U V w 0 0 0` in `≤ deleteLastOneCharge` steps;
* when `¬(s_abs u).isSome` (`Function.update s_abs u none = s_abs`), `deleteLastOneCode` preserves
  `CompactedSplitRep` with the **same** seed `θ` and unchanged `inEpochPotential` in
  `≤ deleteLastOneCharge` steps. -/
theorem deleteLastOneCode_demonicExec {U V w N n_init base : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (u : Fin U) {x : RData rResize}
    (hx : x.Bounded w) (hev : EpochValid U 1 N)
    (hfr : x.frontier = base + compactedEpochWords U V w N 1)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N 1 n_init θ s_abs
      ⟨x.mem, x.frontier⟩)
    (hbase : x.regs mBase = base)
    (hu_reg : x.regs mArgU = u.val) :
    ∃ (z : RData rResize) (steps : ℕ),
      RDemonicExec w x.frontier deleteLastOneCode x steps (· = z) ∧
      z.Bounded w ∧
      z.regs mBase = base ∧
      (∀ addr < base, z.mem addr = x.mem addr) ∧
      (if (s_abs u).isSome then
        Function.update s_abs u none = Dictionary.empty U ∧
        CompactedRep U V w 0 0 0 base (Dictionary.empty U) z ∧
        steps ≤ deleteLastOneCharge
      else
        Function.update s_abs u none = s_abs ∧
        z.frontier = base + compactedEpochWords U V w N 1 ∧
        CompactedSplitRep base (base + offCompItems U w N) U V w N 1 n_init θ s_abs
          ⟨z.mem, z.frontier⟩ ∧
        inEpochPotential U w N base z = inEpochPotential U w N base x ∧
        steps ≤ deleteLastOneCharge) := by
  obtain ⟨hw, _, _⟩ := rootHeaderValid_bounds hx hsplit.root_hdr
  obtain ⟨_, _, _, hNU⟩ := hev.resolve_left (by simp)
  obtain ⟨s_fix, hinv, htot, hcpl⟩ := hsplit.coupled
  obtain ⟨hrec_val, _, hrec_surj⟩ := reconstructKeyAt_spec hsplit.vals_lt hNU hinv hcpl htot
  obtain ⟨hu₀_lt, hs₀, _⟩ := hrec_val 0 zero_lt_one
  set u₀ := reconstructKeyAt base (base + offCompItems U w N) U V w N 1 θ x.mem 0
  obtain ⟨y, steps_r, hex_r, hc_r, hyb, hyf, hy_fr_reg, hy_base, hy_argu, hy_u0, hy_mem⟩ :=
    deleteLastReadCode_exec hx hev hfr hsplit hbase
  have hf1 := one_le_migFactor
  by_cases hsome : (s_abs u).isSome
  · obtain ⟨d, hd, hd_eq⟩ := hrec_surj u hsome
    obtain rfl : d = 0 := Nat.lt_one_iff.mp hd
    change u₀ = u.val at hd_eq
    have hc_eq : (Cond.eq mU0 mArgU).Holds y.toData := by
      simpa only [Cond.Holds, RData.toData, hy_u0, hy_argu, hu_reg] using hd_eq
    obtain ⟨z, steps_h, hex_h, hc_h, hrep_z, hz_base, hbelow_z⟩ :=
      deleteLastHitTailCode_exec hev hfr hsplit.root_hdr hyb hyf hy_fr_reg hy_base hy_mem
    have hs_empty : Function.update s_abs u none = Dictionary.empty U := funext fun k => by
      by_cases hku : k = u
      · simp [hku, Dictionary.empty]
      · update_simp using Option.not_isSome_iff_eq_none.mp fun hk => by
          obtain ⟨d', hd', hd'_eq⟩ := hrec_surj k hk
          rw [Nat.lt_one_iff.mp hd'] at hd'_eq
          exact hku (Fin.ext (hd'_eq.symm.trans hd_eq))
    refine ⟨z, _, hex_r.seq_eq (RDemonicExec.branch_pos hc_eq hex_h),
      hrep_z.bounded, hz_base, hbelow_z, ?_⟩
    rw [ite_eq_left hsome]
    refine ⟨hs_empty, hrep_z, ?_⟩
    unfold deleteLastOneCharge; omega
  · have hnc_eq : ¬(Cond.eq mU0 mArgU).Holds y.toData := fun h =>
      hsome ((Fin.ext (hy_u0.symm.trans (h.trans (hy_argu.trans hu_reg))) :
        (⟨u₀, hu₀_lt⟩ : Fin U) = u) ▸ hs₀ ▸ rfl)
    have hex_nop := RDemonicExec.copy (B := .exact) (w := w) (L_peak := x.frontier)
      (d := mZero) (s := mZero) (x := y) hyf.le
    set z := y.set mZero (y.regs mZero)
    have hs_same : Function.update s_abs u none = s_abs :=
      Function.update_eq_self_iff.mpr (Option.not_isSome_iff_eq_none.mp hsome).symm
    have hout_scr : ∀ a, (a < base + offScratch ∨ base + epochHdrWords ≤ a) → z.mem a = x.mem a :=
      fun a ha => hy_mem a (by unfold offScratch epochHdrWords at ha; omega)
    refine ⟨z, _, hex_r.seq_eq (RDemonicExec.branch_neg hnc_eq hex_nop),
      hyb.set (hyb.regs_fits mZero), by simp [z, RData.set, hy_base],
      fun addr haddr => hy_mem addr (fun h => by omega), ?_⟩
    rw [ite_eq_right hsome]
    refine ⟨hs_same, hyf.trans hfr, compactedSplitRep_of_scratch_mod hw hsplit hyf hout_scr,
      by simp only [inEpochPotential, compGmAt_eq_of_scratch_mod hw hout_scr], ?_⟩
    unfold deleteLastOneCharge; omega

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
