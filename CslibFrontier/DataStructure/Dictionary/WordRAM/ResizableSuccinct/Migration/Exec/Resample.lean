/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.Exec.Witness
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Hash-Seed Resampling Wrapper and Post-Resample Metadata Initialization

Internal distributional combinator `exec_setup_resample_finish`, scratch-clearing stub
`zeroResampleRegsCode`, and shared post-resample `initNewEpochMetaProg` execution helper
`exec_postResample_initMeta` shared by `MigrateFinish`, `MigrateActive`, and `InitFirst`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (CodeExecDist)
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

/-- Zero the 5 scratch registers written by `resampleHashCode` (`5` instructions). -/
noncomputable def zeroResampleRegsCode : SCode rResize :=
  .seq (.op (.const mCur 0)) <|
  .seq (.op (.const mIdx 0)) <|
  .seq (.op (.const mK 0)) <|
  .seq (.op (.const mOne 0))
       (.op (.const mRes 0))

@[simp] theorem not_readsWidth_zeroResampleRegsCode : ¬zeroResampleRegsCode.ReadsWidth := by
  simp [zeroResampleRegsCode, AddressSpace.Op.ReadsWidth]

/-- Every address of the seed window `[base, base + seedWords w₀ b b' 3)` is the leading word
`base` or a limb address `base + 1 + (m + L * j)` of `ReducedKWise.SeedRep`. -/
private theorem seedWindow_cases {base w₀ b b' a : ℕ} (h₁ : base ≤ a)
    (h₂ : a < base + ReducedKWise.seedWords w₀ b b' 3) :
    a = base ∨ ∃ (j : Fin 3) (m : Fin (reducedLimbCount (reducedTrinomialStep w₀ b b'))),
      a = base + 1 + (m.val + reducedLimbCount (reducedTrinomialStep w₀ b b') * j.val) := by
  rcases eq_or_lt_of_le h₁ with rfl | h_gt
  · exact Or.inl rfl
  set L := reducedLimbCount (reducedTrinomialStep w₀ b b')
  have hsw : ReducedKWise.seedWords w₀ b b' 3 = 1 + 3 * L := rfl
  have hoff_lt : a - (base + 1) < 3 * L := by omega
  have hmod := Nat.mod_add_div (a - (base + 1)) L
  exact Or.inr ⟨⟨(a - (base + 1)) / L, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
    ⟨(a - (base + 1)) % L, Nat.mod_lt _ (by omega)⟩, by dsimp only; omega⟩

private theorem zeroResampleRegs_regs (y : SData rResize) (j : Fin rResize) :
    (((((y.set mCur 0).set mIdx 0).set mK 0).set mOne 0).set mRes 0).regs j =
      if j ∈ ([mCur, mIdx, mK, mOne, mRes] : List (Fin rResize)) then 0 else y.regs j := by
  simp only [AddressSpace.Data.set_regs, Function.update_apply, List.mem_cons,
    List.not_mem_nil, or_false]
  grind

theorem zeroResampleRegsCode_exec {w L_peak : ℕ} {y : SData rResize}
    (hyL : y.frontier ≤ L_peak) :
    SingleExec w L_peak zeroResampleRegsCode y 5
      (· = (((((y.set mCur 0).set mIdx 0).set mK 0).set mOne 0).set mRes 0)) := by
  have cst (d : Fin rResize) (u : SData rResize) (hu : u.frontier ≤ L_peak) :=
    SingleExec.const (d := d) (v := 0) (x := u) hu (fits_zero w)
  exact ((cst mCur y hyL).seq_eq ((cst mIdx (y.set mCur 0) hyL).seq_eq
    ((cst mK ((y.set mCur 0).set mIdx 0) hyL).seq_eq
      ((cst mOne (((y.set mCur 0).set mIdx 0).set mK 0) hyL).seq_eq
        (cst mRes ((((y.set mCur 0).set mIdx 0).set mK 0).set mOne 0) hyL))))).mono
          (by omega) (fun _ h => h)

/-- Shared post-resample step executing `.op (.copy mTmpA rMeta)` followed by `wInitNewMeta.code`
from the scratch-zeroed state after `resampleHashCode`, used by both `migrateFinishCode_exec`
(`rMeta = mNewMeta`) and `initFirstFinishCode_exec` (`rMeta = mBase`). -/
theorem exec_postResample_initMeta {U V w N metaBase peakF : ℕ}
    {θ : QuotHashSeed U N} {y_set y_rs : SData rResize} (rMeta : Fin rResize)
    (hr_not : rMeta ∉ ([mCur, mIdx, mK, mOne, mRes] : List (Fin rResize)))
    (hw : 0 < w) (hU : U < 2 ^ w) (hN_pos : 1 ≤ N) (hNU : N ≤ U)
    (hfits_U : Fits w U) (hV : V ≤ 2 ^ w)
    (hy_set_fr : y_set.frontier = peakF)
    (hnm_le_peak : metaBase + offCompItems U w N ≤ peakF)
    (hfit_nm : Fits w (metaBase + offCompItems U w N))
    (hr_meta : y_set.regs rMeta = metaBase)
    (hr_fr : y_set.regs mFr = peakF)
    (hr_nhp : ∀ i : Fin 19, y_set.regs (mNewHp i) =
      mkHashParams w (epochQBits U N) (epochHashB N) (totalMicroBits N) 3 i)
    (hr_ncp : ∀ i : Fin 36, y_set.regs (mNewCp i) = mkCompParams U V w N i)
    (hrs_fr : y_rs.frontier = y_set.frontier) (hrs_b : SingleBounded w y_rs)
    (hrs_seed : ReducedKWise.SeedRep (metaBase + epochHdrWords) (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ y_rs.mem)
    (hrs_mem : ∀ a,
      a < metaBase + epochHdrWords ∨
        metaBase + epochHdrWords +
          ReducedKWise.seedWords (qBits U N) (hashB N) (totalMicroBits N) 3 ≤ a →
      y_rs.mem a = y_set.mem a)
    (hrs_reg : ∀ reg, reg ∉ ([mCur, mIdx, mK, mOne, mRes] : List (Fin rResize)) →
      y_rs.regs reg = y_set.regs reg) :
    let z₀ : SData _ := (((((y_rs.set mCur 0).set mIdx 0).set mK 0).set mOne 0).set mRes 0)
    let d_im := ((mkHashParams w (qBits U N) (hashB N) (totalMicroBits N) 3,
      mkCompParams U V w N), metaBase)
    ∃ z₁ z₂ : SData rResize,
      SingleExec w peakF (.op (.copy mTmpA rMeta)) z₀ 1 (· = z₁) ∧
      SingleExec w peakF (AddressSpace.Code.ofCode () sCanWrite
        (wInitNewMeta.code mFr srcInitNewMeta tmpInitNewMeta)) z₁
        (migFactor * (memoryCost (initNewEpochMetaProg d_im) ⟨y_rs.mem, peakF⟩ + 1)) (· = z₂) ∧
      memoryCost (initNewEpochMetaProg d_im) ⟨y_rs.mem, peakF⟩ ≤ 256 * N + 475 ∧
      ((Memory.spec 0).clientState ⟨y_rs.mem, peakF⟩ (initNewEpochMetaProg d_im)).frontier =
        peakF ∧
      SingleBounded w z₂ ∧
      z₂.frontier = peakF ∧
      z₂.regs mFr = peakF ∧
      z₂.mem = ((Memory.spec 0).clientState ⟨y_rs.mem, peakF⟩ (initNewEpochMetaProg d_im)).mem ∧
      ReducedKWise.Rep (metaBase + epochHdrWords) w (qBits U N) (hashB N) (totalMicroBits N) 3
        θ z₂.mem ∧
      totalSlots N (compGmAt metaBase U w N z₂.mem) = 0 ∧
      slotPotential N (compGmAt metaBase U w N z₂.mem) = 0 ∧
      (∃ s_fix₀ : Memory.State,
        DictStateInv U V (ghostW w) N 0 θ (Dictionary.empty U) s_fix₀ ∧
        FixedCoupled metaBase (metaBase + offCompItems U w N) U V w N s_fix₀ ⟨z₂.mem, peakF⟩) ∧
      MigFrame (fun k => k == 1 || k == 156 || (7 ≤ k.val && k.val ≤ 10) || k == 12) y_set z₂ ∧
      (∀ a, ¬(metaBase + epochHdrWords ≤ a ∧ a < metaBase + offCompItems U w N) →
        z₂.mem a = y_set.mem a) := by
  intro z₀ d_im
  obtain ⟨hsp_le, hsw_le_sp, _, _⟩ :=
    hashSpace_bounds_of_fits_offCompItems hU hNU hfit_nm
  have heh_val : epochHdrWords = 225 := rfl
  have hfz : Fits w 0 := fits_zero w
  have hz₀b : SingleBounded w z₀ := ((((hrs_b.set hfz).set hfz).set hfz).set hfz).set hfz
  have hz₀f : z₀.frontier = peakF := hrs_fr.trans hy_set_fr
  have hz₀_reg (j : Fin rResize)
      (hj : j ∉ ([mCur, mIdx, mK, mOne, mRes] : List (Fin rResize))) :
      z₀.regs j = y_set.regs j :=
    (zeroResampleRegs_regs y_rs j).trans ((ite_eq_right hj).trans (hrs_reg j hj))
  obtain ⟨hex_c1, hz₁b⟩ := SingleExec.copy_bdd mTmpA rMeta metaBase hz₀b hz₀f.le
    ((hz₀_reg rMeta hr_not).trans hr_meta)
  set z₁ := z₀.set mTmpA metaBase
  have hf_z₀ : MigFrame (fun k => (7 ≤ k.val && k.val ≤ 10) || k == 12) y_set z₀ := fun c hc => by
    refine hz₀_reg (mReg c) ?_
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      decide_eq_false_iff_not] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, mCur, mIdx, mK, mOne, mRes,
      mReg_inj]
    refine ⟨?_, ?_, ?_, hc.2, ?_⟩ <;> intro heq <;> subst heq <;> omega
  have hf_1 : MigFrame _ y_set z₁ := hf_z₀.set_right
  have hin_im : z₁.regs ∘ srcInitNewMeta = WordEncoding.encode d_im :=
    (regs_pairSrc
      (regs_pairSrc (regs_hp_eq fun i => (hf_1.newHp rfl i).trans (hr_nhp i))
        (regs_cp_eq fun i => (hf_1.newCp rfl i).trans (hr_ncp i)))
      (regs_reg1_eq mTmpA (by simp [z₁]))).eq
  obtain ⟨hpre_im, hv_im, hc_im, hfr_im, hrep_im, htot_im, hpot_im, h_empty_im, hframe_im⟩ :=
    initNewEpochMetaProg_spec (w := w) (U := U) (V := V) (N := N) (newMetaBase := metaBase)
      (arenaBase := metaBase + offCompItems U w N) (θ_new := θ) (s₀ := ⟨y_rs.mem, peakF⟩)
      hw hN_pos hNU hfits_U hV hnm_le_peak hfit_nm hrs_seed
  obtain ⟨z₂, hex_im, hz₂b, hz₂f, hz₂_fr, hz₂_mem_eq, hs₂_eq, -, hf_im⟩ :=
    execWitness_mig wInitNewMeta factor_wInitNewMeta_le srcInitNewMeta ![] (fun i => Fin.elim0 i)
      tmpInitNewMeta_inj srcInitNewMeta_ne_tmp tmpInitNewMeta_ne_mFr srcInitNewMeta_ne_mFr
      d_im hz₁b le_rfl hz₀f ((hf_1 _ rfl).trans hr_fr) hin_im hpre_im hv_im hfr_im
  have hf_2 := hf_1.trans hf_im
  have hf_2' : MigFrame (fun k => k == 1 || k == 156 || (7 ≤ k.val && k.val ≤ 10) || k == 12)
      y_set z₂ := fun c hc => hf_2 c (by
    simp only [Bool.or_eq_false_iff, List.any_eq_false, List.mem_finRange, true_implies,
      Bool.not_eq_true] at hc ⊢
    exact ⟨⟨⟨hc.1.2, hc.2⟩, hc.1.1.2⟩, hc.1.1.1, fun i => i.elim0⟩)
  have hz₂_not_im : ∀ a, ¬(metaBase + epochHdrWords ≤ a ∧ a < metaBase + offCompItems U w N) →
      z₂.mem a = y_set.mem a := fun a ha =>
    (congrFun hz₂_mem_eq a).trans ((hframe_im a ha).trans (hrs_mem a (by omega)))
  exact ⟨z₁, z₂, hex_c1, hex_im, hc_im, hfr_im, hz₂b, hz₂f, hz₂_fr, hz₂_mem_eq,
    hz₂_mem_eq ▸ hrep_im, hz₂_mem_eq ▸ htot_im, hz₂_mem_eq ▸ hpot_im,
    h_empty_im.imp (fun _ ⟨hi₀, hc₀⟩ => ⟨hi₀, (hz₂f ▸ hs₂_eq) ▸ hc₀⟩),
    hf_2', hz₂_not_im⟩

theorem exec_setup_resample_finish
    {U w N_new metaBase base peakF steps_set finBound : ℕ}
    {setupCode finishCleanCode : SCode rResize} {x y_set : SData rResize}
    {P : QuotHashSeed U N_new → SData rResize → Prop}
    (hw : 0 < w) (hU : U < 2 ^ w) (hNU : N_new ≤ U)
    (hex_set : SingleExec w peakF setupCode x steps_set (· = y_set))
    (hy_set_b : SingleBounded w y_set) (hy_set_fr : y_set.frontier = peakF)
    (hfit_nm : Fits w (metaBase + offCompItems U w N_new))
    (hnm_le_peak : metaBase + offCompItems U w N_new ≤ peakF)
    (hr_hb : y_set.regs mHashBase = metaBase + epochHdrWords)
    (hr_nhp : ∀ j : Fin 19, y_set.regs (mNewHp j) =
      mkHashParams w (qBits U N_new) (hashB N_new) (totalMicroBits N_new) 3 j)
    (hfin_spec : ∀ (θ : QuotHashSeed U N_new) (y_rs : SData rResize),
      y_rs.frontier = y_set.frontier →
      SingleBounded w y_rs →
      ReducedKWise.SeedRep (metaBase + epochHdrWords) (qBits U N_new) (hashB N_new)
        (totalMicroBits N_new) 3 θ y_rs.mem →
      (∀ a, a < metaBase + epochHdrWords ∨
          metaBase + epochHdrWords +
            ReducedKWise.seedWords (qBits U N_new) (hashB N_new) (totalMicroBits N_new) 3 ≤ a →
          y_rs.mem a = y_set.mem a) →
      (∀ j : Fin rResize, j ∉ ([mCur, mIdx, mK, mOne, mRes] : List (Fin rResize)) →
          y_rs.regs j = y_set.regs j) →
      ∃ (z : SData rResize) (stepsClean : ℕ),
        SingleExec w peakF finishCleanCode
          (((((y_rs.set mCur 0).set mIdx 0).set mK 0).set mOne 0).set mRes 0)
          stepsClean (· = z) ∧
        P θ z ∧
        (5 + stepsClean) + inEpochPotential U w N_new base z ≤ finBound) :
    ∃ (zOf : QuotHashSeed U N_new → SData rResize) (T_all : ℝ≥0∞),
      CodeExecDist w
        (.seq setupCode <|
          .seq (resampleHashCode () sCanWrite mHashBase (mNewHp ⟨3, by decide⟩)
                 (mNewHp ⟨2, by decide⟩) (mNewHp ⟨10, by decide⟩) mCur mIdx mK mOne mRes)
               (.seq zeroResampleRegsCode finishCleanCode))
        x (fun _ => peakF) T_all
        ((PMF.uniformOfFintype (QuotHashSeed U N_new)).map zOf) ∧
      (∀ θ, P θ (zOf θ)) ∧
      T_all + (∑' θ, (PMF.uniformOfFintype (QuotHashSeed U N_new)) θ *
          (inEpochPotential U w N_new base (zOf θ) : ℝ≥0∞)) ≤
        ((steps_set + 826 + finBound : ℕ) : ℝ≥0∞) := by
  obtain ⟨hsp_le, hsw_le_sp, hfit_h, hc_lt⟩ :=
    hashSpace_bounds_of_fits_offCompItems hU hNU hfit_nm
  have hsw_le_fr : metaBase + epochHdrWords +
      ReducedKWise.seedWords (qBits U N_new) (hashB N_new) (totalMicroBits N_new) 3 ≤
      y_set.frontier := by
    rw [hy_set_fr]; unfold epochHdrWords; omega
  obtain ⟨μ_rs, hex_rs, hmap_unif, hrs_supp⟩ :=
    resampleHashCode_codeExecDist (w := w) (hw := sCanWrite) (peakBound := fun _ => peakF)
      (w₀ := qBits U N_new) (b := hashB N_new) (b' := totalMicroBits N_new) (k := 3)
      (hashBase := metaBase + epochHdrWords) (x := y_set)
      mResample_nodup (qBits_le_of_le_pow hw hU.le) hc_lt hy_set_b.width_eq.ge
      (fun () => hy_set_fr.le) hsw_le_fr
      (hfit_h.of_le (by omega)) hr_hb
      (by rw [hr_nhp ⟨3, by decide⟩]; rfl)
      (by rw [hr_nhp ⟨2, by decide⟩]; rfl)
      (by rw [hr_nhp ⟨10, by decide⟩]; rfl)
  let extSeed (y : SData rResize) : QuotHashSeed U N_new :=
    ReducedKWise.extractSeed (metaBase + epochHdrWords) (qBits U N_new) (hashB N_new)
      (totalMicroBits N_new) 3 y.mem
  have hcanon_z₀ : ∀ {y₁ y₂ : SData rResize}, y₁ ∈ μ_rs.support → y₂ ∈ μ_rs.support →
      extSeed y₁ = extSeed y₂ →
      (((((y₁.set mCur 0).set mIdx 0).set mK 0).set mOne 0).set mRes 0) =
      (((((y₂.set mCur 0).set mIdx 0).set mK 0).set mOne 0).set mRes 0) := by
    intro y₁ y₂ hy₁ hy₂ heq_seed
    obtain ⟨hfr₁, hwd₁, _, hseed₁, hmem₁, hreg₁⟩ := hrs_supp y₁ hy₁
    obtain ⟨hfr₂, hwd₂, _, hseed₂, hmem₂, hreg₂⟩ := hrs_supp y₂ hy₂
    change ReducedKWise.SeedRep _ _ _ _ _ (extSeed y₁) y₁.mem at hseed₁
    change ReducedKWise.SeedRep _ _ _ _ _ (extSeed y₂) y₂.mem at hseed₂
    rw [heq_seed] at hseed₁
    refine AddressSpace.Data.ext (funext fun j => ?_) (funext fun () =>
      AddressSpace.ext ((hwd₁ ()).trans (hwd₂ ()).symm) ((hfr₁ ()).trans (hfr₂ ()).symm)
        (funext fun a => ?_))
    · rw [zeroResampleRegs_regs, zeroResampleRegs_regs]
      split_ifs with hj
      exacts [rfl, (hreg₁ j hj).trans (hreg₂ j hj).symm]
    · by_cases ha_out :
          a < metaBase + epochHdrWords ∨
            metaBase + epochHdrWords +
              ReducedKWise.seedWords (qBits U N_new) (hashB N_new) (totalMicroBits N_new) 3 ≤ a
      · exact (hmem₁ a ha_out).trans (hmem₂ a ha_out).symm
      rw [not_or, not_lt, not_le] at ha_out
      rcases seedWindow_cases ha_out.1 ha_out.2 with rfl | ⟨j, m, rfl⟩
      · exact hseed₁.1.trans hseed₂.1.symm
      · exact (hseed₁.2 j m).trans (hseed₂.2 j m).symm
  have hex_rep (θ : QuotHashSeed U N_new) : ∃ y_rs ∈ μ_rs.support, extSeed y_rs = θ :=
    (PMF.mem_support_map_iff _ _ _).mp (hmap_unif.symm ▸
      Cslib.Probability.PMF.mem_support_uniformOfFintype θ)
  choose yRep hyRep_supp hyRep_seed using hex_rep
  have hrs_bdd := hex_rs.post_bounded hy_set_b.bdd
  choose zOf stepsClean hfin_res using fun θ =>
    let ⟨hfr_r, hwd_r, _, hseed_r, hmem_r, hreg_r⟩ := hrs_supp _ (hyRep_supp θ)
    hfin_spec θ (yRep θ) (hfr_r ())
      ⟨hrs_bdd _ (hyRep_supp θ), (hwd_r ()).trans hy_set_b.width_eq,
        hy_set_b.frontier_fits.of_le (hfr_r ()).le⟩
      ((hyRep_seed θ).subst (motive := fun s =>
        ReducedKWise.SeedRep _ _ _ _ _ s (SData.mem (yRep θ))) hseed_r) hmem_r hreg_r
  set μ_u := PMF.uniformOfFintype (QuotHashSeed U N_new)
  have hex_tail := CodeExecDist.seq_of_extractSeed (c₂ := .seq zeroResampleRegsCode finishCleanCode)
    extSeed zOf (fun θ => ((5 + stepsClean θ : ℕ) : ℝ≥0∞)) hex_rs hmap_unif fun y_rs hy_rs =>
      CodeExecDist.of_codeExecPeak
        ((zeroResampleRegsCode_exec (((hrs_supp y_rs hy_rs).1 ()).le.trans hy_set_fr.le)).seq_eq
          ((hcanon_z₀ hy_rs (hyRep_supp _) (hyRep_seed _).symm).symm ▸
            (hfin_res (extSeed y_rs)).1))
  have hex_full := (CodeExecDist.of_codeExecPeak hex_set).seq_pure hex_tail
  have hsw_le_163 :
      ReducedKWise.seedWords (qBits U N_new) (hashB N_new) (totalMicroBits N_new) 3 ≤ 163 :=
    (ReducedKWise.seedWords_le _ _ _ 3).trans (by decide)
  have hsum_fin_pot :
      (∑' θ, μ_u θ * ((5 + stepsClean θ : ℕ) : ℝ≥0∞)) +
        (∑' θ, μ_u θ * (inEpochPotential U w N_new base (zOf θ) : ℝ≥0∞)) ≤
        (finBound : ℝ≥0∞) := by
    rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    simp_rw [← mul_add]
    exact Cslib.Probability.PMF.tsum_mul_le_of_forall_le μ_u fun θ => by
      exact_mod_cast (hfin_res θ).2.2
  refine ⟨zOf, _, hex_full, fun θ => (hfin_res θ).2.1, ?_⟩
  rw [add_assoc, add_assoc]
  calc (steps_set : ℝ≥0∞) +
        (((5 * ReducedKWise.seedWords (qBits U N_new) (hashB N_new) (totalMicroBits N_new) 3 +
            11 : ℕ) : ℝ≥0∞) +
          ((∑' θ, μ_u θ * ((5 + stepsClean θ : ℕ) : ℝ≥0∞)) +
            (∑' θ, μ_u θ * (inEpochPotential U w N_new base (zOf θ) : ℝ≥0∞))))
      ≤ (steps_set : ℝ≥0∞) + (((826 : ℕ) : ℝ≥0∞) + (finBound : ℝ≥0∞)) :=
        add_le_add le_rfl (add_le_add (Nat.cast_le.mpr (by omega)) hsum_fin_pot)
    _ = ((steps_set + 826 + finBound : ℕ) : ℝ≥0∞) := by push_cast; rw [add_assoc]


end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
