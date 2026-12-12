/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.Common
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.Stage0
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.Stage1
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.Stage2
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.Stage3
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.Stage4
import CslibFrontier.Tactic.Realize

/-!
# Combined Stage Dispatcher, Epoch Rollover, and `epochTickGenProg`

Dispatches Stages `0 .. 5` via `epochTickStageAllGenProg`, executes epoch-clock rollover via
`epochTickRolloverGenProg`, and proves `realizes_epochTickGen`, `epochTickGenProg_fastStep`, and
`epochTick_isSome_iff`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind)
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

/-- For every `fs` with `fs.rebStage ≤ 5`, `(epochTick c U n_max θ fs).isSome` equals
`epochTickWillSucceed n_max fs`. -/
theorem epochTick_isSome_iff {c U n_max : ℕ} (θ : SeedWhp c U n_max) {fs : FastState}
    (hst_le : fs.rebStage ≤ 5) :
    (epochTick c U n_max θ fs).isSome = epochTickWillSucceed n_max fs := by
  unfold epochTick
  obtain ⟨_, hclk, hs5_iff⟩ := epochTickStage_clk_and_stage5 c U n_max θ hst_le
  dsimp only [epochTickRollover, epochTickWillSucceed]
  rw [hclk]
  by_cases hlt : fs.epochClock + 1 < qEpochWhp n_max
  · simp [Nat.not_le.mpr hlt, hlt]
  · by_cases hs5 : (epochTickStage c U n_max θ fs).rebStage = 5 <;>
      simp [Nat.le_of_not_lt hlt, hlt, hs5, ← hs5_iff]

private def EpochTickPre (w : ℕ) (d : WhpParams × ℕ) (s : Memory.State) : Prop :=
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (dict : State U),
    WhpLargeEnv c U V w₀ n_max w d.2 ∧
    d.1 = mkWhpParams c U V w₀ n_max ∧
    SeedWhpMemRep d.2 c U w₀ n_max θ s.mem ∧
    FastMemRep d.2 c U V w₀ n_max fs s.mem ∧
    CoreFastInv c U V n_max θ fs dict ∧
    ValidEpochStagePreTick c U n_max θ fs

/-- Dispatch Stages `0 .. 5` of `epochTick` (`d = (wp, base)`). -/
@[irreducible] private def epochTickStageAllGenProg :
    WhpParams × ℕ → Memory.Prog Unit
  | (wp, base) => do
    let stg ← readHdrProg (base, hdrRebStage)
    if stg = 0 then
      epochTickStage0GenProg (wp.1, base)
    else if stg = 1 then
      epochTickStage1GenProg (wp.1, base)
    else if stg = 2 then
      epochTickStage2GenProg (wp, base)
    else if stg = 3 then
      epochTickStage3GenProg (wp, base)
    else if stg = 4 then
      epochTickStage4GenProg (wp.1, base)
    else
      pure ()

private theorem realizes_epochTickStageAllGen :
    Realizes .exact epochTickStageAllGenProg WordEncoding.encode WordEncoding.encode
      EpochTickPre (fun _ _ => 0) := by
  let D := WhpParams × ℕ
  let wCore : Wire (fun p : D × ℕ => (p.1.1.1, p.1.2)) :=
    Wire.fst.projFst.projFst.prod Wire.fst.projSnd
  let hCont :=
    (Wire.snd (α := D) (β := ℕ)).branchEqConst 0 (wCore.realizes realizes_epochTickStage0Gen) <|
    (Wire.snd (α := D) (β := ℕ)).branchEqConst 1 (wCore.realizes realizes_epochTickStage1Gen) <|
    (Wire.snd (α := D) (β := ℕ)).branchEqConst 2 (Wire.fst.realizes realizes_epochTickStage2Gen) <|
    (Wire.snd (α := D) (β := ℕ)).branchEqConst 3 (Wire.fst.realizes realizes_epochTickStage3Gen) <|
    (Wire.snd (α := D) (β := ℕ)).branchEqConst 4 (wCore.realizes realizes_epochTickStage4Gen)
      Wire.pureUnit
  refine ((((Wire.snd (α := WhpParams) (β := ℕ)).appConst hdrRebStage realizes_readHdr).bind₀
      hCont).congr fun ⟨_, _⟩ => by
    unfold epochTickStageAllGenProg
    rfl).consequence (fun w ⟨wp, base⟩ s _ _ h => ?_) (fun _ _ => le_rfl)
  obtain ⟨c, U, V, w₀, n_max, θ, fs, dict, henv, heq_wp, hseed, hrep, hcore, hpre⟩ := h
  cases henv.2.2.1
  subst heq_wp
  have hth := henv.2.2.2.1
  have hh := fastMemHdrs hrep
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  have hcp_eq : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  obtain ⟨hst_st, hst_res, _, _⟩ := readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrRebStage) (s := s) (by decide)
  rw [hh.rebStage] at hst_res
  have hf (k : ℕ) (hk : k ≤ 4) : Fits w k := (henv.fits_const (by decide : 4 ≤ 1024)).of_le hk
  refine ⟨⟨henv.fits_const (by decide), henv.fits_hdr_addr (by dsimp only [hdrRebStage]; omega)⟩,
    hf 0 (by decide), ?_⟩
  simp only [hst_st, hst_res, hcp_eq]
  by_cases hs0 : fs.rebStage = 0
  · exact (ite_eq_left hs0).symm ▸ ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hrep, hcore, hs0⟩
  refine (ite_eq_right hs0).symm ▸ ⟨hf 1 (by decide), ?_⟩
  by_cases hs1 : fs.rebStage = 1
  · exact (ite_eq_left hs1).symm ▸
      ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hcore, hpre, hs1⟩
  refine (ite_eq_right hs1).symm ▸ ⟨hf 2 (by decide), ?_⟩
  by_cases hs2 : fs.rebStage = 2
  · exact (ite_eq_left hs2).symm ▸
      ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hcore, hpre, hs2⟩
  refine (ite_eq_right hs2).symm ▸ ⟨hf 3 (by decide), ?_⟩
  by_cases hs3 : fs.rebStage = 3
  · exact (ite_eq_left hs3).symm ▸
      ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hcore, hs3⟩
  refine (ite_eq_right hs3).symm ▸ ⟨hf 4 (by decide), ?_⟩
  by_cases hs4 : fs.rebStage = 4
  · exact (ite_eq_left hs4).symm ▸ ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hrep, hcore, hs4⟩
  · exact (ite_eq_right hs4).symm ▸ trivial

private theorem readHdr_bind_fastStep {c U V w n_max base hdrOff v cost : ℕ}
    {θ : SeedWhp c U n_max} {fs' : FastState} {s : Memory.State}
    {k : ℕ → Memory.Prog Unit}
    (hoff : hdrOff < largeSpaceWhp c U V w n_max) (hval : s.mem (base + hdrOff) = v)
    (hk : memoryCost (k v) s ≤ cost ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s (k v) ∧
      FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s (k v))) :
    let prog := readHdrProg (base, hdrOff) >>= k
    memoryCost prog s ≤ cost + 1 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s prog) := by
  obtain ⟨hst, hres, hmc, hvp⟩ := readHdrProg_spec (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (base := base) (hdrOff := hdrOff)
    (Nat.add_lt_add_left hoff base) (s := s)
  rw [hval] at hres
  dsimp only
  refine ⟨?_, validProg_bind hvp (by simpa only [hst, hres] using hk.2.1), ?_⟩
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hst, hres, hmc, Nat.add_comm 1]
    exact Nat.add_le_add_right hk.1 1
  · rw [clientState_bind, hst, hres]
    exact hk.2.2

private theorem epochTickStageAllGenProg_fastStep {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hcore : CoreFastInv c U V n_max θ fs dict)
    (hpre : ValidEpochStagePreTick c U n_max θ fs)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := epochTickStageAllGenProg (mkWhpParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 2 * cTabWhp c + 32 * hashEvalCostWhp c + 43950 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ (epochTickStage c U n_max θ fs) s s' := by
  have hth := henv.2.2.2.1
  have hh := fastMemHdrs hrep
  have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  dsimp only
  unfold epochTickStageAllGenProg
  simp only [hwp1]
  refine readHdr_bind_fastStep (cost := 2 * cTabWhp c + 32 * hashEvalCostWhp c + 43949)
    (by dsimp [hdrRebStage, largeSpaceWhp]; omega) hh.rebStage ?_
  dsimp only [epochTickStage]
  split_ifs with hs0 hs1 hs2 hs3 hs4
  · exact (epochTickStage0GenProg_fastStep henv hcore hs0 hseed hrep).imp_left fun _ => by omega
  · exact (epochTickStage1GenProg_fastStep henv hcore hpre hs1 hseed hrep).imp_left
      fun _ => by omega
  · exact (epochTickStage2GenProg_fastStep henv hcore hpre hs2 hseed hrep).imp_left
      fun _ => by omega
  · exact (epochTickStage3GenProg_fastStep henv hcore hs3 hseed hrep).imp_left fun _ => by omega
  · exact (epochTickStage4GenProg_fastStep henv hcore hs4 hseed hrep).imp_left fun _ => by omega
  · exact ⟨by simp [memoryCost_pure], validProg_pure _, FastStateStep.refl hseed hrep⟩

private def EpochTickRolloverPre (w : ℕ) (d : WhpCoreParams × ℕ) (s : Memory.State) : Prop :=
  ∃ (c U V w₀ n_max : ℕ) (fs1 : FastState),
    WhpLargeEnv c U V w₀ n_max w d.2 ∧
    d.1 = mkWhpCoreParams c U V w₀ n_max ∧
    FastMemRep d.2 c U V w₀ n_max fs1 s.mem ∧
    (fs1.curEp = 0 ∨ fs1.curEp = 1) ∧
    fs1.epochClock < qEpochWhp n_max

/-- Execute the epoch-clock increment / rollover of `epochTick` when rollover is known to succeed
(`d = (cp, base)`). -/
@[irreducible] private def epochTickRolloverGenProg :
    WhpCoreParams × ℕ → Memory.Prog Unit
  | (cp, base) => do
    let clk ← readHdrProg (base, hdrEpochClock)
    if wpQEpoch cp ≤ clk + 1 then
      let cur ← readHdrProg (base, hdrCurEp)
      writeHdrProg ((base, hdrCurEp), 1 - cur)
      writeHdrProg ((base, hdrEpochClock), 0)
      writeHdrProg ((base, hdrRebStage), 0)
      writeHdrProg ((base, hdrStageCursor), 0)
    else
      writeHdrProg ((base, hdrEpochClock), clk + 1)

private theorem realizes_epochTickRolloverGen :
    Realizes .exact epochTickRolloverGenProg WordEncoding.encode WordEncoding.encode
      EpochTickRolloverPre (fun _ _ => 0) := by
  unfold epochTickRolloverGenProg
  realize [realizes_readHdr, realizes_writeHdr]
  all_goals (
    rcases d with ⟨cp, base⟩; dsimp only at *
    obtain ⟨c, U, V, w₀, n_max, fs1, henv, rfl, hrep, hce_or, hclk_lt⟩ := h
    cases henv.2.2.1; have hth := henv.2.2.2.1
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr
        (by dsimp only [hdrEpochClock, hdrCurEp, hdrRebStage, hdrStageCursor]; omega)
    | (have hh := fastMemHdrs hrep; have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
       have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
       obtain ⟨hck_st, hck_res, _, _⟩ := readHdrProg_large_spec c U V w n_max
         (base := base) (hdrOff := hdrEpochClock) (s := s) (by decide)
       obtain ⟨hce_st, hce_res, _, _⟩ := readHdrProg_large_spec c U V w n_max
         (base := base) (hdrOff := hdrCurEp) (s := s) (by decide)
       rw [hh.epochClock] at hck_res; rw [hh.curEp] at hce_res
       simp only [hck_st, hck_res, hce_st, hce_res] at *
       first | (rcases hce_or with h01 | h01 <;> omega) | exact henv.fits_of_le_n_max (by omega)))

private theorem epochTickRolloverGenProg_fastStep {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {fs1 : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (_hce_or : fs1.curEp = 0 ∨ fs1.curEp = 1)
    (_hclk_lt : fs1.epochClock < qEpochWhp n_max)
    (hroll_ok : qEpochWhp n_max ≤ fs1.epochClock + 1 → fs1.rebStage = 5)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs1 s.mem) :
    let prog := epochTickRolloverGenProg (mkWhpCoreParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    ∃ fs',
      epochTickRollover n_max fs1 = some fs' ∧
      memoryCost prog s ≤ 10 ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      FastStateStep base c U V w n_max θ fs' s s' := by
  have hth := henv.2.2.2.1
  have hh := fastMemHdrs hrep
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
  dsimp only [epochTickRollover]
  unfold epochTickRolloverGenProg
  simp only [wp_large_qEpoch hth]
  by_cases hroll : qEpochWhp n_max ≤ fs1.epochClock + 1
  · rw [ite_eq_left hroll, ite_eq_left (hroll_ok hroll)]
    have hfit_new : Fits w (1 - fs1.curEp) := (henv.fits_const (by decide)).of_le (Nat.sub_le 1 _)
    have hw1 := writeHdrStep (fs := fs1) henv (by dsimp [hdrCurEp]; decide) hfit_new
      (fun h6 => by dsimp [hdrCurEp] at h6; omega) hseed hrep (hdrOff := hdrCurEp)
      (val := 1 - fs1.curEp) (s := s)
    have hwc := seqUnitProg_fastStep hw1
      (writeHdrZero_then (hdrOff := hdrEpochClock) henv (by dsimp [hdrEpochClock]; decide)
        hw1.2.2.2.1 hw1.2.2.2.2.1 fun _ hsd₂ hrp₂ =>
      writeHdrZero_then (hdrOff := hdrRebStage) henv (by dsimp [hdrRebStage]; decide) hsd₂ hrp₂
        fun s₃ hsd₃ hrp₃ =>
      writeHdrZeroStep (hdrOff := hdrStageCursor) henv (by dsimp [hdrStageCursor]; decide)
        hsd₃ hrp₃ (s := s₃))
    refine ⟨_, rfl,
      readHdr_bind_fastStep (cost := 9) (by dsimp [hdrEpochClock]; omega) hh.epochClock ?_⟩
    rw [ite_eq_left hroll]
    exact readHdr_bind_fastStep (cost := 8) (by dsimp [hdrCurEp]; omega) hh.curEp
      ⟨by have := hwc.1; omega, hwc.2.1, hwc.2.2⟩
  · rw [ite_eq_right hroll]
    have hw := writeHdrStep (fs := fs1) henv (by dsimp [hdrEpochClock]; decide)
      (henv.fits_of_le_n_max (by omega)) (fun h6 => by dsimp [hdrEpochClock] at h6; omega)
      hseed hrep (hdrOff := hdrEpochClock) (val := fs1.epochClock + 1) (s := s)
    refine ⟨_, rfl,
      readHdr_bind_fastStep (cost := 9) (by dsimp [hdrEpochClock]; omega) hh.epochClock ?_⟩
    rw [ite_eq_right hroll]
    exact ⟨by have := hw.1; omega, hw.2.1, hw.2.2⟩

/-- Execute `epochTick` when `epochTickWillSucceed n_max fs` holds (`d = (wp, base)`). -/
@[irreducible] def epochTickGenProg : WhpParams × ℕ → Memory.Prog Unit
  | (wp, base) => do
    epochTickStageAllGenProg (wp, base)
    epochTickRolloverGenProg (wp.1, base)

/-- `Realizes .exact` certificate for `epochTickGenProg`. -/
theorem realizes_epochTickGen :
    Realizes .exact epochTickGenProg
      (WordEncoding.encode (α := WhpParams × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (wp, base) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (dict : State U),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          CoreFastInv c U V n_max θ fs dict ∧
          ValidEpochStagePreTick c U n_max θ fs)
      (fun _ _ => 0) := by
  let hRoll := ((Wire.fst (α := WhpParams × ℕ) (β := Unit)).projFst.projFst.prod
    (Wire.fst (α := WhpParams × ℕ) (β := Unit)).projSnd).realizes realizes_epochTickRolloverGen
  refine ((realizes_epochTickStageAllGen.bind₀ hRoll).congr fun ⟨_, _⟩ => ?_).consequence
    (fun w ⟨wp, base⟩ s _ _ h => ?_) (fun _ _ => le_rfl)
  · unfold epochTickGenProg
    rfl
  · refine ⟨h, ?_⟩
    obtain ⟨c, U, V, w₀, n_max, θ, fs, dict, henv, heq_wp, hseed, hrep, hcore, hpre⟩ := h
    cases henv.2.2.1
    subst heq_wp
    have hth := henv.2.2.2.1
    have hcp_eq : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
      simp [mkWhpParams, Nat.not_lt.mpr hth]
    obtain ⟨_, _, hsa_step⟩ :=
      epochTickStageAllGenProg_fastStep henv hcore hpre hseed hrep (s := s)
    obtain ⟨hce1, hclk_eq, _⟩ := epochTickStage_clk_and_stage5 c U n_max θ hcore.rebStage_le
    exact ⟨c, U, V, w, n_max, epochTickStage c U n_max θ fs, henv, hcp_eq, hsa_step.2.2.1,
      hce1 ▸ hcore.curEp_or, hclk_eq ▸ hcore.epochClock_lt⟩

/-- `FastStateStep` specification for `epochTickGenProg`. -/
theorem epochTickGenProg_fastStep {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hcore : CoreFastInv c U V n_max θ fs dict)
    (hpre : ValidEpochStagePreTick c U n_max θ fs)
    (hok : epochTickWillSucceed n_max fs = true)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := epochTickGenProg (mkWhpParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    ∃ fs',
      epochTick c U n_max θ fs = some fs' ∧
      memoryCost prog s ≤ 2 * cTabWhp c + 32 * hashEvalCostWhp c + 43960 ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      FastStateStep base c U V w n_max θ fs' s s' := by
  have hth := henv.2.2.2.1
  have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  obtain ⟨hsa_mc, hsa_vp, hsa_step⟩ :=
    epochTickStageAllGenProg_fastStep henv hcore hpre hseed hrep (s := s)
  set s1 := (Memory.spec 0).clientState s
    (epochTickStageAllGenProg (mkWhpParams c U V w n_max, base))
  set fs1 := epochTickStage c U n_max θ fs
  obtain ⟨hce1, hclk_eq, hs5_iff⟩ :=
    epochTickStage_clk_and_stage5 c U n_max θ hcore.rebStage_le
  have hroll_ok : qEpochWhp n_max ≤ fs1.epochClock + 1 → fs1.rebStage = 5 := fun hge =>
    (of_decide_eq_true hok).elim (fun hlt => absurd (hclk_eq ▸ hge) (not_le.mpr hlt)) hs5_iff.mpr
  obtain ⟨fs', hro_eq, hro_mc, hro_vp, hro_step⟩ :=
    epochTickRolloverGenProg_fastStep (fs1 := fs1) henv (hce1 ▸ hcore.curEp_or)
      (hclk_eq ▸ hcore.epochClock_lt) hroll_ok hsa_step.2.1 hsa_step.2.2.1 (s := s1)
  unfold epochTick epochTickGenProg
  simp only [hwp1]
  refine ⟨fs', hro_eq, ?_, validProg_bind hsa_vp hro_vp, ?_⟩
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
    dsimp only [s1] at hsa_mc hro_mc ⊢; omega
  · rw [clientState_bind]
    exact hsa_step.trans hro_step

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

end
