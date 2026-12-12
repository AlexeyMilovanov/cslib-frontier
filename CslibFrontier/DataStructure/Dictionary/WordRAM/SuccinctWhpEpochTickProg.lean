/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelTick.FastInsert
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.Tick
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.CheckOk

/-!
# Global Epoch Ticks and Fast-Mode Step `Memory.Prog` Subroutines

This module exports the parameter-free combined fast-mode operation dispatcher
`fastStepPureGenProg`, its `Realizes .exact` certificate `realizes_fastStepPureGen`, and the
`c`-only cost and `FastStateStep` bound `fastStepPureGenProg_spec` for `SuccinctWhpModel.State`.

The underlying global deamortized epoch-rebuild subroutines and proofs live under
`CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal` (built on
shared header and step combinators in `Internal.Common`):

1. `Internal.RebScan` (`rebScanLoopGenProg`): `16`-coordinate Stage-2 candidate-salt scan loop
   via `Realizes.iterate₀`, refining `rebScanSteps c U n_max θ b 16 fs` in `O_c(1)` worst-case
   `memoryCost`.
2. `Internal.Stage0` .. `Internal.Stage4` and `Internal.Tick` (`epochTickGenProg`): Stage `0 .. 5`
   deamortization and epoch rollover, refining `epochTick c U n_max θ fs = some fs'` whenever
   `epochTickWillSucceed n_max fs` holds.
3. `Internal.CheckOk` (`checkEpochTickOkGenProg`) and this module (`fastStepPureGenProg`): `O(1)`
   read-only rollover pre-check and combined `fastQuery` / `fastDelete` / `fastInsert` +
   `epochTick` execution, guaranteeing `clientState s prog = s` whenever
   `fastStepPure c U n_max θ fs op = none`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fastStepPureGenProg`, `fastOpCostWhp`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fastStepPureGen`,
  `fastStepPureGenProg_spec`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- `c`-only worst-case `memoryCost` bound for a fast-mode operation (`fastStepPureGenProg`). -/
@[expose] def fastOpCostWhp (c : ℕ) : ℕ :=
  32 * cTabWhp c + 73 * hashEvalCostWhp c + 90000

/-- Combined fast-mode operation dispatcher (`d = ((wp, base), (opTag, (u_val, v_val)))`),
returning `(1, encodeOptRes res)` when `fastStepPure = some (fs', res)` and `(0, (0, 0))` without
mutating memory when `fastStepPure = none`. -/
@[irreducible] def fastStepPureGenProg :
    (WhpParams × ℕ) × (ℕ × (ℕ × ℕ)) → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((wp, base), (opTag, (u_val, v_val))) => do
    let z0 ← pure 0
    let z1 ← pure 1
    let tickOk ← checkEpochTickOkGenProg (wp.1, base)
    if tickOk = z1 then
      if opTag = z0 then
        let res ← fastQueryGenProg ((wp, base), u_val)
        let _ ← epochTickGenProg (wp, base)
        pure (z1, res)
      else if opTag = z1 then
        let insOk ← fastInsertGenProg (((wp, base), u_val), v_val)
        if insOk = z1 then
          let _ ← epochTickGenProg (wp, base)
          pure (z1, (z0, z0))
        else
          pure (z0, (z0, z0))
      else
        let _ ← fastDeleteGenProg ((wp, base), u_val)
        let _ ← epochTickGenProg (wp, base)
        pure (z1, (z0, z0))
    else
      pure (z0, (z0, z0))

theorem realizes_fastStepPureGen :
    Realizes .exact fastStepPureGenProg
      (WordEncoding.encode (α := (WhpParams × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w ((wp, base), (opTag, (u_val, v_val))) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (dict : State U)
            (op : Dynamic.Op U),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          ValidFastState c U V n_max θ fs dict ∧
          Dynamic.valid V n_max dict op ∧
          encodeOpWhp op = (opTag, (u_val, v_val)))
      (fun _ _ => 0) := by
  let D0 := (WhpParams × ℕ) × (ℕ × (ℕ × ℕ))
  let D1 := D0 × ℕ
  let D2 := D1 × ℕ
  let D3 := D2 × ℕ
  have h_all := by
    let sWpBase : Wire (fun d : D3 => d.1.1.1.1) := Wire.id.liftFst.liftFst.liftFst.liftFst
    let sOpTag : Wire (fun d : D3 => d.1.1.1.2.1) :=
      Wire.id.liftFst.liftSnd.liftFst.liftFst.liftFst
    let sU : Wire (fun d : D3 => d.1.1.1.2.2.1) :=
      Wire.id.liftFst.liftSnd.liftSnd.liftFst.liftFst.liftFst
    let sV : Wire (fun d : D3 => d.1.1.1.2.2.2) :=
      Wire.id.liftSnd.liftSnd.liftSnd.liftFst.liftFst.liftFst
    let sZ0 : Wire (fun d : D3 => d.1.1.2) := Wire.id.liftSnd.liftFst.liftFst
    let sZ1 : Wire (fun d : D3 => d.1.2) := Wire.id.liftSnd.liftFst
    let sTick : Wire (fun d : D3 => d.2) := Wire.id.liftSnd
    let hq := ((sWpBase.prod sU).realizes realizes_fastQueryGen).bind₀
      ((sWpBase.liftFst.realizes realizes_epochTickGen).bind₀
        ((sZ1.liftFst.liftFst.prod (Wire.id.liftFst.liftSnd.liftFst.prod
          Wire.id.liftSnd.liftSnd.liftFst)).pureWire))
    let hi := (((sWpBase.prod sU).prod sV).realizes realizes_fastInsertGen).bind₀
      (Wire.branchEq Wire.id.liftSnd sZ1.liftFst
        ((sWpBase.liftFst.realizes realizes_epochTickGen).bind₀
          ((sZ1.liftFst.liftFst.prod (sZ0.liftFst.liftFst.prod sZ0.liftFst.liftFst)).pureWire))
        ((sZ0.liftFst.prod (sZ0.liftFst.prod sZ0.liftFst)).pureWire))
    let hd := ((sWpBase.prod sU).realizes realizes_fastDeleteGen).bind₀
      ((sWpBase.liftFst.realizes realizes_epochTickGen).bind₀
        ((sZ1.liftFst.liftFst.prod (sZ0.liftFst.liftFst.prod sZ0.liftFst.liftFst)).pureWire))
    let hBody := Wire.branchEq sTick sZ1
      (Wire.branchEq sOpTag sZ0 hq (Wire.branchEq sOpTag sZ1 hi hd))
      ((sZ0.prod (sZ0.prod sZ0)).pureWire)
    let sChk : Wire (fun d : D2 => (d.1.1.1.1.1, d.1.1.1.2)) :=
      (Wire.id.liftFst.liftFst.liftFst.liftFst.liftFst).prod
        (Wire.id.liftSnd.liftFst.liftFst.liftFst)
    exact ((Wire.pureConst (ε := D0) 0).bind₀_of_run
      ((Wire.pureConst (ε := D1) 1).bind₀_of_run
        ((sChk.realizes realizes_checkEpochTickOkGen).bind₀ hBody)
        (fun _ _ => 1) (fun _ s => s) (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ _ => 0) (fun _ s => s) (fun _ _ => rfl) (fun _ _ => rfl)).congr
        (p' := fastStepPureGenProg) fun d => by
          rcases d with ⟨⟨wp, base⟩, ⟨opTag, ⟨u_val, v_val⟩⟩⟩
          unfold fastStepPureGenProg
          rfl
  refine h_all.consequence ?_ (fun _ _ => le_rfl)
  intro w d s _ _ h
  rcases d with ⟨⟨wp, base⟩, ⟨opTag, ⟨u_val, v_val⟩⟩⟩
  obtain ⟨c, U, V, _, n_max, θ, fs, dict, op, henv, rfl, hseed, hrep, hv, hval_op, hop_enc⟩ := h
  cases henv.2.2.1
  have hth := henv.2.2.2.1
  have hnU := henv.2.2.2.2.1
  have hcp_eq : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  obtain ⟨hck_st, hck_res, _, _⟩ := checkEpochTickOkGenProg_spec henv hv.curEp_or hrep (s := s)
  refine ⟨henv.fits_const (by decide), henv.fits_const (by decide), ?_, ?_⟩
  · dsimp only
    rw [hcp_eq]
    exact ⟨c, U, V, w, n_max, fs, henv, rfl, hrep, hv.curEp_or, hv.epochClock_lt⟩
  · dsimp only
    rw [hcp_eq, hck_st, hck_res]
    cases epochTickWillSucceed n_max fs
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one]
    · simp only [↓reduceIte]
      rcases op with u | ⟨u, v⟩ | u
      · obtain ⟨rfl, rfl, rfl⟩ := hop_enc
        simp only [↓reduceIte]
        obtain ⟨hfq_st, _, _, _⟩ := fastQueryGenProg_spec henv hseed hrep hv u (s := s)
        refine ⟨⟨⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv⟩,
          wp_large_U hth ▸ u.isLt⟩, ?_, trivial⟩
        rw [hfq_st]
        exact ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv.toCore,
          hv.stage_valid.toPreTick⟩
      · obtain ⟨rfl, rfl, rfl⟩ := hop_enc
        simp only [one_ne_zero, ↓reduceIte]
        obtain ⟨_, _, hfi_m⟩ := fastInsertGenProg_spec henv hseed hrep hv u hval_op.2 (s := s)
        refine ⟨⟨⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv⟩,
          wp_large_U hth ▸ u.isLt, wp_large_V hth ▸ hval_op.2⟩, ?_⟩
        cases hins : fastInsert c U n_max θ fs u v_val with
        | none =>
          rw [hins] at hfi_m
          simp only [hfi_m.1, zero_ne_one, ↓reduceIte]
        | some fs1 =>
          rw [hins] at hfi_m
          obtain ⟨hcore1, _, hst1, _⟩ := hv.fastInsert_spec hnU hval_op hins
          simp only [hfi_m.1, ↓reduceIte]
          exact ⟨⟨c, U, V, w, n_max, θ, fs1, (Dynamic.step dict (.insert u v_val)).1,
            henv, rfl, hfi_m.2.2.1, hfi_m.2.2.2.1, hcore1, hst1.toPreTick⟩, trivial⟩
      · obtain ⟨rfl, rfl, rfl⟩ := hop_enc
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        obtain ⟨_, _, hfd_step⟩ := fastDeleteGenProg_fastStep henv hseed hrep hv u (s := s)
        obtain ⟨hcore1, _, hpre1, _⟩ := hv.fastDelete_spec u
        exact ⟨⟨⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv⟩,
          wp_large_U hth ▸ u.isLt⟩,
          ⟨c, U, V, w, n_max, θ, fastDelete c U n_max θ fs u,
            (Dynamic.step dict (.delete u)).1, henv, rfl,
            hfd_step.2.1, hfd_step.2.2.1, hcore1, hpre1⟩, trivial⟩

private theorem epochTick_eq_none_of_false {c U n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} (hle : fs.rebStage ≤ 5) (hnot : epochTickWillSucceed n_max fs = false) :
    epochTick c U n_max θ fs = none := by
  simp [← Option.not_isSome_iff_eq_none, epochTick_isSome_iff θ hle, hnot]

private theorem fastStepPure_notOk_tail {c U V w n_max base : ℕ} {s : Memory.State}
    {fs : FastState} {pThen : Memory.Prog (ℕ × (ℕ × ℕ))}
    (hnot : epochTickWillSucceed n_max fs = false)
    (hck_st : (Memory.spec 0).clientState s
      (checkEpochTickOkGenProg (mkWhpCoreParams c U V w n_max, base)) = s)
    (hck_res : (Memory.spec 0).clientResult s
      (checkEpochTickOkGenProg (mkWhpCoreParams c U V w n_max, base)) =
      (if epochTickWillSucceed n_max fs then 1 else 0))
    (hck_mc : memoryCost (checkEpochTickOkGenProg (mkWhpCoreParams c U V w n_max, base)) s ≤ 5)
    (hck_vp : ValidProg w (base + largeSpaceWhp c U V w n_max) s
      (checkEpochTickOkGenProg (mkWhpCoreParams c U V w n_max, base))) :
    let prog := checkEpochTickOkGenProg (mkWhpCoreParams c U V w n_max, base) >>= fun tickOk =>
      if tickOk = 1 then pThen else pure (0, (0, 0))
    memoryCost prog s ≤ 32 * cTabWhp c + 73 * hashEvalCostWhp c + 90000 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (Memory.spec 0).clientResult s prog = (0, (0, 0)) ∧
    (Memory.spec 0).clientState s prog = s := by
  simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hck_res
  have hCheck := bind_of_readOnly hck_st hck_res hck_vp
  dsimp only
  rw [(hCheck _ _).1, (hCheck _ _).2.1, (hCheck _ _).2.2.1, (hCheck _ _).2.2.2]
  simp only [zero_ne_one, ↓reduceIte, memoryCost_pure, Nat.add_zero]
  exact ⟨hck_mc.trans (by omega), validProg_pure _, rfl, rfl⟩

private theorem fastStepPure_ok_bind {c U V w n_max base : ℕ} {s : Memory.State}
    {fs : FastState} {pThen : Memory.Prog (ℕ × (ℕ × ℕ))}
    (hok : epochTickWillSucceed n_max fs = true)
    (hck_st : (Memory.spec 0).clientState s
      (checkEpochTickOkGenProg (mkWhpCoreParams c U V w n_max, base)) = s)
    (hck_res : (Memory.spec 0).clientResult s
      (checkEpochTickOkGenProg (mkWhpCoreParams c U V w n_max, base)) =
      (if epochTickWillSucceed n_max fs then 1 else 0))
    (hck_vp : ValidProg w (base + largeSpaceWhp c U V w n_max) s
      (checkEpochTickOkGenProg (mkWhpCoreParams c U V w n_max, base))) :
    let prog := checkEpochTickOkGenProg (mkWhpCoreParams c U V w n_max, base) >>= fun tickOk =>
      if tickOk = 1 then pThen else pure (0, (0, 0))
    (Memory.spec 0).clientState s prog = (Memory.spec 0).clientState s pThen ∧
    (Memory.spec 0).clientResult s prog = (Memory.spec 0).clientResult s pThen ∧
    memoryCost prog s =
      memoryCost (checkEpochTickOkGenProg (mkWhpCoreParams c U V w n_max, base)) s +
        memoryCost pThen s ∧
    (ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ↔
      ValidProg w (base + largeSpaceWhp c U V w n_max) s pThen) := by
  simp only [hok, ↓reduceIte] at hck_res
  have hCheck := bind_of_readOnly hck_st hck_res hck_vp
  dsimp only
  rw [(hCheck _ _).1, (hCheck _ _).2.1, (hCheck _ _).2.2.1, (hCheck _ _).2.2.2]
  simp only [↓reduceIte, and_self]

private theorem fastStepPure_tick_tail {c U V w n_max base C : ℕ} {θ : SeedWhp c U n_max}
    {fs fs' : FastState} {s s1 : Memory.State} {res : Option ℕ}
    (hstep_pre : FastStateStep base c U V w n_max θ fs s s1)
    (het_mc : memoryCost (epochTickGenProg (mkWhpParams c U V w n_max, base)) s1 ≤ C)
    (het_vp : ValidProg w (base + largeSpaceWhp c U V w n_max) s1
      (epochTickGenProg (mkWhpParams c U V w n_max, base)))
    (het_step : FastStateStep base c U V w n_max θ fs' s1
      ((Memory.spec 0).clientState s1 (epochTickGenProg (mkWhpParams c U V w n_max, base)))) :
    let tail := epochTickGenProg (mkWhpParams c U V w n_max, base) >>=
      fun _ => pure (1, encodeOptRes res)
    memoryCost tail s1 ≤ C ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s1 tail ∧
    (Memory.spec 0).clientResult s1 tail = (1, encodeOptRes res) ∧
    FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s1 tail) := by
  refine ⟨by simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_pure]; omega,
    validProg_bind het_vp (validProg_pure _),
    by simp only [clientResult_bind, clientResult_pure_whp], ?_⟩
  rw [clientState_bind, clientState_pure_whp]
  exact hstep_pre.trans het_step

theorem fastStepPureGenProg_spec {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hv : ValidFastState c U V n_max θ fs dict)
    {op : Dynamic.Op U} (hval_op : Dynamic.valid V n_max dict op) :
    let prog := fastStepPureGenProg ((mkWhpParams c U V w n_max, base), encodeOpWhp op)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ fastOpCostWhp c ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    match fastStepPure c U n_max θ fs op with
    | some (fs', res) =>
      (Memory.spec 0).clientResult s prog = (1, encodeOptRes res) ∧
      FastStateStep base c U V w n_max θ fs' s s'
    | none =>
      (Memory.spec 0).clientResult s prog = (0, (0, 0)) ∧
      s' = s := by
  have hwp1 := mkWhpParams_fst c U V w n_max
  obtain ⟨hck_st, hck_res, hck_mc, hck_vp⟩ :=
    checkEpochTickOkGenProg_spec henv hv.curEp_or hrep (s := s)
  dsimp only [fastOpCostWhp]
  unfold fastStepPureGenProg
  cases op with
  | query u =>
    simp only [encodeOpWhp, fastStepPure, hwp1, pure_bind, ↓reduceIte]
    by_cases hok : epochTickWillSucceed n_max fs = true
    · obtain ⟨hst_b, hres_b, hmc_b, hvp_b⟩ := fastStepPure_ok_bind hok hck_st hck_res hck_vp
      rw [hst_b, hres_b, hmc_b, hvp_b]
      obtain ⟨hfq_st, hfq_res, hfq_mc, hfq_vp⟩ :=
        fastQueryGenProg_spec henv hseed hrep hv u (s := s)
      obtain ⟨fs', het_eq, het_mc, het_vp, het_step⟩ :=
        epochTickGenProg_fastStep henv hv.toCore hv.stage_valid.toPreTick hok hseed hrep (s := s)
      rw [het_eq]
      have hQuery := bind_of_readOnly hfq_st
        (show _ = encodeOptRes (fastQuery c U n_max θ fs u) from
          hfq_res.trans (by cases fastQuery c U n_max θ fs u <;> rfl)) hfq_vp
      rw [(hQuery _ _).1, (hQuery _ _).2.1, (hQuery _ _).2.2.1, (hQuery _ _).2.2.2]
      obtain ⟨hmc_t, hvp_t, hres_t, hstep_t⟩ := fastStepPure_tick_tail
        (FastStateStep.refl hseed hrep) het_mc het_vp het_step (res := fastQuery c U n_max θ fs u)
      exact ⟨by omega, hvp_t, hres_t, hstep_t⟩
    · have hnot : epochTickWillSucceed n_max fs = false := Bool.eq_false_iff.mpr hok
      rw [epochTick_eq_none_of_false hv.rebStage_le hnot]
      exact fastStepPure_notOk_tail hnot hck_st hck_res hck_mc hck_vp
  | insert u v =>
    simp only [encodeOpWhp, fastStepPure, hwp1, pure_bind, one_ne_zero, ↓reduceIte]
    by_cases hok : epochTickWillSucceed n_max fs = true
    · obtain ⟨hst_b, hres_b, hmc_b, hvp_b⟩ := fastStepPure_ok_bind hok hck_st hck_res hck_vp
      rw [hst_b, hres_b, hmc_b, hvp_b]
      obtain ⟨hfi_mc, hfi_vp, hfi_m⟩ :=
        fastInsertGenProg_spec henv hseed hrep hv u hval_op.2 (s := s)
      cases hins : fastInsert c U n_max θ fs u v with
      | none =>
        rw [hins] at hfi_m
        have hInsert := bind_of_readOnly hfi_m.2 hfi_m.1 hfi_vp
        rw [(hInsert _ _).1, (hInsert _ _).2.1, (hInsert _ _).2.2.1, (hInsert _ _).2.2.2]
        simp only [zero_ne_one, ↓reduceIte, memoryCost_pure]
        exact ⟨by omega, validProg_pure _, rfl, rfl⟩
      | some fs1 =>
        rw [hins] at hfi_m
        dsimp only
        obtain ⟨hcore1, _, hst1, _⟩ := hv.fastInsert_spec henv.2.2.2.2.1 hval_op hins
        obtain ⟨fs', het_eq, het_mc, het_vp, het_step⟩ :=
          epochTickGenProg_fastStep henv hcore1 hst1.toPreTick
            ((epochTickWillSucceed_fastInsert hv hins).trans hok) hfi_m.2.2.1 hfi_m.2.2.2.1
        rw [het_eq]
        obtain ⟨hmc_t, hvp_t, hres_t, hstep_t⟩ :=
          fastStepPure_tick_tail hfi_m.2 het_mc het_vp het_step (res := none)
        refine ⟨?_, validProg_bind hfi_vp (by simpa only [hfi_m.1, ↓reduceIte, encodeOptRes]
            using hvp_t), ?_, ?_⟩
        · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hfi_m.1, ↓reduceIte,
            memoryCost_pure]
          omega
        · rw [clientResult_bind, hfi_m.1, ite_eq_left rfl]
          exact hres_t
        · rw [clientState_bind, hfi_m.1, ite_eq_left rfl]
          exact hstep_t
    · have hnot : epochTickWillSucceed n_max fs = false := Bool.eq_false_iff.mpr hok
      have hfail := fastStepPure_notOk_tail (fs := fs)
        (pThen := fastInsertGenProg (((mkWhpParams c U V w n_max, base), u.val), v) >>=
          fun insOk => if insOk = 1 then
            epochTickGenProg (mkWhpParams c U V w n_max, base) >>= fun _ => pure (1, (0, 0))
          else pure (0, (0, 0)))
        hnot hck_st hck_res hck_mc hck_vp
      refine ⟨hfail.1, hfail.2.1, ?_⟩
      cases hins : fastInsert c U n_max θ fs u v with
      | none => exact hfail.2.2
      | some fs1 =>
        obtain ⟨hcore1, _, _, _⟩ := hv.fastInsert_spec henv.2.2.2.2.1 hval_op hins
        dsimp only
        rw [epochTick_eq_none_of_false hcore1.rebStage_le
          ((epochTickWillSucceed_fastInsert hv hins).trans hnot)]
        exact hfail.2.2
  | delete u =>
    simp only [encodeOpWhp, fastStepPure, hwp1, pure_bind, Nat.reduceEqDiff, ↓reduceIte]
    obtain ⟨hcore1, _, hpre1, _⟩ := hv.fastDelete_spec u
    by_cases hok : epochTickWillSucceed n_max fs = true
    · obtain ⟨hst_b, hres_b, hmc_b, hvp_b⟩ := fastStepPure_ok_bind hok hck_st hck_res hck_vp
      rw [hst_b, hres_b, hmc_b, hvp_b]
      obtain ⟨hfd_mc, hfd_vp, hfd_step⟩ := fastDeleteGenProg_fastStep henv hseed hrep hv u (s := s)
      obtain ⟨fs', het_eq, het_mc, het_vp, het_step⟩ :=
        epochTickGenProg_fastStep henv hcore1 hpre1
          ((epochTickWillSucceed_fastDelete hv u).trans hok) hfd_step.2.1 hfd_step.2.2.1
      rw [het_eq]
      obtain ⟨hmc_t, hvp_t, hres_t, hstep_t⟩ :=
        fastStepPure_tick_tail hfd_step het_mc het_vp het_step (res := none)
      refine ⟨?_, validProg_bind hfd_vp hvp_t, (clientResult_bind ..).trans hres_t, ?_⟩
      · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_pure]
        omega
      · rw [clientState_bind]
        exact hstep_t
    · have hnot : epochTickWillSucceed n_max fs = false := Bool.eq_false_iff.mpr hok
      rw [epochTick_eq_none_of_false hcore1.rebStage_le
        ((epochTickWillSucceed_fastDelete hv u).trans hnot)]
      exact fastStepPure_notOk_tail hnot hck_st hck_res hck_mc hck_vp

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
