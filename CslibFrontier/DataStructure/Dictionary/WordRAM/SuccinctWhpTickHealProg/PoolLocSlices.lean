/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.HealRt
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctStepSpec
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.LocState
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.ScanBucket
import CslibFrontier.Tactic.Realize

/-!
# Pool Ownership, Free-Stack, `locState`, and Slice-Reset Loops for `csrToFastGenProg`

This internal module implements Phases D1, D2, D3, and E1 of `csrToFastGenProg`:
* **`fillPoolOwnerLoopProg`** (Phase D1): populates `offPoolOwner[poolIdx]` via
  `scanBucketLoopProg` over `offBktMeta[2 * x]`.
* **`fillFreeStackLoopProg`** (Phase D2): populates `offPoolFreeStack[j]` with unallocated backyard
  indices `totalBack + j`.
* **`fillLocStateOuterLoopProg`** (Phase D3): initializes per-bucket 2-bit `offLocState` entries to
  `1` on `[0, cnt)` and `0` on `[cnt, totalLoc)`.
* **`resetAllSlicesLoopProg`** (Phase E1): resets all `3 * M` SWAR B+-tree slices to
  `zeroBTreeSlice` while preserving odd `offBktMeta` entries.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fillPoolOwnerLoopProg`,
  `fillFreeStackLoopProg`, `fillLocStateOuterLoopProg`, `resetAllSlicesLoopProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fillPoolOwnerLoop`,
  `fillPoolOwnerLoop_safe`, `fillPoolOwnerLoop_spec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fillFreeStackLoop`,
  `fillFreeStackLoop_safe`, `fillFreeStackLoop_spec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fillLocStateOuterLoop`,
  `fillLocStateOuterLoop_safe`, `fillLocStateOuterLoop_spec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_resetAllSlicesLoop`,
  `resetAllSlicesLoop_safe`, `resetAllSlicesLoop_spec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-! ## Phase D1: `fillPoolOwnerLoopProg` (populate `offPoolOwner[poolIdx]`) -/

/-- Single pool-slot step of `fillPoolOwnerLoopProg`. -/
@[irreducible] def fillPoolOwnerStepProg : (HealRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((rt, tb_in), pid_in) => do
    let totalBack ← pure tb_in
    let poolIdx ← pure pid_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let two_v ← pure 2
    let p1 ← pure (poolIdx + one_v)
    if poolIdx < totalBack then
      let sb ← scanBucketLoopProg
        (((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), (two_v, poolIdx)), (zero_v, zero_v)),
         hlM rt)
      let b ← pure sb.2
      if b < hlM rt then
        let idxBm ← pure (2 * b)
        let bp_b ← readPackedGenProg (((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), idxBm)
        if bp_b ≤ poolIdx then
          let k ← pure (poolIdx - bp_b)
          if k < hlCB rt then
            let enc ← pure (b * hlCB rt + k)
            writePackedGenProg ((((hlBase rt, hlOffPo rt), (hlGBits rt, hlW rt)), poolIdx), enc)
            pure p1
          else
            writePackedGenProg
              ((((hlBase rt, hlOffPo rt), (hlGBits rt, hlW rt)), poolIdx), zero_v)
            pure p1
        else
          writePackedGenProg ((((hlBase rt, hlOffPo rt), (hlGBits rt, hlW rt)), poolIdx), zero_v)
          pure p1
      else
        writePackedGenProg ((((hlBase rt, hlOffPo rt), (hlGBits rt, hlW rt)), poolIdx), zero_v)
        pure p1
    else
      writePackedGenProg ((((hlBase rt, hlOffPo rt), (hlGBits rt, hlW rt)), poolIdx), zero_v)
      pure p1

private theorem memoryCost_fillPoolOwnerStep_pos (d : (HealRt × ℕ) × ℕ) (s : Memory.State) :
    0 < memoryCost (fillPoolOwnerStepProg d) s := by
  rcases d with ⟨⟨rt, tb⟩, pid⟩
  have hwp : ∀ y s', memoryCost (writePackedGenProg y) s' = 4 := fun _ _ => rfl
  unfold fillPoolOwnerStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  split_ifs
  · rw [memoryCost_bind]
    split_ifs
    · rw [memoryCost_bind]
      split_ifs <;> (rw [memoryCost_bind, hwp]; omega)
    · rw [memoryCost_bind, hwp]; omega
  · rw [memoryCost_bind, hwp]; omega

/-- Precondition for `fillPoolOwnerStepProg`. -/
@[expose] def FillPoolOwnerPre (w : ℕ) : (HealRt × ℕ) × ℕ → Memory.State → Prop
  | ((rt, _totalBack), p), _s => HealRtEnvGen w rt ∧ p < hlPoolSize rt

private theorem realizes_fillPoolOwnerStep :
    Realizes .exact fillPoolOwnerStepProg
      (WordEncoding.encode (α := (HealRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      FillPoolOwnerPre
      (fun _ _ => 0) := by
  unfold fillPoolOwnerStepProg
  have hsbl := realizes_scanBucketLoop
  have hrp := realizes_readPackedGen
  have hwp := realizes_writePackedGen
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize
  all_goals (
    rcases d with ⟨⟨rt, totalBack⟩, poolIdx⟩
    dsimp only [FillPoolOwnerPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hp_lt⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    first
    | exact henv.fits_const (by decide)
    | ( obtain ⟨_, h16M, hMcb, hps_le, _, _, _, hgk⟩ := hl_bounds henv
        dsimp only [mkHealRt, hlBase, hlW, hlM, hlCB, hlPoolSize, hlGBits, hlOffBm, hlOffPo] at *
        first
        | exact henv.fits_of_le_n_max (by omega)
        | (refine henv.fits_of_le_n_max ?_
           exact (mul_add_lt_mul_bound (by assumption) (by assumption)).le.trans hMcb)
        | (have hseg := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.2.1
           obtain ⟨hsb_sf, hsb_st, _, _⟩ :=
             scanBucketLoop_invariant (target := poolIdx) henv (Or.inr ⟨rfl, rfl⟩) (s := s)
           simp only [hsb_st, hcs] at *
           first
           | exact to_true_exists (henv.bktMeta_safe (idx := 2 * _) (by omega))
           | exact to_true_exists (henv.packed_safe_of_le hgk hp_lt hseg)
           | omega)))

/-- Loop populating `offPoolOwner`. -/
@[irreducible] def fillPoolOwnerLoopProg :
    ((HealRt × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, p₀), rem) => iterate fillPoolOwnerStepProg cfg rem p₀

/-- `Realizes .exact` certificate for `fillPoolOwnerLoopProg`. -/
theorem realizes_fillPoolOwnerLoop :
    Realizes .exact fillPoolOwnerLoopProg
      (WordEncoding.encode (α := ((HealRt × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, p₀), rem) s =>
        iterationSafe fillPoolOwnerStepProg FillPoolOwnerPre w cfg rem p₀ s)
      (fun _ _ => 0) := by
  unfold fillPoolOwnerLoopProg
  exact Realizes.iterate₀
    (WordEncoding.encode (α := HealRt × ℕ))
    (WordEncoding.encode (α := ℕ))
    realizes_fillPoolOwnerStep
    memoryCost_fillPoolOwnerStep_pos

/-- Loop-safety invariant for `fillPoolOwnerLoopProg`. -/
theorem fillPoolOwnerLoop_safe {c U V w n_max base totalBack : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    ∀ rem p₀ (s : Memory.State),
      p₀ + rem ≤ poolSizeWhp n_max →
      iterationSafe fillPoolOwnerStepProg FillPoolOwnerPre w (rt, totalBack) rem p₀ s :=
  iterationSafe_of_stateless_step fillPoolOwnerStepProg FillPoolOwnerPre
    (fun _ hp _ => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hp⟩)
    (fun _ _ _ => by
      unfold fillPoolOwnerStepProg; dsimp only; simp only [pure_bind]
      split_ifs with hlt
      · rw [clientResult_bind]
        split_ifs with hb
        · rw [clientResult_bind]
          split_ifs <;> (rw [clientResult_bind]; rfl)
        · rw [clientResult_bind]; rfl
      · rw [clientResult_bind]; rfl)

/-- Exact memory specification of `fillPoolOwnerLoopProg`. -/
theorem fillPoolOwnerLoop_spec {c U V w n_max base : ℕ} {fbStart : ℕ → ℕ}
    {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hback_cb : ∀ b < numBucketsWhp n_max,
      (fbStart (b + 1) - fbStart b) - capFrontWhp n_max < capBackWhp n_max)
    (hbp_mem : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s₀.mem (2 * x) =
        buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) fbStart x) :
    let rt := mkHealRt c U V w n_max base
    let M := numBucketsWhp n_max
    let cf := capFrontWhp n_max
    let cb := capBackWhp n_max
    let bp := buildBackPrefix M cf fbStart
    let findOwner : ℕ → ℕ := fun poolIdx =>
      let b := csrBucketOfIdx bp poolIdx M
      let k := poolIdx - bp b
      if poolIdx < bp M then b * cb + k else 0
    ∀ rem p₀ (s : Memory.State),
      p₀ + rem ≤ poolSizeWhp n_max →
      (∀ idx < p₀,
        readPacked (base + offPoolOwner c U V w n_max) (globalPtrBits n_max) w s.mem idx =
          findOwner idx) →
      (∀ a, (a < base + offPoolOwner c U V w n_max ∨ base + offBtMeta c U V w n_max ≤ a) →
        s.mem a = s₀.mem a) →
      let prog := fillPoolOwnerLoopProg (((rt, bp M), p₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ idx < p₀ + rem,
        readPacked (base + offPoolOwner c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
          findOwner idx) ∧
      (∀ a, (a < base + offPoolOwner c U V w n_max ∨ base + offBtMeta c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) := by
  intro rt M cf cb bp findOwner rem p₀ s hle hprev hout
  have hw := henv.2.1
  have hM_pos : 0 < M := Nat.two_pow_pos _
  obtain ⟨_, _, hMcb, _, _, _, _, hgk⟩ := hl_bounds henv
  have hbm_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.1
  have hpo_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.2.1
  have hbm_le_po : offBktMeta c U V w n_max +
      packedWords (16 * M) (globalPtrBits n_max) w ≤ offPoolOwner c U V w n_max := by
    dsimp only [M]
    unfold offPoolOwner offPoolFreeStack offBackAux offBackPtr offFbStart
    omega
  have hpo_end : offPoolOwner c U V w n_max +
      packedWords (poolSizeWhp n_max) (globalPtrBits n_max) w = offBtMeta c U V w n_max := rfl
  obtain ⟨hbp0, hbp_adj, _, _⟩ := backPrefix_spec M cf fbStart
  have hbp_le_step : ∀ b < M, bp b ≤ bp (b + 1) := fun b hb => by
    have := hbp_adj b hb
    dsimp only [bp]
    omega
  unfold fillPoolOwnerLoopProg
  obtain ⟨-, hvp, hp_eq, hprev', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := fillPoolOwnerStepProg) (d := (rt, bp M))
    (n := rem) (safe := fun _ _ _ => True) (a := p₀) (s := s)
    (fun k p t => p = p₀ + k ∧
      (∀ idx < p,
        readPacked (base + offPoolOwner c U V w n_max) (globalPtrBits n_max) w t.mem idx =
          findOwner idx) ∧
      (∀ a, (a < base + offPoolOwner c U V w n_max ∨ base + offBtMeta c U V w n_max ≤ a) →
        t.mem a = s₀.mem a) ∧
      t.frontier = s.frontier)
    (fun k hk p t ⟨hp, hprev, hout, hfr⟩ => by
      have hp_lt : p < poolSizeWhp n_max := by omega
      have hbp_s : ∀ x ≤ M,
          readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w t.mem (2 * x) =
            bp x := fun x hx =>
        (readPacked_congr hw (hidx := show 2 * x < 16 * M by omega)
          (fun a ⟨_, ha2⟩ => hout a (Or.inl (by dsimp only [M] at hbm_le_po ha2; omega)))).trans
          (hbp_mem x hx)
      set m1 := writePacked (base + offPoolOwner c U V w n_max) (globalPtrBits n_max) w t.mem
        p (findOwner p)
      have hbk_spec : p < bp M →
          let b_i := csrBucketOfIdx bp p M
          b_i < M ∧ bp b_i ≤ p ∧ p - bp b_i < cb := fun hlt => by
        obtain ⟨hb_i, hlo_i, hhi_i⟩ := csrBucketOfIdx_spec hbp0 hbp_le_step M le_rfl p hlt
        have := hbp_adj _ hb_i
        have := hback_cb _ hb_i
        dsimp only [bp, cf, cb] at *
        exact ⟨hb_i, hlo_i, by omega⟩
      have hown_pow : findOwner p < 2 ^ globalPtrBits n_max := by
        dsimp only [findOwner]
        by_cases hlt : p < bp M
        · obtain ⟨hb_i, _, hk_cb⟩ := hbk_spec hlt
          rw [ite_eq_left hlt]
          exact lt_two_pow_globalPtrBits_of_le_n_max
            ((mul_add_lt_mul_bound hb_i hk_cb).le.trans hMcb)
        · rw [ite_eq_right hlt]
          exact Nat.two_pow_pos _
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (fillPoolOwnerStepProg ((rt, bp M), p))
          { mem := m1, frontier := t.frontier } (p + 1) := by
        unfold fillPoolOwnerStepProg
        dsimp only [rt, mkHealRt, hlBase, hlW, hlM, hlCB, hlGBits, hlOffBm, hlOffPo]
        simp only [pure_bind]
        by_cases hlt : p < bp M
        · obtain ⟨_, hsb_st, hsb_res, hsb_vp⟩ :=
            scanBucketLoop_invariant (target := p) henv (Or.inr ⟨rfl, rfl⟩) (s := t)
          rw [csrBucketOfIdx_congr hbp_s] at hsb_res
          set b_i := csrBucketOfIdx bp p M
          obtain ⟨hb_i, hlo_i, hk_cb⟩ := hbk_spec hlt
          have h2bi : 2 * b_i < 16 * M := by omega
          simp only [hlt, ↓reduceIte]
          refine StepSpec.bind ⟨hsb_st, hsb_res, hsb_vp⟩ ?_
          simp only [show b_i < numBucketsWhp n_max from hb_i, ↓reduceIte]
          refine (StepSpec.readPackedGen_eq hw h2bi hbm_b (hbp_s b_i hb_i.le)).bind ?_
          simp only [show bp b_i ≤ p from hlo_i,
            show p - bp b_i < capBackWhp n_max from hk_cb, ↓reduceIte]
          dsimp only [m1]
          rw [show findOwner p = b_i * cb + (p - bp b_i) from ite_eq_left hlt]
          exact (StepSpec.writePackedGen hw hgk hp_lt hpo_b).bind (StepSpec.pure _ _)
        · simp only [hlt, ↓reduceIte]
          dsimp only [m1]
          rw [show findOwner p = 0 from ite_eq_right hlt]
          exact (StepSpec.writePackedGen hw hgk hp_lt hpo_b).bind (StepSpec.pure _ _)
      refine ⟨trivial, hs1.valid, ?_⟩
      rw [hs1.state_eq, hs1.result_eq]
      refine ⟨by omega, fun idx hidx => ?_, fun a ha => ?_, hfr⟩
      · dsimp only [m1]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · rw [readPacked_writePacked_of_ne hw _ (by omega)]
          exact hprev idx hlt
        · exact readPacked_writePacked_self _ _ _ _ _ hown_pow
      · dsimp only [m1]
        rw [writePacked_outside hw _ hp_lt _ (by omega)]
        exact hout a ha)
    ⟨rfl, hprev, hout, rfl⟩
  exact ⟨hfr', hvp, fun idx hidx => hprev' idx (by omega), hout'⟩

/-! ## Phase D2: `fillFreeStackLoopProg` (populate `offPoolFreeStack[j]`) -/

/-- Single stack-slot step of `fillFreeStackLoopProg`. -/
@[irreducible] def fillFreeStackStepProg :
    (HealRt × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | ((rt, (tb_in, ft_in)), j_in) => do
    let totalBack ← pure tb_in
    let freeTop ← pure ft_in
    let j ← pure j_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let j1 ← pure (j + one_v)
    if j < freeTop then
      if totalBack ≤ hlNMax rt then
        let remN ← pure (hlNMax rt - totalBack)
        if j ≤ remN then
          let v ← pure (totalBack + j)
          writePackedGenProg ((((hlBase rt, hlOffPs rt), (hlGBits rt, hlW rt)), j), v)
          pure j1
        else
          writePackedGenProg ((((hlBase rt, hlOffPs rt), (hlGBits rt, hlW rt)), j), zero_v)
          pure j1
      else
        writePackedGenProg ((((hlBase rt, hlOffPs rt), (hlGBits rt, hlW rt)), j), zero_v)
        pure j1
    else
      writePackedGenProg ((((hlBase rt, hlOffPs rt), (hlGBits rt, hlW rt)), j), zero_v)
      pure j1

private theorem memoryCost_fillFreeStackStep_pos
    (d : (HealRt × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    0 < memoryCost (fillFreeStackStepProg d) s := by
  rcases d with ⟨⟨rt, tb, ft⟩, j⟩
  unfold fillFreeStackStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  split_ifs <;> (rw [memoryCost_bind]; change 0 < 4 + _; omega)

/-- Precondition for `fillFreeStackStepProg`. -/
@[expose] def FillFreeStackPre (w : ℕ) : (HealRt × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((rt, _bounds), j), _s => HealRtEnvGen w rt ∧ j < hlPoolSize rt

private theorem realizes_fillFreeStackStep :
    Realizes .exact fillFreeStackStepProg
      (WordEncoding.encode (α := (HealRt × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      FillFreeStackPre
      (fun _ _ => 0) := by
  unfold fillFreeStackStepProg
  have hwp := realizes_writePackedGen
  realize
  all_goals (
    rcases d with ⟨⟨rt, tb, ft⟩, j⟩
    dsimp only [FillFreeStackPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hj_lt⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    first
    | exact henv.fits_const (by decide)
    | ( obtain ⟨_, _, _, hps_le, _, _, _, hgk⟩ := hl_bounds henv
        dsimp only [mkHealRt, hlBase, hlW, hlNMax, hlPoolSize, hlGBits, hlOffPs] at *
        first
        | exact henv.fits_of_le_n_max (by omega)
        | exact henv.packed_safe_of_le hgk hj_lt
            (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.1
        | omega))

/-- Loop populating `offPoolFreeStack`. -/
@[irreducible] def fillFreeStackLoopProg :
    ((HealRt × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, j₀), rem) => iterate fillFreeStackStepProg cfg rem j₀

/-- `Realizes .exact` certificate for `fillFreeStackLoopProg`. -/
theorem realizes_fillFreeStackLoop :
    Realizes .exact fillFreeStackLoopProg
      (WordEncoding.encode (α := ((HealRt × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, j₀), rem) s =>
        iterationSafe fillFreeStackStepProg FillFreeStackPre w cfg rem j₀ s)
      (fun _ _ => 0) := by
  unfold fillFreeStackLoopProg
  exact Realizes.iterate₀
    (WordEncoding.encode (α := HealRt × (ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ))
    realizes_fillFreeStackStep
    memoryCost_fillFreeStackStep_pos

/-- Loop-safety invariant for `fillFreeStackLoopProg`. -/
theorem fillFreeStackLoop_safe {c U V w n_max base tb ft : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    ∀ rem j₀ (s : Memory.State),
      j₀ + rem ≤ poolSizeWhp n_max →
      iterationSafe fillFreeStackStepProg FillFreeStackPre w (rt, (tb, ft)) rem j₀ s :=
  iterationSafe_of_stateless_step fillFreeStackStepProg FillFreeStackPre
    (fun _ hj _ => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hj⟩)
    (fun _ _ _ => by
      unfold fillFreeStackStepProg; dsimp only [writePackedGenProg]; simp only [pure_bind]
      split_ifs <;> (rw [clientResult_bind]; rfl))

/-- Exact memory specification of `fillFreeStackLoopProg`. -/
theorem fillFreeStackLoop_spec {c U V w n_max base totalBack : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base)
    (htb_le : totalBack ≤ poolSizeWhp n_max) :
    let rt := mkHealRt c U V w n_max base
    let ps := poolSizeWhp n_max
    let freeTop := ps - totalBack
    ∀ rem j₀ (s : Memory.State),
      j₀ + rem ≤ ps →
      (∀ idx < j₀,
        readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w s.mem idx =
          if idx < freeTop then totalBack + idx else 0) →
      let prog := fillFreeStackLoopProg (((rt, (totalBack, freeTop)), j₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ idx < j₀ + rem,
        readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
          if idx < freeTop then totalBack + idx else 0) ∧
      (∀ a, (a < base + offPoolFreeStack c U V w n_max ∨
          base + offPoolOwner c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  intro rt ps freeTop rem j₀ s hle hprev
  have hw := henv.2.1
  obtain ⟨_, _, _, hps_le, _, _, _, hgk⟩ := hl_bounds henv
  have hps_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.1
  have hps_end : offPoolFreeStack c U V w n_max +
      packedWords ps (globalPtrBits n_max) w = offPoolOwner c U V w n_max := rfl
  unfold fillFreeStackLoopProg
  obtain ⟨-, hvp, hj_eq, hprev', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := fillFreeStackStepProg)
    (d := (rt, (totalBack, freeTop))) (n := rem) (safe := fun _ _ _ => True) (a := j₀) (s := s)
    (fun k j t => j = j₀ + k ∧
      (∀ idx < j,
        readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w t.mem idx =
          if idx < freeTop then totalBack + idx else 0) ∧
      (∀ a, (a < base + offPoolFreeStack c U V w n_max ∨
          base + offPoolOwner c U V w n_max ≤ a) → t.mem a = s.mem a) ∧
      t.frontier = s.frontier)
    (fun k hk j t ⟨hj, hprev, hout, hfr⟩ => by
      have hj_lt : j < ps := by omega
      set vVal := if j < freeTop then totalBack + j else 0
      have hv_pow : vVal < 2 ^ globalPtrBits n_max := by
        dsimp only [vVal, freeTop, ps] at *
        split_ifs <;> exact lt_two_pow_globalPtrBits_of_le_n_max (by omega)
      set m1 := writePacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w t.mem
        j vVal
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (fillFreeStackStepProg ((rt, (totalBack, freeTop)), j))
          { mem := m1, frontier := t.frontier } (j + 1) := by
        unfold fillFreeStackStepProg
        dsimp only [rt, mkHealRt, hlBase, hlW, hlNMax, hlGBits, hlOffPs]
        simp only [pure_bind]
        by_cases hjf : j < freeTop
        · have h1 : totalBack ≤ n_max := htb_le.trans hps_le
          have h2 : j ≤ n_max - totalBack := by omega
          simp only [hjf, h1, h2, ↓reduceIte]
          dsimp only [m1, vVal]; simp only [hjf, ↓reduceIte]
          exact (StepSpec.writePackedGen hw hgk hj_lt hps_b).bind (StepSpec.pure _ _)
        · simp only [hjf, ↓reduceIte]
          dsimp only [m1, vVal]; simp only [hjf, ↓reduceIte]
          exact (StepSpec.writePackedGen hw hgk hj_lt hps_b).bind (StepSpec.pure _ _)
      refine ⟨trivial, hs1.valid, ?_⟩
      rw [hs1.state_eq, hs1.result_eq]
      refine ⟨by omega, fun idx hidx => ?_, fun a ha => ?_, hfr⟩
      · dsimp only [m1]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · rw [readPacked_writePacked_of_ne hw _ (by omega)]; exact hprev idx hlt
        · exact readPacked_writePacked_self _ _ _ _ _ hv_pow
      · rw [← hout a ha]
        dsimp only [ps] at hj_lt hps_end
        exact writePacked_outside hw _ hj_lt _ (by omega))
    ⟨rfl, hprev, fun _ _ => rfl, rfl⟩
  exact ⟨hfr', hvp, fun idx hidx => hprev' idx (by omega), hout'⟩

/-! ## Phase D3: `fillLocStateOuterLoopProg` (populate `offLocState`) -/

@[irreducible] private def fillLocStateInnerBodyProg :
    ((HealRt × (ℕ × ℕ)) × ℕ) × Unit → Memory.Prog Unit
  | (((rt, (b_in, cnt_in)), loc_in), ()) => do
    let _ ← Memory.read (hlBase rt)
    let b ← pure b_in
    let cnt ← pure cnt_in
    let loc ← pure loc_in
    let zero_v ← pure 0
    let one_v ← pure 1
    if loc < cnt then
      writeLocStateGenProg
        ((((hlBase rt, hlOffLs rt), (hlTotalLoc rt, hlW rt)), (b, loc)), one_v)
    else
      writeLocStateGenProg
        ((((hlBase rt, hlOffLs rt), (hlTotalLoc rt, hlW rt)), (b, loc)), zero_v)

private theorem memoryCost_fillLocStateInnerBody_pos
    (d : ((HealRt × (ℕ × ℕ)) × ℕ) × Unit) (s : Memory.State) :
    1 ≤ memoryCost (fillLocStateInnerBodyProg d) s := by
  rcases d with ⟨⟨⟨rt, b, cnt⟩, loc⟩, ⟨⟩⟩
  unfold fillLocStateInnerBodyProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 1 ≤ 1 + _
  omega

private def FillLocStateInnerPre (w : ℕ)
    (d : ((HealRt × (ℕ × ℕ)) × ℕ) × Unit) (_s : Memory.State) : Prop :=
  HealRtEnvGen w d.1.1.1 ∧ d.1.1.2.1 < hlM d.1.1.1 ∧ d.1.2 < hlTotalLoc d.1.1.1

private theorem realizes_fillLocStateInnerBody :
    Realizes .exact fillLocStateInnerBodyProg
      (WordEncoding.encode (α := ((HealRt × (ℕ × ℕ)) × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      FillLocStateInnerPre
      (fun _ _ => 0) := by
  unfold fillLocStateInnerBodyProg
  have hwl := realizes_writeLocStateGen
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  realize
  all_goals (
    rcases d with ⟨⟨⟨rt, b, cnt⟩, loc⟩, ⟨⟩⟩
    dsimp only [FillLocStateInnerPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hb_lt, hloc_lt⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    obtain ⟨_, _, _, _, h2T, _, hw3, _⟩ := hl_bounds henv
    have hseg := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.1
    have hn_fit := henv.fits_of_le_n_max le_rfl
    dsimp only [mkHealRt, hlBase, hlW, hlM, hlTotalLoc, hlOffLs] at *
    simp only [hcs_r] at *
    first
    | exact henv.fits_const (by decide)
    | (refine ⟨numBucketsWhp n_max, rfl, hw3, h2T.trans hn_fit, hb_lt, hloc_lt, ?_⟩
       exact henv.fits_largeSpace.of_le (seg_add_le hseg))
  )

private theorem fillLocStateInnerLoop_spec {c U V w n_max base b cnt : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (s : Memory.State) :
    let rt := mkHealRt c U V w n_max base
    let M := numBucketsWhp n_max
    let totalLoc := totalLocalCoordsWhp n_max
    let prog := forRangeFoldProg fillLocStateInnerBodyProg (rt, (b, cnt)) totalLoc ()
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ loc < totalLoc,
      readPacked (base + offLocState c U V w n_max) 2 w s'.mem (b * totalLoc + loc) =
        if loc < cnt then 1 else 0) ∧
    (∀ b' < M, b' ≠ b → ∀ loc < totalLoc,
      readPacked (base + offLocState c U V w n_max) 2 w s'.mem (b' * totalLoc + loc) =
        readPacked (base + offLocState c U V w n_max) 2 w s.mem (b' * totalLoc + loc)) ∧
    (∀ a, (a < base + offLocState c U V w n_max ∨ base + offBktMeta c U V w n_max ≤ a) →
      s'.mem a = s.mem a) := by
  intro rt M totalLoc
  have hw := henv.2.1
  have hls_end : offLocState c U V w n_max +
      packedWords (M * totalLoc) 2 w = offBktMeta c U V w n_max := rfl
  have hbase_lt : base < base + largeSpaceWhp c U V w n_max := by
    have := headerWords_le_largeSpaceWhp c U V w n_max
    omega
  let inv (k : ℕ) (_ : Unit) (t : Memory.State) : Prop :=
    (∀ loc < k,
      readPacked (base + offLocState c U V w n_max) 2 w t.mem (b * totalLoc + loc) =
        if loc < cnt then 1 else 0) ∧
    (∀ b' < M, b' ≠ b → ∀ loc < totalLoc,
      readPacked (base + offLocState c U V w n_max) 2 w t.mem (b' * totalLoc + loc) =
        readPacked (base + offLocState c U V w n_max) 2 w s.mem (b' * totalLoc + loc)) ∧
    (∀ a, (a < base + offLocState c U V w n_max ∨ base + offBktMeta c U V w n_max ≤ a) →
      t.mem a = s.mem a) ∧
    t.frontier = s.frontier
  have h0 : inv 0 () s :=
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  obtain ⟨-, hvp, hprev', hoth', hout', hfr'⟩ := validProg_forRangeFold_of_inv (w := w)
    (safe := fun _ _ _ => True) (F := base + largeSpaceWhp c U V w n_max)
    (body := fillLocStateInnerBodyProg) (env := (rt, (b, cnt))) (n := totalLoc) (init := ())
    (s := s) inv h0 fun l hl_lt a t hi => by
      rcases a with ⟨⟩
      rcases hi with ⟨hprev, hoth, hout, hfr⟩
      have hidx := mul_add_lt_mul_bound hb hl_lt
      set vVal := if l < cnt then 1 else 0
      obtain ⟨hwl_st, _, hwl_vp⟩ := writeLocStateGenProg_spec (b := b) (loc := l) (val := vVal)
        henv hb hl_lt (s := t)
      set m1 := writePacked (base + offLocState c U V w n_max) 2 w t.mem (b * totalLoc + l) vVal
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (fillLocStateInnerBodyProg (((rt, (b, cnt)), l), ()))
          { mem := m1, frontier := t.frontier } () := by
        unfold fillLocStateInnerBodyProg
        dsimp only [rt, mkHealRt, hlBase, hlW, hlTotalLoc, hlOffLs]
        simp only [pure_bind]
        refine (StepSpec.read hbase_lt).bind ?_
        by_cases hlc : l < cnt <;> (
          simp only [hlc, ↓reduceIte]
          dsimp only [m1, vVal] at hwl_st hwl_vp ⊢
          simp only [hlc, ↓reduceIte] at hwl_st hwl_vp ⊢
          exact ⟨hwl_st, rfl, hwl_vp⟩)
      refine ⟨trivial, hs1.valid, ?_⟩
      rw [hs1.state_eq]
      refine ⟨fun loc hloc => ?_, fun b' hb' hne loc hloc => ?_, fun a ha => ?_, hfr⟩
      · dsimp only [m1]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hloc with hlt | rfl
        · rw [readPacked_writePacked_of_ne hw _ (by omega)]
          exact hprev loc hlt
        · exact readPacked_writePacked_self _ _ _ _ _ (by
            dsimp only [vVal]
            split_ifs <;> decide)
      · rw [← hoth b' hb' hne loc hloc]
        exact readPacked_writePacked_of_ne hw _ (fun heq => hne (by
          have hpos : 0 < totalLoc := Nat.pos_of_ne_zero (by omega)
          have h1 := congrArg (· / totalLoc) heq
          rw [Nat.mul_comm b' totalLoc, Nat.mul_comm b totalLoc,
            Nat.mul_add_div hpos, Nat.mul_add_div hpos,
            Nat.div_eq_of_lt hl_lt, Nat.div_eq_of_lt hloc] at h1
          omega)) _
      · rw [← hout a ha]
        dsimp only [M, totalLoc] at hidx hls_end
        exact writePacked_outside hw _ hidx _ (by omega)
  exact ⟨hfr', hvp, hprev', hoth', hout'⟩

/-- Single bucket step of `fillLocStateOuterLoopProg`. -/
@[irreducible] def fillLocStateOuterStepProg : HealRt × ℕ → Memory.Prog ℕ
  | (rt, b_in) => do
    let b ← pure b_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let b1 ← pure (b + one_v)
    let lo ← readPackedGenProg (((hlBase rt, hlOffFb rt), (hlGBits rt, hlW rt)), b)
    let hi ← readPackedGenProg (((hlBase rt, hlOffFb rt), (hlGBits rt, hlW rt)), b1)
    if lo ≤ hi then
      let cnt ← pure (hi - lo)
      forRangeFoldProg fillLocStateInnerBodyProg (rt, (b, cnt)) (hlTotalLoc rt) ()
      pure b1
    else
      forRangeFoldProg fillLocStateInnerBodyProg (rt, (b, zero_v)) (hlTotalLoc rt) ()
      pure b1

private theorem memoryCost_fillLocStateOuterStep_pos (d : HealRt × ℕ) (s : Memory.State) :
    0 < memoryCost (fillLocStateOuterStepProg d) s := by
  rcases d with ⟨rt, b⟩
  unfold fillLocStateOuterStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 0 < 2 + _
  omega

private theorem realizes_fillLocStateOuterStep :
    Realizes .exact fillLocStateOuterStepProg
      (WordEncoding.encode (α := HealRt × ℕ))
      (WordEncoding.encode (α := ℕ))
      HealBktStepPre
      (fun _ _ => 0) := by
  unfold fillLocStateOuterStepProg
  have hrp := realizes_readPackedGen
  have hil := realizes_forRangeFoldProg realizes_fillLocStateInnerBody
    memoryCost_fillLocStateInnerBody_pos
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize
  all_goals (
    rcases d with ⟨rt, b⟩
    dsimp only [HealBktStepPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hb_lt⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    first
    | exact henv.fits_const (by decide)
    | ( obtain ⟨hM_lt, _, _, _, h2T, _, _, hgk⟩ := hl_bounds henv
        have hseg := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
        dsimp only [mkHealRt, hlBase, hlW, hlM, hlTotalLoc, hlGBits, hlOffFb] at *
        simp only [hcs] at *
        first
        | exact henv.fits_of_le_n_max (by omega)
        | exact to_true_exists (henv.packed_safe_of_le hgk (idx := b) (by omega) hseg)
        | exact to_true_exists (henv.packed_safe_of_le hgk (idx := b + 1) (by omega) hseg)
        | exact forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial fun k hk _ _ _ =>
            ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hb_lt, hk⟩, trivial⟩
        | omega))

/-- Outer bucket loop populating `offLocState`. -/
@[irreducible] def fillLocStateOuterLoopProg : (HealRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((rt, b₀), rem) => iterate fillLocStateOuterStepProg rt rem b₀

/-- `Realizes .exact` certificate for `fillLocStateOuterLoopProg`. -/
theorem realizes_fillLocStateOuterLoop :
    Realizes .exact fillLocStateOuterLoopProg
      (WordEncoding.encode (α := (HealRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((rt, b₀), rem) s =>
        iterationSafe fillLocStateOuterStepProg HealBktStepPre w rt rem b₀ s)
      (fun _ _ => 0) := by
  unfold fillLocStateOuterLoopProg
  exact Realizes.iterate₀
    (WordEncoding.encode (α := HealRt))
    (WordEncoding.encode (α := ℕ))
    realizes_fillLocStateOuterStep
    memoryCost_fillLocStateOuterStep_pos

/-- Loop-safety invariant for `fillLocStateOuterLoopProg`. -/
theorem fillLocStateOuterLoop_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    ∀ rem b₀ (s : Memory.State),
      b₀ + rem ≤ numBucketsWhp n_max →
      iterationSafe fillLocStateOuterStepProg HealBktStepPre w rt rem b₀ s :=
  iterationSafe_of_stateless_step fillLocStateOuterStepProg HealBktStepPre
    (fun _ hb _ => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hb⟩)
    (fun _ _ _ => by
      unfold fillLocStateOuterStepProg; dsimp only [readPackedGenProg]; simp only [pure_bind]
      rw [clientResult_bind, clientState_readPackedProg,
        clientResult_bind, clientState_readPackedProg]
      split_ifs <;> (rw [clientResult_bind]; rfl))

/-- Exact memory specification of `fillLocStateOuterLoopProg`. -/
theorem fillLocStateOuterLoop_spec {c U V w n_max base : ℕ} {fbStart : ℕ → ℕ}
    {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hfb_adj : ∀ b < numBucketsWhp n_max, fbStart b ≤ fbStart (b + 1))
    (hfb_mem : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s₀.mem x = fbStart x) :
    let rt := mkHealRt c U V w n_max base
    let M := numBucketsWhp n_max
    let totalLoc := totalLocalCoordsWhp n_max
    ∀ rem b₀ (s : Memory.State),
      b₀ + rem ≤ M →
      (∀ b < b₀, ∀ loc < totalLoc,
        readPacked (base + offLocState c U V w n_max) 2 w s.mem (b * totalLoc + loc) =
          if loc < fbStart (b + 1) - fbStart b then 1 else 0) →
      (∀ a, (a < base + offLocState c U V w n_max ∨ base + offBktMeta c U V w n_max ≤ a) →
        s.mem a = s₀.mem a) →
      let prog := fillLocStateOuterLoopProg ((rt, b₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ b < b₀ + rem, ∀ loc < totalLoc,
        readPacked (base + offLocState c U V w n_max) 2 w s'.mem (b * totalLoc + loc) =
          if loc < fbStart (b + 1) - fbStart b then 1 else 0) ∧
      (∀ a, (a < base + offLocState c U V w n_max ∨ base + offBktMeta c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) := by
  intro rt M totalLoc rem b₀ s hle hprev hout
  have hw := henv.2.1
  have hfb_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
  have hbm_le_fb : offBktMeta c U V w n_max ≤ offFbStart c U V w n_max := by
    unfold offFbStart; exact Nat.le_add_right _ _
  unfold fillLocStateOuterLoopProg
  obtain ⟨-, hvp, hb_eq, hprev', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := fillLocStateOuterStepProg) (d := rt)
    (n := rem) (safe := fun _ _ _ => True) (a := b₀) (s := s)
    (fun k b t => b = b₀ + k ∧
      (∀ b' < b, ∀ loc < totalLoc,
        readPacked (base + offLocState c U V w n_max) 2 w t.mem (b' * totalLoc + loc) =
          if loc < fbStart (b' + 1) - fbStart b' then 1 else 0) ∧
      (∀ a, (a < base + offLocState c U V w n_max ∨ base + offBktMeta c U V w n_max ≤ a) →
        t.mem a = s₀.mem a) ∧
      t.frontier = s.frontier)
    (fun k hk b t ⟨hb, hprev, hout, hfr⟩ => by
      have hb_lt : b < M := by omega
      have hfb_s : ∀ x ≤ M,
          readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w t.mem x =
            fbStart x :=
        fun x hx => (readPacked_congr hw (fun a ⟨ha1, _⟩ => hout a (Or.inr (by omega)))
          (Nat.lt_succ_of_le hx)).trans (hfb_mem x hx)
      have hlo_hi := hfb_adj b hb_lt
      set cnt := fbStart (b + 1) - fbStart b
      obtain ⟨hin_f, hin_vp, hin_l, hin_oth, hin_out⟩ :=
        fillLocStateInnerLoop_spec (b := b) (cnt := cnt) henv hb_lt t
      set inProg := forRangeFoldProg fillLocStateInnerBodyProg (rt, (b, cnt)) totalLoc ()
      have hin_step : StepSpec w (base + largeSpaceWhp c U V w n_max) t inProg
          ((Memory.spec 0).clientState t inProg) ((Memory.spec 0).clientResult t inProg) :=
        ⟨rfl, rfl, hin_vp⟩
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (fillLocStateOuterStepProg (rt, b)) ((Memory.spec 0).clientState t inProg) (b + 1) := by
        unfold fillLocStateOuterStepProg
        dsimp only [rt, mkHealRt, hlBase, hlW, hlTotalLoc, hlGBits, hlOffFb] at hin_step ⊢
        simp only [pure_bind]
        refine (StepSpec.readPackedGen_eq hw (by omega) hfb_b (hfb_s b hb_lt.le)).bind ?_
        refine (StepSpec.readPackedGen_eq hw (by omega) hfb_b (hfb_s (b + 1) hb_lt)).bind ?_
        simp only [hlo_hi, ↓reduceIte]
        exact hin_step.bind (StepSpec.pure _ _)
      refine ⟨trivial, hs1.valid, ?_⟩
      rw [hs1.state_eq, hs1.result_eq]
      refine ⟨by omega, fun b' hb' loc hloc => ?_, fun a ha => (hin_out a ha).trans (hout a ha),
        hin_f.trans hfr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt | rfl
      · rw [hin_oth b' (hlt.trans hb_lt) (by omega) loc hloc]; exact hprev b' hlt loc hloc
      · exact hin_l loc hloc)
    ⟨rfl, hprev, hout, rfl⟩
  exact ⟨hfr', hvp, fun b' hb' loc hloc => hprev' b' (by omega) loc hloc, hout'⟩

/-! ## Phase E1: `resetAllSlicesLoopProg` (reset all `3 * M` slices to `zeroBTreeSlice`) -/

/-- Single slice step of `resetAllSlicesLoopProg`. -/
@[irreducible] def resetAllSlicesStepProg :
    (WhpCoreParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, base_in), sIdx_in) => do
    let base ← pure base_in
    let sIdx ← pure sIdx_in
    let one_v ← pure 1
    resetBTreeSliceGenProg ((cp, base), sIdx)
    pure (sIdx + one_v)

private theorem memoryCost_resetAllSlicesStep_pos
    (d : (WhpCoreParams × ℕ) × ℕ) (s : Memory.State) :
    0 < memoryCost (resetAllSlicesStepProg d) s := by
  rcases d with ⟨⟨cp, base⟩, sIdx⟩
  unfold resetAllSlicesStepProg resetBTreeSliceGenProg writePackedGenProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 0 < 4 + (4 + 0)
  omega

/-- Precondition for `resetAllSlicesStepProg`. -/
@[expose] def ResetAllSlicesPre (w : ℕ) : (WhpCoreParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, base), sIdx), _s => WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp

private theorem realizes_resetAllSlicesStep :
    Realizes .exact resetAllSlicesStepProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      ResetAllSlicesPre
      (fun _ _ => 0) := by
  have heq : resetAllSlicesStepProg = (fun ⟨⟨cp, base⟩, sIdx⟩ => do
      resetBTreeSliceGenProg ((cp, base), sIdx)
      let one_v ← pure 1
      pure (sIdx + one_v)) := by
    funext ⟨⟨cp, base⟩, sIdx⟩
    unfold resetAllSlicesStepProg
    simp only [pure_bind]
  rw [heq]
  have hrs := realizes_resetBTreeSliceGen
  realize
  all_goals (
    rcases d with ⟨⟨cp, base⟩, sIdx⟩
    dsimp only [ResetAllSlicesPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, rfl⟩, hsIdx⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    first
    | exact henv.fits_const (by decide)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact hsIdx
    | (have hth := henv.2.2.2.1
       have h16M := sixteen_mul_numBuckets_le_n_max hth
       simp only [wp_large_M hth] at hsIdx
       exact henv.fits_of_le_n_max (by omega)))

/-- Loop resetting all `3 * M` slices to `zeroBTreeSlice`. -/
@[irreducible] def resetAllSlicesLoopProg :
    ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, s₀), rem) => iterate resetAllSlicesStepProg cfg rem s₀

/-- `Realizes .exact` certificate for `resetAllSlicesLoopProg`. -/
theorem realizes_resetAllSlicesLoop :
    Realizes .exact resetAllSlicesLoopProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, s₀), rem) s =>
        iterationSafe resetAllSlicesStepProg ResetAllSlicesPre w cfg rem s₀ s)
      (fun _ _ => 0) := by
  unfold resetAllSlicesLoopProg
  exact Realizes.iterate₀
    (WordEncoding.encode (α := WhpCoreParams × ℕ))
    (WordEncoding.encode (α := ℕ))
    realizes_resetAllSlicesStep
    memoryCost_resetAllSlicesStep_pos

/-- Loop-safety invariant for `resetAllSlicesLoopProg`. -/
theorem resetAllSlicesLoop_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let cp := mkWhpCoreParams c U V w n_max
    ∀ rem s₀ (s : Memory.State),
      s₀ + rem ≤ 3 * numBucketsWhp n_max →
      iterationSafe resetAllSlicesStepProg ResetAllSlicesPre w (cp, base) rem s₀ s := by
  have hth := henv.2.2.2.1
  exact iterationSafe_of_stateless_step resetAllSlicesStepProg ResetAllSlicesPre
    (fun _ hs _ => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, by rw [wp_large_M hth]; exact hs⟩)
    (fun _ _ _ => by
      unfold resetAllSlicesStepProg; simp only [pure_bind]; rw [clientResult_bind]; rfl)

/-- Exact memory specification of `resetAllSlicesLoopProg`. -/
theorem resetAllSlicesLoop_spec {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let cp := mkWhpCoreParams c U V w n_max
    let M := numBucketsWhp n_max
    ∀ rem s₀ (s : Memory.State),
      s₀ + rem ≤ 3 * M →
      (∀ sIdx < s₀, BTreeSliceMemRep base c U V w n_max sIdx zeroBTreeSlice s.mem) →
      let prog := resetAllSlicesLoopProg (((cp, base), s₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ sIdx < s₀ + rem, BTreeSliceMemRep base c U V w n_max sIdx zeroBTreeSlice s'.mem) ∧
      (∀ idx < 16 * M, idx % 16 = 1 →
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
          readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx) ∧
      (∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
        s'.mem a = s.mem a) := by
  intro cp M rem s₀ s hle hprev
  have hth := henv.2.2.2.1
  have hw := henv.2.1
  have hnU := henv.2.2.2.2.1
  have hU := henv.2.2.2.2.2.1
  unfold resetAllSlicesLoopProg
  obtain ⟨-, hvp, hi_eq, hrep', hbm', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := resetAllSlicesStepProg) (d := (cp, base))
    (n := rem) (safe := fun _ _ _ => True) (a := s₀) (s := s)
    (fun k i t => i = s₀ + k ∧
      (∀ sIdx < i, BTreeSliceMemRep base c U V w n_max sIdx zeroBTreeSlice t.mem) ∧
      (∀ idx < 16 * M, idx % 16 = 1 →
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w t.mem idx =
          readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx) ∧
      (∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
        t.mem a = s.mem a) ∧
      t.frontier = s.frontier)
    (fun k hk i t ⟨hi, hprev, hbm, hout, hfr⟩ => by
      have hs_lt : i < 3 * M := by omega
      obtain ⟨hfr1, _, hvp1, hrep1, hoth1, hbm1, hout1⟩ :=
        resetBTreeSliceGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
          (base := base) hth hw hnU hU hs_lt (s := t)
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (resetAllSlicesStepProg ((cp, base), i))
          ((Memory.spec 0).clientState t (resetBTreeSliceGenProg ((cp, base), i))) (i + 1) := by
        unfold resetAllSlicesStepProg; simp only [pure_bind]
        exact StepSpec.bind ⟨rfl, rfl, hvp1⟩ (StepSpec.pure _ _)
      refine ⟨trivial, hs1.valid, ?_⟩
      rw [hs1.state_eq, hs1.result_eq]
      have hrole : i % 3 < 3 := Nat.mod_lt _ (by decide)
      refine ⟨by omega, fun sIdx hsIdx => ?_,
        fun idx hidx hmod => (hbm1 idx hidx (by omega) (by omega)).trans (hbm idx hidx hmod),
        fun a ha => (hout1 a ha).trans (hout a ha), hfr1.trans hfr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hsIdx with hlt | rfl
      · exact hoth1 sIdx (hlt.trans hs_lt) (by omega) zeroBTreeSlice (hprev sIdx hlt)
      · exact hrep1)
    ⟨rfl, hprev, fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  exact ⟨hfr', hvp, fun sIdx hsIdx => hrep' sIdx (by omega), hbm', hout'⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
