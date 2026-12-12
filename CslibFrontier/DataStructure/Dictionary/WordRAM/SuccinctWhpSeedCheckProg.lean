/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModel
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# Certified `Memory.Prog` Subroutines for `emptyFastState` Initialization and `GoodSeedOnState`

This module implements two foundational large-regime `Memory.Prog` subroutines inside genuine
`whpSpace c U V w n_max` words (zero auxiliary scratch beyond `offBktMeta`):

1. **`initFastGenProg`**: initializes `FastMemRep base c U V w n_max (emptyFastState n_max)` in
   deterministic `4 * numBucketsWhp n_max + 4 * poolSizeWhp n_max + 5` (`O(n_max)`) memory charges
   once `[base, base + 32)` and `[base + offQuotWhp c w n_max, base + largeSpaceWhp c U V w n_max)`
   are zeroed and `SeedWhpMemRep` holds on `[base + 32, base + offQuotWhp c w n_max)`.
2. **`checkGoodSeedOnStateGenProg`**: evaluates `checkGoodSeedOnState c U n_max θ csr` in place on
   any `CsrMemRep` without external scratch arrays, storing per-bucket collision-free candidate
   salts `(checkGoodSeedOnState c U n_max θ csr).2 b` into the odd `offBktMeta` entries `16 * b + 1`
   (`b < numBucketsWhp n_max`) while preserving both `SeedWhpMemRep` and `CsrMemRep`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.initFastCostWhp`, `initFastGenProg`:
  certified `Memory.Prog` initializer for `emptyFastState n_max`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.checkGoodSeedOnStateGenProg`:
  certified scratch-free `Memory.Prog` decision and salt-discovery procedure for `GoodSeedOnState`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_initFastGen`,
  `initFastGenProg_spec`: `Realizes .exact` certificate and exact `FastMemRep` initialization spec.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_checkGoodSeedOnStateGen`,
  `checkGoodSeedOnStateGenProg_spec`: `Realizes .exact` certificate and exact `checkGoodSeedOnState`
  refinement preserving `SeedWhpMemRep` and `CsrMemRep`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-! ## Section 1: Primitive Helpers and Zeroed Packed-Segment Lemmas -/

attribute [local simp] clientResult_pure_whp clientState_pure_whp
attribute [local wram_arith] offBktMeta offLocState offPermAct offValWhp offQuotWhp offHashFp
  offHashBkt maxTrieNodesWhp hdrMode hdrPoolFreeTop hdrRebStage hdrBuf0NodeAlloc hdrBuf1NodeAlloc

private theorem offQuot_le_offBktMeta (c U V w n_max : ℕ) :
    offQuotWhp c w n_max ≤ offBktMeta c U V w n_max := by wram_omega

/-! ## Section 2: `initFastGenProg` (`emptyFastState n_max` Initializer) -/

/-- Exact `memoryCost` of `initFastGenProg` (`O(n_max)` deterministic operations). -/
@[expose] def initFastCostWhp (n_max : ℕ) : ℕ :=
  4 * numBucketsWhp n_max + 4 * poolSizeWhp n_max + 5

/-- Compact 7-word runtime bundle for `initFastGenProg`:
`(((base, w), (M, poolSize)), ((gBits, offBm), offPs))`. -/
private abbrev InitFastRt : Type :=
  ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)

private def ifrBase (rt : InitFastRt) : ℕ := rt.1.1.1
private def ifrW (rt : InitFastRt) : ℕ := rt.1.1.2
private def ifrM (rt : InitFastRt) : ℕ := rt.1.2.1
private def ifrPoolSize (rt : InitFastRt) : ℕ := rt.1.2.2
private def ifrGBits (rt : InitFastRt) : ℕ := rt.2.1.1
private def ifrOffBm (rt : InitFastRt) : ℕ := rt.2.1.2
private def ifrOffPs (rt : InitFastRt) : ℕ := rt.2.2

/-- Construct `InitFastRt` for `(c, U, V, w, n_max, base)`. -/
private def mkInitFastRt (c U V w n_max base : ℕ) : InitFastRt :=
  (((base, w), (numBucketsWhp n_max, poolSizeWhp n_max)),
   ((globalPtrBits n_max, offBktMeta c U V w n_max), offPoolFreeStack c U V w n_max))

/-- Parameter-free `InitFastRt` envelope. -/
private def InitFastRtEnv (w : ℕ) (rt : InitFastRt) : Prop :=
  ∃ c U V w₀ n_max, WhpLargeEnv c U V w₀ n_max w (ifrBase rt) ∧
    rt = mkInitFastRt c U V w₀ n_max (ifrBase rt)

@[irreducible] private def mkInitFastRtGenProg : WhpCoreParams × ℕ → Memory.Prog InitFastRt
  | (cp, base_in) => do
    let base ← pure base_in
    let w ← pure (wpW cp)
    let M ← pure (wpM cp)
    let ps ← pure (wpPoolSize cp)
    let gBits ← pure (wpGlobalPtrBits cp)
    let offBm ← pure (wpOffBktMeta cp)
    let offPs ← pure (wpOffPoolFreeStack cp)
    pure (((base, w), (M, ps)), ((gBits, offBm), offPs))

private theorem realizes_mkInitFastRtGen :
    Realizes .exact mkInitFastRtGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := InitFastRt))
      (fun w d _ => WhpLargeEnvGen w d.1 d.2)
      (fun _ _ => 0) := by
  unfold mkInitFastRtGenProg
  realize

private theorem mkInitFastRtGenProg_spec {c U V w n_max base : ℕ}
    (hth : whpThreshold c ≤ n_max) (s : Memory.State) :
    let prog := mkInitFastRtGenProg (mkWhpCoreParams c U V w n_max, base)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = mkInitFastRt c U V w n_max base ∧
    memoryCost prog s = 0 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  dsimp only
  unfold mkInitFastRtGenProg
  simp only [wp_large_w hth, wp_large_M hth, wp_large_poolSize hth,
    wp_large_globalPtrBits hth, wp_large_offBktMeta hth, wp_large_offPoolFreeStack hth,
    pure_bind]
  exact ⟨rfl, rfl, rfl, validProg_pure _⟩

/-- Step writing `overmarsRole b := 1` at `16 * b + 4` in `offBktMeta` (`d = ((rt, b), ())`). -/
@[irreducible] private def initOmRoleBodyProg : (InitFastRt × ℕ) × Unit → Memory.Prog Unit
  | ((rt, b_in), ()) => do
    let b ← pure b_in
    let one_v ← pure 1
    let idx ← pure (16 * b + 4)
    writePackedGenProg ((((ifrBase rt, ifrOffBm rt), (ifrGBits rt, ifrW rt)), idx), one_v)

private theorem memoryCost_initOmRoleBody (d : (InitFastRt × ℕ) × Unit) (s : Memory.State) :
    memoryCost (initOmRoleBodyProg d) s = 4 := by
  rcases d with ⟨⟨rt, b⟩, ⟨⟩⟩
  unfold initOmRoleBodyProg
  simp only [pure_bind, memoryCost_writePackedGen]

private def InitOmRoleBodyPre (w : ℕ) (d : (InitFastRt × ℕ) × Unit) (_s : Memory.State) : Prop :=
  InitFastRtEnv w d.1.1 ∧ d.1.2 < ifrM d.1.1

private theorem realizes_initOmRoleBody :
    Realizes .exact initOmRoleBodyProg
      (WordEncoding.encode (α := (InitFastRt × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      InitOmRoleBodyPre
      (fun _ _ => 0) := by
  unfold initOmRoleBodyProg
  realize [realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨rt, b⟩, ⟨⟩⟩
    dsimp only [InitOmRoleBodyPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hb_lt⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    generalize ifrBase rt = base at henv heq_rt
    subst heq_rt
    have hth := henv.2.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max hth
    have hseg := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.1
    have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
    dsimp only [mkInitFastRt, ifrBase, ifrW, ifrM, ifrGBits, ifrOffBm] at hb_lt ⊢
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.packed_safe_of_le hgk (by omega : 16 * b + 4 < 16 * numBucketsWhp n_max) hseg
  )

/-- From zeroed `offBktMeta`, the `initOmRoleBodyProg` fold sets `overmarsRole b := 1` for every
bucket in `4 * numBucketsWhp n_max` charges, writing only inside `offBktMeta`. -/
private theorem initOmRoleLoop_spec {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (s : Memory.State)
    (hz : ∀ idx < 16 * numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx = 0) :
    let M := numBucketsWhp n_max
    let prog := forRangeFoldProg initOmRoleBodyProg (mkInitFastRt c U V w n_max base) M ()
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 4 * M ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ idx < 16 * M,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
        if idx % 16 = 4 ∧ idx / 16 < M then 1 else 0) ∧
    (∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
      s'.mem a = s.mem a) := by
  intro M
  have hw := henv.2.1
  have hbm_b : base + offBktMeta c U V w n_max +
      packedWords (16 * M) (globalPtrBits n_max) w ≤ base + largeSpaceWhp c U V w n_max := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.1 _
  have hbm_end : offBktMeta c U V w n_max +
      packedWords (16 * M) (globalPtrBits n_max) w = offFbStart c U V w n_max := rfl
  have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  have h1_lt : 1 < 2 ^ globalPtrBits n_max :=
    Nat.one_lt_two_pow (globalPtrBits_pos_of_large henv.2.2.2.1).ne'
  set rt := mkInitFastRt c U V w n_max base
  have hstep : ∀ b < M, ∀ t : Memory.State,
      CostBoundedStep w (base + largeSpaceWhp c U V w n_max) t (initOmRoleBodyProg ((rt, b), ()))
        { mem := writePacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w t.mem
            (16 * b + 4) 1, frontier := t.frontier } () 4 := fun b hb t => by
    unfold initOmRoleBodyProg
    simp only [pure_bind]
    exact CostBoundedStep.writePackedGen hw hgk (by omega : 16 * b + 4 < 16 * M) hbm_b
  obtain ⟨-, hvp, hf, hbm, hout⟩ := validProg_forRangeFold_of_inv (n := M)
    (safe := InitOmRoleBodyPre) (F := base + largeSpaceWhp c U V w n_max) (env := rt) (init := ())
    (fun k _ t => t.frontier = s.frontier ∧
      (∀ idx < 16 * M, readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w
        t.mem idx = if idx % 16 = 4 ∧ idx / 16 < k then 1 else 0) ∧
      ∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
        t.mem a = s.mem a)
    ⟨rfl, fun idx hidx => by rw [hz idx hidx, ite_eq_right (by omega)], fun _ _ => rfl⟩
    fun b hb _ t ⟨hf, hbm, hout⟩ => by
      rw [(hstep b hb t).clientState_eq]
      refine ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hb⟩, (hstep b hb t).validProg, hf,
        fun idx hidx => ?_, fun a ha => ?_⟩
      · rw [readPacked_writePacked_update hw h1_lt
          (f := fun idx => if idx % 16 = 4 ∧ idx / 16 < b then 1 else 0) (hbm idx hidx)]
        simp only [Function.update_apply]
        have hdm := Nat.div_add_mod idx 16
        split_ifs <;> omega
      · rw [← hout a ha]; exact writePacked_outside hw _ (by omega : 16 * b + 4 < 16 * M) _
          (by omega)
  exact ⟨hf, memoryCost_forRangeFoldProg_eq (fun _ _ _ => memoryCost_initOmRoleBody _ _) M () s,
    hvp, hbm, hout⟩

/-- Step writing `poolFreeStack j := j` in `offPoolFreeStack` (`d = ((rt, j), ())`). -/
@[irreducible] private def initFreeStackBodyProg : (InitFastRt × ℕ) × Unit → Memory.Prog Unit
  | ((rt, j_in), ()) => do
    let j ← pure j_in
    writePackedGenProg ((((ifrBase rt, ifrOffPs rt), (ifrGBits rt, ifrW rt)), j), j)

private theorem memoryCost_initFreeStackBody (d : (InitFastRt × ℕ) × Unit) (s : Memory.State) :
    memoryCost (initFreeStackBodyProg d) s = 4 := by
  rcases d with ⟨⟨rt, j⟩, ⟨⟩⟩
  unfold initFreeStackBodyProg
  simp only [pure_bind, memoryCost_writePackedGen]

private def InitFreeStackBodyPre (w : ℕ) (d : (InitFastRt × ℕ) × Unit) (_s : Memory.State) : Prop :=
  InitFastRtEnv w d.1.1 ∧ d.1.2 < ifrPoolSize d.1.1

private theorem realizes_initFreeStackBody :
    Realizes .exact initFreeStackBodyProg
      (WordEncoding.encode (α := (InitFastRt × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      InitFreeStackBodyPre
      (fun _ _ => 0) := by
  unfold initFreeStackBodyProg
  realize [realizes_writePackedGen]
  rcases d with ⟨⟨rt, j⟩, ⟨⟩⟩
  dsimp only [InitFreeStackBodyPre] at h
  obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hj_lt⟩ := h
  have hw_eq := henv.2.2.1; subst hw_eq
  generalize ifrBase rt = base at henv heq_rt
  subst heq_rt
  have hseg := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.1
  have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  dsimp only [mkInitFastRt, ifrBase, ifrW, ifrPoolSize, ifrGBits, ifrOffPs] at hj_lt ⊢
  exact henv.packed_safe_of_le hgk hj_lt hseg

/-- From zeroed `offPoolFreeStack`, the `initFreeStackBodyProg` fold sets `poolFreeStack j := j`
for every pool slot in `4 * poolSizeWhp n_max` charges, writing only inside `offPoolFreeStack`. -/
private theorem initFreeStackLoop_spec {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (s : Memory.State)
    (hz : ∀ idx < poolSizeWhp n_max,
      readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w s.mem idx = 0) :
    let ps := poolSizeWhp n_max
    let prog := forRangeFoldProg initFreeStackBodyProg (mkInitFastRt c U V w n_max base) ps ()
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 4 * ps ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ idx < ps,
      readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
        idx) ∧
    (∀ a, (a < base + offPoolFreeStack c U V w n_max ∨
        base + offPoolOwner c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  intro ps
  have hw := henv.2.1
  have hps_le : ps ≤ n_max := Nat.sub_le _ _
  have hps_b : base + offPoolFreeStack c U V w n_max +
      packedWords ps (globalPtrBits n_max) w ≤ base + largeSpaceWhp c U V w n_max := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.1 _
  have hps_end : offPoolFreeStack c U V w n_max +
      packedWords ps (globalPtrBits n_max) w = offPoolOwner c U V w n_max := rfl
  have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  set rt := mkInitFastRt c U V w n_max base
  have hstep : ∀ j < ps, ∀ t : Memory.State,
      CostBoundedStep w (base + largeSpaceWhp c U V w n_max) t (initFreeStackBodyProg ((rt, j), ()))
        { mem := writePacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w
            t.mem j j, frontier := t.frontier } () 4 := fun j hj t => by
    unfold initFreeStackBodyProg
    simp only [pure_bind]
    exact CostBoundedStep.writePackedGen hw hgk hj hps_b
  obtain ⟨-, hvp, hf, hps_r, hout⟩ := validProg_forRangeFold_of_inv (n := ps)
    (safe := InitFreeStackBodyPre) (F := base + largeSpaceWhp c U V w n_max) (env := rt)
    (init := ())
    (fun k _ t => t.frontier = s.frontier ∧
      (∀ idx < ps, readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w
        t.mem idx = if idx < k then idx else 0) ∧
      ∀ a, (a < base + offPoolFreeStack c U V w n_max ∨ base + offPoolOwner c U V w n_max ≤ a) →
        t.mem a = s.mem a)
    ⟨rfl, fun idx hidx => by rw [hz idx hidx, ite_eq_right (Nat.not_lt_zero _)], fun _ _ => rfl⟩
    fun j hj _ t ⟨hf, hps, hout⟩ => by
      rw [(hstep j hj t).clientState_eq]
      refine ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hj⟩, (hstep j hj t).validProg, hf,
        fun idx hidx => ?_, fun a ha => ?_⟩
      · rw [readPacked_writePacked_update hw
          (lt_two_pow_globalPtrBits_of_le_n_max (hj.le.trans hps_le))
          (f := fun idx => if idx < j then idx else 0) (hps idx hidx)]
        simp only [Function.update_apply]
        split_ifs <;> omega
      · rw [← hout a ha]; exact writePacked_outside hw _ hj _ (by omega)
  exact ⟨hf, memoryCost_forRangeFoldProg_eq (fun _ _ _ => memoryCost_initFreeStackBody _ _) ps () s,
    hvp, fun idx hidx => (hps_r idx hidx).trans (ite_eq_left hidx), hout⟩

/-- Write the five non-zero initial fast-state header words (`d = (base, poolSize)`). -/
@[irreducible] private def initFastHdrsProg : ℕ × ℕ → Memory.Prog Unit
  | (base_in, ps_in) => do
    let base ← pure base_in
    let ps ← pure ps_in
    let one_v ← pure 1
    let five_v ← pure 5
    let a1 ← pure (base + hdrPoolFreeTop)
    let a4 ← pure (base + hdrRebStage)
    let a12 ← pure (base + hdrBuf0NodeAlloc)
    let a14 ← pure (base + hdrBuf1NodeAlloc)
    Memory.write base one_v
    Memory.write a1 ps
    Memory.write a4 five_v
    Memory.write a12 one_v
    Memory.write a14 one_v

private theorem realizes_initFastHdrs :
    Realizes .exact initFastHdrsProg
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (base, _) _ => 3 ≤ w ∧ Fits w (base + 32))
      (fun _ _ => 0) := by
  unfold initFastHdrsProg
  realize
  all_goals (
    rcases d with ⟨base, ps⟩
    obtain ⟨hw3, hfit32⟩ := h
    first
    | fits
    | exact hfit32.of_le (by wram_omega)
  )

/-- On a zeroed header block `[base, base + 32)`, `initFastHdrsProg` writes the header words
`1, ps, 5, 1, 1` at offsets `0, 1, 4, 12, 14` in five charges and changes nothing else. -/
private theorem initFastHdrsProg_step {w F base ps : ℕ}
    (h32 : base + 32 ≤ F) (hw3 : 3 ≤ w) (hps_fit : Fits w ps) (s : Memory.State)
    (hz : ∀ off < 32, s.mem (base + off) = 0) :
    (∀ t, memoryCost (initFastHdrsProg (base, ps)) t = 5) ∧
    ∃ m, CostBoundedStep w F s (initFastHdrsProg (base, ps))
        { mem := m, frontier := s.frontier } () 5 ∧
      (∀ off < 32, m (base + off) =
        if off = 1 then ps else if off = 4 then 5
        else if off = 0 ∨ off = 12 ∨ off = 14 then 1 else 0) ∧
      ∀ a, (a < base ∨ base + 32 ≤ a) → m a = s.mem a := by
  have ha : ∀ off < 32, base + off < F := fun _ _ => by omega
  unfold initFastHdrsProg
  simp only [pure_bind]
  refine ⟨fun _ => rfl, _, CostBoundedStep.mono
    ((CostBoundedStep.memWrite (by omega : base < F) (by fits)).bind <|
      (CostBoundedStep.memWrite (ha hdrPoolFreeTop (by decide)) hps_fit).bind <|
      (CostBoundedStep.memWrite (ha hdrRebStage (by decide)) (by fits)).bind <|
      (CostBoundedStep.memWrite (ha hdrBuf0NodeAlloc (by decide)) (by fits)).bind <|
      CostBoundedStep.memWrite (ha hdrBuf1NodeAlloc (by decide)) (by fits)) le_rfl,
    fun off hoff => ?_, fun a ha => ?_⟩ <;>
  simp only [Function.update_apply, hdrPoolFreeTop, hdrRebStage, hdrBuf0NodeAlloc,
    hdrBuf1NodeAlloc] <;>
  split_ifs <;> first | omega | exact hz off hoff

/-- Initialize `emptyFastState n_max` at `base` (`d = (cp, base)`). -/
@[irreducible] def initFastGenProg : WhpCoreParams × ℕ → Memory.Prog Unit
  | d => do
    let rt ← mkInitFastRtGenProg d
    forRangeFoldProg initOmRoleBodyProg rt (ifrM rt) ()
    forRangeFoldProg initFreeStackBodyProg rt (ifrPoolSize rt) ()
    initFastHdrsProg (ifrBase rt, ifrPoolSize rt)

theorem realizes_initFastGen :
    Realizes .exact initFastGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => WhpLargeEnvGen w d.1 d.2)
      (fun _ _ => 0) := by
  have hOm := realizes_forRangeFoldProg realizes_initOmRoleBody fun d s =>
    (memoryCost_initOmRoleBody d s).symm ▸ Nat.succ_le_succ (Nat.zero_le 3)
  have hFs := realizes_forRangeFoldProg realizes_initFreeStackBody fun d s =>
    (memoryCost_initFreeStackBody d s).symm ▸ Nat.succ_le_succ (Nat.zero_le 3)
  unfold initFastGenProg
  realize [realizes_mkInitFastRtGen, hOm, hFs, realizes_initFastHdrs]
  all_goals (
    rcases d with ⟨cp, base⟩
    obtain ⟨c, U, V, w₀, n_max, henv, rfl⟩ := h
    obtain rfl := henv.2.2.1
    have hth := henv.2.2.2.1
    have hw3 := WhpLargeEnv.three_le_w henv
    have h32_sp : 32 ≤ largeSpaceWhp c U V w n_max := by wram_omega
    obtain ⟨hmk_st, hmk_res, _, _⟩ := mkInitFastRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s
    simp only [hmk_st, hmk_res] at *
    try dsimp only [mkInitFastRt, ifrBase, ifrM, ifrPoolSize] at *
    first
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial fun k hk _ _ _ =>
        ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hk⟩, trivial⟩
    | exact hw3
    | exact henv.fits_largeSpace.of_le (by omega)
  )

/-- Exact specification of `initFastGenProg`: starting from zeroed headers `[base, base + 32)` and
zeroed body `[base + offQuotWhp c w n_max, base + largeSpaceWhp c U V w n_max)` with
`SeedWhpMemRep` on `[base + 32, base + offQuotWhp c w n_max)`, establishes `FastMemRep` for
`emptyFastState n_max` in `initFastCostWhp n_max` deterministic memory operations. -/
theorem initFastGenProg_spec {c U V w n_max base : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hz_hdr : ∀ a, base ≤ a → a < base + 32 → s.mem a = 0)
    (hz_body : ∀ a, base + offQuotWhp c w n_max ≤ a →
      a < base + largeSpaceWhp c U V w n_max → s.mem a = 0) :
    let prog := initFastGenProg (mkWhpCoreParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    SeedWhpMemRep base c U w n_max θ s'.mem ∧
    FastMemRep base c U V w n_max (emptyFastState n_max) s'.mem ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s = initFastCostWhp n_max ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  have hw := henv.2.1
  obtain ⟨hq_end, hv_end, _, hls_end, _, _, hbp_end, _, hpo_end, _, _, _, htc0_end, htc1_end,
    htm0_end, htm1_end, _, _⟩ := WhpLargeEnv.seg_end_le c U V w n_max
  have hch := largeOffsetChain c U V w n_max
  set rt := mkInitFastRt c U V w n_max base
  have hmk := mkInitFastRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
    (base := base) henv.2.2.2.1 s
  -- The run: two loops fill the bucket-metadata and pool-free-stack tables of the zeroed body,
  -- then the header words are written.
  set p1 := forRangeFoldProg initOmRoleBodyProg rt (numBucketsWhp n_max) ()
  set p2 := forRangeFoldProg initFreeStackBodyProg rt (poolSizeWhp n_max) ()
  obtain ⟨hf1, hmc1, hvp1, hbm1, hout1⟩ :=
    initOmRoleLoop_spec henv s fun idx (hidx : idx < 16 * numBucketsWhp n_max) =>
      readPacked_eq_zero_of_zero_range hw hidx fun a ha1 ha2 => hz_body a (by omega) (by omega)
  set s1 := (Memory.spec 0).clientState s p1
  obtain ⟨hf2, hmc2, hvp2, hps2, hout2⟩ :=
    initFreeStackLoop_spec henv s1 fun idx (hidx : idx < poolSizeWhp n_max) =>
      readPacked_eq_zero_of_zero_range hw hidx fun a ha1 ha2 =>
        (hout1 a (Or.inr (by omega))).trans (hz_body a (by omega) (by omega))
  set s2 := (Memory.spec 0).clientState s1 p2
  obtain ⟨hmc3, m, h3, hhdr, hkeep⟩ := initFastHdrsProg_step
    (F := base + largeSpaceWhp c U V w n_max) (base := base) (ps := poolSizeWhp n_max) (by omega)
    (WhpLargeEnv.three_le_w henv) (henv.fits_of_le_n_max (Nat.sub_le _ _)) s2 fun off hoff =>
      (hout2 _ (Or.inl (by omega))).trans
        ((hout1 _ (Or.inl (by omega))).trans (hz_hdr _ (by omega) (by omega)))
  obtain ⟨hst, -, -, hvp⟩ : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (initFastGenProg (mkWhpCoreParams c U V w n_max, base))
      { mem := m, frontier := s2.frontier } () (0 + (4 * numBucketsWhp n_max +
        (4 * poolSizeWhp n_max + 5))) := by
    unfold initFastGenProg
    exact (CostBoundedStep.of hmk).bind <|
      (⟨rfl, rfl, hmc1.le, hvp1⟩ : CostBoundedStep _ _ s p1 s1 _ _).bind <|
      (⟨rfl, rfl, hmc2.le, hvp2⟩ : CostBoundedStep _ _ s1 p2 s2 _ _).bind h3
  -- Outside the header block and the two filled tables, the memory is the initial one.
  have hm : ∀ a, (a < base ∨ base + 32 ≤ a) →
      (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
      (a < base + offPoolFreeStack c U V w n_max ∨ base + offPoolOwner c U V w n_max ≤ a) →
      m a = s.mem a := fun a h0 h1 h2 => (hkeep a h0).trans ((hout2 a h2).trans (hout1 a h1))
  -- So every other packed table of the body reads `0`.
  have rz : ∀ {off k N idx}, idx < N → offQuotWhp c w n_max ≤ off ∧
      off + packedWords N k w ≤ largeSpaceWhp c U V w n_max ∧
      (off + packedWords N k w ≤ offBktMeta c U V w n_max ∨ offFbStart c U V w n_max ≤ off) ∧
      (off + packedWords N k w ≤ offPoolFreeStack c U V w n_max ∨
        offPoolOwner c U V w n_max ≤ off) →
      readPacked (base + off) k w m idx = 0 := fun hidx hoff =>
    readPacked_eq_zero_of_zero_range hw hidx fun a ha1 ha2 =>
      (hm a (by omega) (by omega) (by omega)).trans (hz_body a (by omega) (by omega))
  have hbm : ∀ idx < 16 * numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w m idx =
        if idx % 16 = 4 ∧ idx / 16 < numBucketsWhp n_max then 1 else 0 := fun idx hidx =>
    (readPacked_congr hw (fun a ⟨ha1, ha2⟩ => (hkeep a (Or.inr (by omega))).trans
      (hout2 a (Or.inl (by omega)))) hidx).trans (hbm1 idx hidx)
  have hps : ∀ j < poolSizeWhp n_max,
      readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w m j = j :=
    fun j hj => (readPacked_congr hw (fun a ⟨ha1, ha2⟩ => hkeep a (Or.inr (by omega))) hj).trans
      (hps2 j hj)
  have hmt_pos : 1 ≤ maxTrieNodesWhp c n_max := by wram_omega
  have hbuf : ∀ ep, ep = 0 ∨ ep = 1 → BufTrieMemRep base c U V w n_max ep emptyBufTrie m := by
    rintro ep (rfl | rfl) <;> dsimp only [BufTrieMemRep, emptyBufTrie] <;>
      simp only [Nat.one_ne_zero, ↓reduceIte] <;>
      exact ⟨hmt_pos, Nat.zero_le _, hhdr _ (by decide), hhdr _ (by decide),
        fun u hu ch hch => rz (show u * 2 ^ bCharWhp n_max + ch < trieChildEntriesWhp c n_max from
          mul_add_lt_mul_bound hu hch) (by omega), fun u h1 hlt => by omega,
        fun u hu => ⟨rz (show 4 * u + 2 < 6 * maxTrieNodesWhp c n_max by omega) (by omega),
          fun h => absurd rfl h⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  dsimp only
  rw [hst]
  refine ⟨SeedWhpMemRep.congr_hash hw
      (fun a ha1 ha2 => (hm a (by omega) (by omega) (by omega)).symm) hseed, ?_,
    hf2.trans hf1, ?_, hvp, fun a ha => hm a (by omega) (by omega) (by omega)⟩
  · dsimp only [FastMemRep, emptyFastState, BTreeSliceMemRep, zeroBTreeSlice]
    refine ⟨Nat.zero_le _, hhdr _ (by decide), hhdr _ (by decide), hhdr _ (by decide),
      hhdr _ (by decide), hhdr _ (by decide), hhdr _ (by decide), hhdr _ (by decide),
      hhdr _ (by decide), hhdr _ (by decide), hhdr _ (by decide), hhdr _ (by decide),
      hhdr _ (by decide), fun i hi => ⟨rz hi (by omega), rz hi (by omega)⟩,
      fun b hb loc hloc => rz (mul_add_lt_mul_bound hb hloc) (by omega),
      fun b hb => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun b hb k hk => rz (mul_add_lt_mul_bound hb hk) (by omega),
      fun j hj => ⟨(hps j hj).trans (ite_eq_left hj).symm, rz hj (by omega)⟩,
      fun sIdx hsIdx => ⟨Nat.zero_le _, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      hbuf 0 (.inl rfl), hbuf 1 (.inr rfl), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    -- The remaining entries are bucket-metadata words: `overmarsRole` is `1`, the rest `0`.
    all_goals rw [hbm _ (by omega)]; split_ifs <;> omega
  · unfold initFastGenProg
    simp only [memoryCost_bind', hmk.1, hmk.2.1, hmk.2.2.1]
    dsimp only [mkInitFastRt, ifrBase, ifrM, ifrPoolSize, p1, p2, s1, s2, rt] at hmc1 hmc2 hmc3 ⊢
    rw [hmc1, hmc2, hmc3, initFastCostWhp]
    omega

/-! ## Section 3: Scratch-Free `checkGoodSeedOnStateGenProg` -/

/-- Compact 11-word runtime bundle for `checkGoodSeedOnStateGenProg`:
`((((base, w), (nMax, M)), ((delta, sMax), (gBits, qBits))), ((offFb, offQ), offBm))`. -/
private abbrev ChkRt : Type :=
  (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ℕ)

private def ckBase (crt : ChkRt) : ℕ := crt.1.1.1.1
private def ckW (crt : ChkRt) : ℕ := crt.1.1.1.2
private def ckNMax (crt : ChkRt) : ℕ := crt.1.1.2.1
private def ckM (crt : ChkRt) : ℕ := crt.1.1.2.2
private def ckDelta (crt : ChkRt) : ℕ := crt.1.2.1.1
private def ckSMax (crt : ChkRt) : ℕ := crt.1.2.1.2
private def ckGBits (crt : ChkRt) : ℕ := crt.1.2.2.1
private def ckQBits (crt : ChkRt) : ℕ := crt.1.2.2.2
private def ckOffFb (crt : ChkRt) : ℕ := crt.2.1.1
private def ckOffQ (crt : ChkRt) : ℕ := crt.2.1.2
private def ckOffBm (crt : ChkRt) : ℕ := crt.2.2

/-- Construct `ChkRt` for `(c, U, V, w, n_max, base)`. -/
private def mkChkRt (c U V w n_max base : ℕ) : ChkRt :=
  ((((base, w), (n_max, numBucketsWhp n_max)),
    ((deltaWhp n_max, sMaxWhp c n_max), (globalPtrBits n_max, quotBitsWhp U n_max))),
   ((offFbStart c U V w n_max, offQuotWhp c w n_max), offBktMeta c U V w n_max))

/-- Parameter-free `ChkRt` envelope (`crt` only, for subroutines not reading hash tables). -/
private def ChkRtEnvGen (w : ℕ) (crt : ChkRt) : Prop :=
  ∃ c U V w₀ n_max, WhpLargeEnv c U V w₀ n_max w (ckBase crt) ∧
    crt = mkChkRt c U V w₀ n_max (ckBase crt)

/-- Combined `(ChkRt, HashRt)` + `SeedWhpMemRep` envelope. -/
private def ChkHashEnv (w : ℕ) (crt : ChkRt) (hrt : HashRt) (s : Memory.State) : Prop :=
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max),
    WhpLargeEnv c U V w₀ n_max w (ckBase crt) ∧
    crt = mkChkRt c U V w₀ n_max (ckBase crt) ∧
    hrt = mkHashRt c U w₀ n_max (ckBase crt) ∧
    SeedWhpMemRep (ckBase crt) c U w₀ n_max θ s.mem

@[irreducible] private def mkChkRtGenProg : WhpCoreParams × ℕ → Memory.Prog ChkRt
  | (cp, base_in) => do
    let base ← pure base_in
    let p1 ← pure ((base, wpW cp), (wpNMax cp, wpM cp))
    let p2 ← pure ((wpDelta cp, wpSMax cp), (wpGlobalPtrBits cp, wpQuotBits cp))
    let p3 ← pure ((wpOffFbStart cp, wpOffQuot cp), wpOffBktMeta cp)
    pure ((p1, p2), p3)

private theorem realizes_mkChkRtGen :
    Realizes .exact mkChkRtGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := ChkRt))
      (fun w d _ => WhpLargeEnvGen w d.1 d.2)
      (fun _ _ => 0) := by
  unfold mkChkRtGenProg
  realize

private theorem mkChkRtGenProg_spec {c U V w n_max base : ℕ}
    (hth : whpThreshold c ≤ n_max) (s : Memory.State) :
    let prog := mkChkRtGenProg (mkWhpCoreParams c U V w n_max, base)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = mkChkRt c U V w n_max base ∧
    memoryCost prog s = 0 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  dsimp only
  unfold mkChkRtGenProg
  simp only [wp_large_w hth, wp_large_nMax hth, wp_large_M hth,
    wp_large_delta hth, wp_large_sMax hth, wp_large_globalPtrBits hth, wp_large_quotBits hth,
    wp_large_offFbStart hth, wp_large_offQuot hth, wp_large_offBktMeta hth, pure_bind]
  exact ⟨rfl, rfl, rfl, validProg_pure _⟩

private theorem chk_fb_safe {c U V w n_max base idx : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hidx : idx < numBucketsWhp n_max + 1) :
    ∃ N, True ∧ 0 < w ∧ globalPtrBits n_max ≤ w ∧ idx < N ∧
      Fits w (base + offFbStart c U V w n_max + packedWords N (globalPtrBits n_max) w) := by
  obtain ⟨N, _, h1, h2, h3, h4⟩ :=
    henv.packed_safe_of_le (globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1) hidx
      (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
  exact ⟨N, trivial, h1, h2, h3, h4⟩

private theorem chk_quot_safe {c U V w n_max base idx : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hidx : idx < n_max) :
    ∃ N, True ∧ 0 < w ∧ quotBitsWhp U n_max ≤ w ∧ idx < N ∧
      Fits w (base + offQuotWhp c w n_max + packedWords N (quotBitsWhp U n_max) w) := by
  obtain ⟨N, _, h1, h2, h3, h4⟩ :=
    henv.packed_safe_of_le ((Nat.sub_le _ _).trans (keyBits_le_w henv.2.2.2.2.2.1)) hidx
      (WhpLargeEnv.seg_end_le c U V w n_max).1
  exact ⟨N, trivial, h1, h2, h3, h4⟩

/-! ### Part 3a: Bucket load-balance loop (`checkAllBalancedCsr`) -/

/-- Step checking `checkBalancedBucketNat M δ N (fbStart (b + 1) - fbStart b)`
(`d = (((crt, N), b), okAcc)`). -/
@[irreducible] private def chkBalBodyProg : ((ChkRt × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((crt, N_in), b_in), ok_in) => do
    let N ← pure N_in
    let b ← pure b_in
    let okAcc ← pure ok_in
    let M ← pure (ckM crt)
    let δ ← pure (ckDelta crt)
    let zero_v ← pure 0
    let one_v ← pure 1
    let b1 ← pure (b + one_v)
    let lo ← readPackedGenProg (((ckBase crt, ckOffFb crt), (ckGBits crt, ckW crt)), b)
    let hi ← readPackedGenProg (((ckBase crt, ckOffFb crt), (ckGBits crt, ckW crt)), b1)
    let qN ← pure (N / M)
    let rN ← pure (N % M)
    let ub ← pure (qN + δ)
    if okAcc = one_v then
      if lo ≤ hi then
        let xb ← pure (hi - lo)
        if xb ≤ ub then
          if rN = zero_v then
            if δ ≤ qN then
              let lb0 ← pure (qN - δ)
              if lb0 ≤ xb then pure one_v else pure zero_v
            else
              pure one_v
          else
            let q1 ← pure (qN + one_v)
            if δ ≤ q1 then
              let lb1 ← pure (q1 - δ)
              if lb1 ≤ xb then pure one_v else pure zero_v
            else
              pure one_v
        else
          pure zero_v
      else
        if zero_v ≤ ub then
          if rN = zero_v then
            if δ ≤ qN then
              let lb0 ← pure (qN - δ)
              if lb0 ≤ zero_v then pure one_v else pure zero_v
            else
              pure one_v
          else
            let q1 ← pure (qN + one_v)
            if δ ≤ q1 then
              let lb1 ← pure (q1 - δ)
              if lb1 ≤ zero_v then pure one_v else pure zero_v
            else
              pure one_v
        else
          pure zero_v
    else
      pure zero_v

private theorem memoryCost_chkBalBody_pos (d : ((ChkRt × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (chkBalBodyProg d) s := by
  rcases d with ⟨⟨⟨crt, N⟩, b⟩, okAcc⟩
  unfold chkBalBodyProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 1 ≤ 2 + _
  omega

private def ChkBalBodyPre (w : ℕ) (d : ((ChkRt × ℕ) × ℕ) × ℕ) (_s : Memory.State) : Prop :=
  ChkRtEnvGen w d.1.1.1 ∧ d.1.1.2 ≤ ckNMax d.1.1.1 ∧ d.1.2 < ckM d.1.1.1

private theorem realizes_chkBalBody :
    Realizes .exact chkBalBodyProg
      (WordEncoding.encode (α := ((ChkRt × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      ChkBalBodyPre
      (fun _ _ => 0) := by
  unfold chkBalBodyProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen]
  all_goals (
    rcases d with ⟨⟨⟨crt, N⟩, b⟩, okAcc⟩
    dsimp only [ChkBalBodyPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_crt⟩, hN_le, hb_lt⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    generalize ckBase crt = base at henv heq_crt
    subst heq_crt
    have hth := henv.2.2.2.1
    have hM_ge := (large_bounds_lt_n_max hth).1
    have hM_le := henv.numBuckets_le_n_max
    have h16M := sixteen_mul_numBuckets_le_n_max hth
    have hqN_le : N / numBucketsWhp n_max ≤ n_max / 1024 :=
      (Nat.div_le_div_right hN_le).trans (Nat.div_le_div_left hM_ge (by decide))
    have hdel_le : deltaWhp n_max ≤ n_max / 1024 := by
      unfold deltaWhp
      have h8 : 1 ≤ 8 * slabScale n_max := by have := slabScale_pos n_max; omega
      have hprod : 1024 ≤ numBucketsWhp n_max * (8 * slabScale n_max) := by
        calc 1024 = 1024 * 1 := rfl
          _ ≤ numBucketsWhp n_max * (8 * slabScale n_max) := Nat.mul_le_mul hM_ge h8
      exact Nat.div_le_div_left hprod (by decide)
    dsimp only [mkChkRt, ckBase, ckW, ckNMax, ckM, ckDelta, ckGBits, ckOffFb] at *
    simp only [hcs] at *
    first
    | exact henv.fits_const (by decide)
    | omega
    | exact henv.fits_of_le_n_max (by omega)
    | exact chk_fb_safe henv (by omega)
  )

private theorem chkBalLoop_spec {c U V w n_max base N : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hN_le : N ≤ n_max) (s : Memory.State) :
    let crt := mkChkRt c U V w n_max base
    let M := numBucketsWhp n_max
    let fbMem := fun b => readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w
      s.mem b
    let prog := forRangeFoldProg chkBalBodyProg (crt, N) M 1
    forRangeFoldSafe chkBalBodyProg ChkBalBodyPre w (crt, N) M 1 s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if checkAllBalancedCsr M (deltaWhp n_max) N fbMem M then 1 else 0) ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  intro crt M fbMem
  have hw := henv.2.1
  have hfb_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
  obtain ⟨hsafe, hvp, hst, hres⟩ := validProg_forRangeFold_readOnly (n := M)
    (body := chkBalBodyProg) (safe := ChkBalBodyPre) (env := (crt, N)) (s := s)
    (w := w) (F := base + largeSpaceWhp c U V w n_max)
    (fun b => if checkAllBalancedCsr M (deltaWhp n_max) N fbMem b then 1 else 0)
    fun b hb_lt => by
      generalize hok : (if checkAllBalancedCsr M (deltaWhp n_max) N fbMem b then 1 else 0) = ok
      unfold chkBalBodyProg
      refine ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hN_le, hb_lt⟩, ?_, ?_, ?_⟩
      · simp only [pure_bind]
        refine validProg_bind (validProg_readPacked hw (by omega) hfb_b) ?_
        rw [clientState_readPackedGen]
        refine validProg_bind (validProg_readPacked hw (by omega) hfb_b) ?_
        rw [clientState_readPackedGen]
        split_ifs <;> exact validProg_pure _
      · simp only [pure_bind]
        rw [clientState_bind, clientState_readPackedGen, clientState_bind,
          clientState_readPackedGen]
        split_ifs <;> rfl
      · dsimp only [crt, mkChkRt, ckBase, ckW, ckM, ckDelta, ckGBits, ckOffFb]
        simp only [pure_bind]
        rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen,
          clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen]
        dsimp only [checkAllBalancedCsr, checkBalancedBucketNat]
        rw [← hok]
        by_cases hbal0 : checkAllBalancedCsr M (deltaWhp n_max) N fbMem b = true
        · simp only [hbal0, Bool.true_and, ↓reduceIte]
          dsimp only [fbMem, M]
          have hr_beq : (N % numBucketsWhp n_max == 0) = decide (N % numBucketsWhp n_max = 0) :=
            rfl
          rw [hr_beq]
          split_ifs <;>
            simp only [clientResult_pure_whp, Bool.and_eq_true, decide_eq_true_eq] at * <;>
            omega
        · simp only [Bool.eq_false_iff.mpr hbal0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            zero_ne_one, clientResult_pure_whp]
  exact ⟨hsafe, hst, hres, hvp⟩

/-! ### Part 3b: Pairwise-distinctness loops over a key reader (`checkPairwiseDistinctOn`)

The nested loop deciding `checkPairwiseDistinctOn key len` is shared by the global `rKeyAt` check
(Part 3c) and the per-bucket salt search (Part 3d). It is parameterized by a key reader
`keyAt : α × ℕ → Memory.Prog ℕ` and specified once, against a reader that computes `key j`
read-only. `realize` needs a numeral encoding width, so each instance states its own short
`Realizes` lemmas. -/

/-- Inner step of `checkNoEqBefore key target`, reading `key j` with `keyAt (cfg, j)`
(`d = (((cfg, target), j), ok)`). -/
@[irreducible] private def pdInnerBodyProg {α : Type} (keyAt : α × ℕ → Memory.Prog ℕ) :
    ((α × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((cfg, target_in), j_in), ok_in) => do
    let target ← pure target_in
    let j ← pure j_in
    let ok ← pure ok_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let kj ← keyAt (cfg, j)
    if ok = one_v then
      if kj = target then pure zero_v else pure one_v
    else
      pure zero_v

private theorem memoryCost_pdInnerBody_pos {α : Type} {keyAt : α × ℕ → Memory.Prog ℕ}
    (hpos : ∀ x s, 0 < memoryCost (keyAt x) s) (d : ((α × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (pdInnerBodyProg keyAt d) s := by
  rcases d with ⟨⟨⟨cfg, target⟩, j⟩, ok⟩
  unfold pdInnerBodyProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  have := hpos (cfg, j) s
  omega

/-- Outer step of `checkPairwiseDistinctOn key`, reading `key i` with `keyAt (cfg, i)` and running
the inner fold over `j < i` (`d = ((cfg, i), ok)`). -/
@[irreducible] private def pdOuterBodyProg {α : Type} (keyAt : α × ℕ → Memory.Prog ℕ) :
    (α × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, i_in), ok_in) => do
    let i ← pure i_in
    let ok ← pure ok_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let ki ← keyAt (cfg, i)
    let inn ← forRangeFoldProg (pdInnerBodyProg keyAt) (cfg, ki) i one_v
    if ok = one_v then pure inn else pure zero_v

private theorem memoryCost_pdOuterBody_pos {α : Type} {keyAt : α × ℕ → Memory.Prog ℕ}
    (hpos : ∀ x s, 0 < memoryCost (keyAt x) s) (d : (α × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (pdOuterBodyProg keyAt d) s := by
  rcases d with ⟨⟨cfg, i⟩, ok⟩
  unfold pdOuterBodyProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  have := hpos (cfg, i) s
  omega

/-- Inner fold over `0 .. rem - 1` decides `checkNoEqBefore key target rem`, provided
`keyAt (cfg, j)` computes `key j` read-only for `j < N`. -/
private theorem pdInnerLoop_spec {α : Type} {keyAt : α × ℕ → Memory.Prog ℕ}
    {KeyPre : ℕ → α × ℕ → Memory.State → Prop} {w F N : ℕ} {cfg : α} {key : ℕ → ℕ}
    {s : Memory.State}
    (hkey : ∀ j < N, KeyPre w (cfg, j) s ∧ (Memory.spec 0).clientState s (keyAt (cfg, j)) = s ∧
      (Memory.spec 0).clientResult s (keyAt (cfg, j)) = key j ∧ ValidProg w F s (keyAt (cfg, j)))
    (target rem : ℕ) (hle : rem ≤ N) :
    let prog := forRangeFoldProg (pdInnerBodyProg keyAt) (cfg, target) rem 1
    forRangeFoldSafe (pdInnerBodyProg keyAt) (fun w d s => KeyPre w (d.1.1.1, d.1.2) s) w
      (cfg, target) rem 1 s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if checkNoEqBefore key target rem then 1 else 0) ∧
    ValidProg w F s prog := by
  obtain ⟨hsafe, hvp, hst, hres⟩ := validProg_forRangeFold_readOnly (n := rem)
    (body := pdInnerBodyProg keyAt) (safe := fun w d s => KeyPre w (d.1.1.1, d.1.2) s)
    (env := (cfg, target)) (s := s) (F := F)
    (fun k => if checkNoEqBefore key target k then 1 else 0) fun k hk => by
      obtain ⟨hpre, hst, hres, hvp⟩ := hkey k (by omega)
      unfold pdInnerBodyProg
      simp only [pure_bind]
      refine ⟨hpre, validProg_bind hvp ?_, ?_, ?_⟩
      · rw [hst]; split_ifs <;> exact validProg_pure _
      · rw [clientState_bind, hst]; split_ifs <;> rfl
      · rw [clientResult_bind, hst, hres]
        dsimp only [checkNoEqBefore]
        by_cases hc : checkNoEqBefore key target k = true
        · by_cases he : key k = target <;> simp [hc, he]
        · simp [Bool.eq_false_iff.mpr hc]
  exact ⟨hsafe, hst, hres, hvp⟩

/-- The inner fold that `pdOuterBodyProg` runs at index `i < N`, after reading `key i`, is safe. -/
private theorem pdOuterStep_inner_safe {α : Type} {keyAt : α × ℕ → Memory.Prog ℕ}
    {KeyPre : ℕ → α × ℕ → Memory.State → Prop} {w F N : ℕ} {cfg : α} {key : ℕ → ℕ}
    {s : Memory.State}
    (hkey : ∀ j < N, KeyPre w (cfg, j) s ∧ (Memory.spec 0).clientState s (keyAt (cfg, j)) = s ∧
      (Memory.spec 0).clientResult s (keyAt (cfg, j)) = key j ∧ ValidProg w F s (keyAt (cfg, j)))
    {i : ℕ} (hi : i < N) :
    forRangeFoldSafe (pdInnerBodyProg keyAt) (fun w d s => KeyPre w (d.1.1.1, d.1.2) s) w
      (cfg, (Memory.spec 0).clientResult s (keyAt (cfg, i))) i 1
      ((Memory.spec 0).clientState s (keyAt (cfg, i))) := by
  rw [(hkey i hi).2.1]
  exact (pdInnerLoop_spec hkey _ i hi.le).1

/-- Outer fold over `0 .. rem - 1` decides `checkPairwiseDistinctOn key rem`, provided
`keyAt (cfg, j)` computes `key j` read-only for `j < N`. -/
private theorem pdOuterLoop_spec {α : Type} {keyAt : α × ℕ → Memory.Prog ℕ}
    {KeyPre : ℕ → α × ℕ → Memory.State → Prop} {w F N : ℕ} {cfg : α} {key : ℕ → ℕ}
    {s : Memory.State}
    (hkey : ∀ j < N, KeyPre w (cfg, j) s ∧ (Memory.spec 0).clientState s (keyAt (cfg, j)) = s ∧
      (Memory.spec 0).clientResult s (keyAt (cfg, j)) = key j ∧ ValidProg w F s (keyAt (cfg, j)))
    (rem : ℕ) (hle : rem ≤ N) :
    let prog := forRangeFoldProg (pdOuterBodyProg keyAt) cfg rem 1
    forRangeFoldSafe (pdOuterBodyProg keyAt) (fun w d s => KeyPre w (d.1.1, d.1.2) s) w cfg rem
      1 s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if checkPairwiseDistinctOn key rem then 1 else 0) ∧
    ValidProg w F s prog := by
  obtain ⟨hsafe, hvp, hst, hres⟩ := validProg_forRangeFold_readOnly (n := rem)
    (body := pdOuterBodyProg keyAt) (safe := fun w d s => KeyPre w (d.1.1, d.1.2) s)
    (env := cfg) (s := s) (F := F)
    (fun k => if checkPairwiseDistinctOn key k then 1 else 0) fun k hk => by
      obtain ⟨hpre, hst, hres, hvp⟩ := hkey k (by omega)
      obtain ⟨_, hin_st, hin_res, hin_vp⟩ := pdInnerLoop_spec hkey (key k) k (by omega)
      unfold pdOuterBodyProg
      simp only [pure_bind]
      refine ⟨hpre, validProg_bind hvp ?_, ?_, ?_⟩
      · rw [hst, hres]; refine validProg_bind hin_vp ?_; rw [hin_st]
        split_ifs <;> exact validProg_pure _
      · rw [clientState_bind, hst, hres, clientState_bind, hin_st]; split_ifs <;> rfl
      · rw [clientResult_bind, hst, hres, clientResult_bind, hin_st, hin_res]
        dsimp only [checkPairwiseDistinctOn]
        by_cases hc1 : checkPairwiseDistinctOn key k = true <;>
          by_cases hc2 : checkNoEqBefore key (key k) k = true
        · simp [hc1, hc2]
        · simp [hc1, Bool.eq_false_iff.mpr hc2]
        · simp [Bool.eq_false_iff.mpr hc1]
        · simp [Bool.eq_false_iff.mpr hc1]
  exact ⟨hsafe, hst, hres, hvp⟩

/-- `ChkHashEnv` ensures `1` fits in a `w`-bit word. -/
private theorem ChkHashEnv.fits_one {w : ℕ} {crt : ChkRt} {hrt : HashRt} {s : Memory.State}
    (h : ChkHashEnv w crt hrt s) : Fits w 1 := by
  obtain ⟨c, U, V, w₀, n_max, θ, henv, -, -, -⟩ := h
  have hw_eq := henv.2.2.1; subst hw_eq
  exact henv.fits_const (by decide)

/-! ### Part 3c: Pairwise-distinct `rKeyAt` check (`checkPairwiseDistinctOn rKeyAt N`) -/

/-- Compute `rKeyAt i` on raw CSR memory (`d = ((crt, hrt), i)` with `i < ckNMax crt`). -/
@[irreducible] private def csrRKeyAtProg : (ChkRt × HashRt) × ℕ → Memory.Prog ℕ
  | ((crt, hrt), i_in) => do
    let i ← pure i_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let sb ← scanBucketLoopProg
      (((((ckBase crt, ckOffFb crt), (ckGBits crt, ckW crt)), (one_v, i)), (zero_v, zero_v)),
       ckM crt)
    let q ← readPackedGenProg (((ckBase crt, ckOffQ crt), (ckQBits crt, ckW crt)), i)
    rKeyOfQuotRtProg ((hrt, sb.2), q)

private theorem memoryCost_csrRKeyAt_pos (d : (ChkRt × HashRt) × ℕ) (s : Memory.State) :
    0 < memoryCost (csrRKeyAtProg d) s := by
  rcases d with ⟨⟨crt, hrt⟩, i⟩
  unfold csrRKeyAtProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readPackedGen]
  omega

private def CsrRKeyAtPre (w : ℕ) (d : (ChkRt × HashRt) × ℕ) (s : Memory.State) : Prop :=
  ChkHashEnv w d.1.1 d.1.2 s ∧ d.2 < ckNMax d.1.1

private theorem realizes_csrRKeyAt :
    Realizes .exact csrRKeyAtProg
      (WordEncoding.encode (α := (ChkRt × HashRt) × ℕ))
      (WordEncoding.encode (α := ℕ))
      CsrRKeyAtPre
      (fun _ _ => 0) := by
  unfold csrRKeyAtProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_scanBucketLoop, realizes_readPackedGen, realizes_rKeyOfQuotRt]
  all_goals (
    rcases d with ⟨⟨crt, hrt⟩, i⟩
    dsimp only [CsrRKeyAtPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, θ, henv, heq_crt, heq_hrt, hseed⟩, hi_lt⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    generalize ckBase crt = base at henv heq_crt heq_hrt hseed
    subst heq_crt; subst heq_hrt
    obtain ⟨hsb_sf, hsb_st, _, _⟩ :=
      scanBucketLoop_invariant (target := i) henv (Or.inl ⟨rfl, rfl⟩) (s := s)
    dsimp only [mkChkRt, ckBase, ckW, ckNMax, ckM, ckGBits, ckQBits, ckOffFb, ckOffQ] at hi_lt ⊢
    simp only [hsb_st, hcs] at *
    first
    | exact henv.fits_const (by decide)
    | exact hsb_sf
    | exact chk_quot_safe henv hi_lt
    | exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed,
        readPacked_lt (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem i⟩
  )

/-- Shared specification for `scanBucketLoopProg` followed by `readPackedGenProg` at `idx` and a
read-only continuation `k b q`. -/
private theorem csrLookupQuot_bind_spec {c U V w n_max base idx r : ℕ} {s : Memory.State}
    {k : ℕ → ℕ → Memory.Prog ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hidx : idx < n_max)
    (hk :
      let b := csrBucketOfIdx
        (fun b => readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem b)
        idx (numBucketsWhp n_max)
      let q := readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem idx
      (Memory.spec 0).clientState s (k b q) = s ∧
      (Memory.spec 0).clientResult s (k b q) = r ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s (k b q)) :
    let crt := mkChkRt c U V w n_max base
    let prog := do
      let sb ← scanBucketLoopProg
        (((((ckBase crt, ckOffFb crt), (ckGBits crt, ckW crt)), (1, idx)), (0, 0)), ckM crt)
      let q ← readPackedGenProg (((ckBase crt, ckOffQ crt), (ckQBits crt, ckW crt)), idx)
      k sb.2 q
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = r ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  intro crt prog
  have hq_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).1
  obtain ⟨_, hsb_st, hsb_res, hsb_vp⟩ :=
    scanBucketLoop_invariant (target := idx) henv (Or.inl ⟨rfl, rfl⟩) (s := s)
  simp only [Nat.one_mul] at hsb_res
  dsimp only [prog, crt, mkChkRt, ckBase, ckW, ckM, ckGBits, ckQBits, ckOffFb, ckOffQ]
  refine ⟨?_, ?_, ?_⟩
  · rw [clientState_bind, hsb_st, hsb_res, clientState_bind, clientState_readPackedGen,
      clientResult_readPackedGen]; exact hk.1
  · rw [clientResult_bind, hsb_st, hsb_res, clientResult_bind, clientState_readPackedGen,
      clientResult_readPackedGen]; exact hk.2.1
  · refine validProg_bind hsb_vp ?_; rw [hsb_st, hsb_res]
    refine validProg_bind (validProg_readPacked henv.2.1 hidx hq_b) ?_
    rw [clientState_readPackedGen, clientResult_readPackedGen]; exact hk.2.2

/-- `csrRKeyAtProg` reads `rKeyAt i` read-only for every `i < n_max`: the key-reader
specification consumed by `pdOuterLoop_spec`. -/
private theorem csrRKeyAtProg_spec {c U V w n_max base : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let ch := (mkChkRt c U V w n_max base, mkHashRt c U w n_max base)
    let fbMem := fun b => readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w
      s.mem b
    let qMem := fun idx => readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w
      s.mem idx
    ∀ i < n_max,
    let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt)
      (csrBucketOfIdx fbMem i (numBucketsWhp n_max)) (qMem i)
    CsrRKeyAtPre w (ch, i) s ∧
    (Memory.spec 0).clientState s (csrRKeyAtProg (ch, i)) = s ∧
    (Memory.spec 0).clientResult s (csrRKeyAtProg (ch, i)) =
      (if h : kv < U then fpReducedKey c U n_max θ.fp ⟨kv, h⟩ else 0) ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s (csrRKeyAtProg (ch, i)) := by
  intro ch fbMem qMem i hi
  obtain ⟨hrk_st, hrk_res, _, hrk_vp⟩ := rKeyOfQuotRtProg_spec
    (b := csrBucketOfIdx fbMem i (numBucketsWhp n_max)) (q := qMem i) henv hseed (s := s)
  refine ⟨⟨⟨c, U, V, w, n_max, θ, henv, rfl, rfl, hseed⟩, hi⟩, ?_⟩
  dsimp only [ch]; unfold csrRKeyAtProg; simp only [pure_bind]
  exact csrLookupQuot_bind_spec
    (k := fun b q => rKeyOfQuotRtProg ((mkHashRt c U w n_max base, b), q))
    henv hi ⟨hrk_st, hrk_res, hrk_vp⟩

private theorem realizes_rKeyInnerBody :
    Realizes .exact (pdInnerBodyProg csrRKeyAtProg)
      (WordEncoding.encode (α := (((ChkRt × HashRt) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => CsrRKeyAtPre w (d.1.1.1, d.1.2) s)
      (fun _ _ => 0) := by
  unfold pdInnerBodyProg
  realize [realizes_csrRKeyAt]
  all_goals first
    | exact h
    | fits [h.1.fits_one]

private theorem realizes_rKeyOuterBody :
    Realizes .exact (pdOuterBodyProg csrRKeyAtProg)
      (WordEncoding.encode (α := ((ChkRt × HashRt) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => CsrRKeyAtPre w (d.1.1, d.1.2) s)
      (fun _ _ => 0) := by
  have hInner := realizes_forRangeFoldProg realizes_rKeyInnerBody
    (memoryCost_pdInnerBody_pos memoryCost_csrRKeyAt_pos)
  unfold pdOuterBodyProg
  realize [realizes_csrRKeyAt, hInner]
  all_goals first
    | exact h
    | fits [h.1.fits_one]
    | (rcases d with ⟨⟨⟨crt, hrt⟩, i⟩, ok⟩
       obtain ⟨⟨c, U, V, w₀, n_max, θ, henv, heq_crt, heq_hrt, hseed⟩, hi⟩ := h
       have hw_eq := henv.2.2.1; subst hw_eq
       generalize ckBase crt = base at henv heq_crt heq_hrt hseed
       subst heq_crt; subst heq_hrt
       exact pdOuterStep_inner_safe (csrRKeyAtProg_spec henv hseed) hi)

/-! ### Part 3d: Per-bucket collision-free salt discovery (`findSaltInRange` into `offBktMeta`) -/

/-- Compute `fpAt salt (lo + t)` on raw CSR memory (`d = ((((crt, hrt), salt), lo), t)`). -/
@[irreducible] private def csrFpAtProg : (((ChkRt × HashRt) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((crt, hrt), salt_in), lo_in), t_in) => do
    let salt ← pure salt_in
    let idx ← pure (lo_in + t_in)
    let zero_v ← pure 0
    let one_v ← pure 1
    let sb ← scanBucketLoopProg
      (((((ckBase crt, ckOffFb crt), (ckGBits crt, ckW crt)), (one_v, idx)), (zero_v, zero_v)),
       ckM crt)
    let q ← readPackedGenProg (((ckBase crt, ckOffQ crt), (ckQBits crt, ckW crt)), idx)
    fpOfQuotRtProg (((hrt, salt), sb.2), q)

private theorem memoryCost_csrFpAt_pos (d : (((ChkRt × HashRt) × ℕ) × ℕ) × ℕ)
    (s : Memory.State) : 0 < memoryCost (csrFpAtProg d) s := by
  rcases d with ⟨⟨⟨ch, salt⟩, lo⟩, t⟩
  unfold csrFpAtProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readPackedGen]
  omega

private def CsrFpAtPre (w : ℕ) (d : (((ChkRt × HashRt) × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    Prop :=
  ChkHashEnv w d.1.1.1.1 d.1.1.1.2 s ∧ d.1.2 + d.2 < ckNMax d.1.1.1.1

private theorem realizes_csrFpAt :
    Realizes .exact csrFpAtProg
      (WordEncoding.encode (α := (((ChkRt × HashRt) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      CsrFpAtPre
      (fun _ _ => 0) := by
  unfold csrFpAtProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_scanBucketLoop, realizes_readPackedGen, realizes_fpOfQuotRt]
  all_goals (
    rcases d with ⟨⟨⟨⟨crt, hrt⟩, salt⟩, lo⟩, t⟩
    dsimp only [CsrFpAtPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, θ, henv, heq_crt, heq_hrt, hseed⟩, hidx_lt⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    generalize ckBase crt = base at henv heq_crt heq_hrt hseed
    subst heq_crt; subst heq_hrt
    obtain ⟨hsb_sf, hsb_st, _, _⟩ :=
      scanBucketLoop_invariant (target := lo + t) henv (Or.inl ⟨rfl, rfl⟩) (s := s)
    dsimp only [mkChkRt, ckBase, ckW, ckNMax, ckM, ckGBits, ckQBits, ckOffFb, ckOffQ] at hidx_lt ⊢
    simp only [hsb_st, hcs] at *
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | exact hsb_sf
    | exact chk_quot_safe henv hidx_lt
    | exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed,
        readPacked_lt (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem (lo + t)⟩
  )

/-- `csrFpAtProg` reads `fpAt salt (lo + t)` read-only for every `t < len` when
`lo + len ≤ n_max`: the key-reader specification consumed by `pdOuterLoop_spec`. -/
private theorem csrFpAtProg_spec {c U V w n_max base salt lo len : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hlen : lo + len ≤ n_max) :
    let cfg := (((mkChkRt c U V w n_max base, mkHashRt c U w n_max base), salt), lo)
    let fbMem := fun b => readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w
      s.mem b
    let qMem := fun k => readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem k
    ∀ t < len,
    let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt)
      (csrBucketOfIdx fbMem (lo + t) (numBucketsWhp n_max)) (qMem (lo + t))
    CsrFpAtPre w (cfg, t) s ∧
    (Memory.spec 0).clientState s (csrFpAtProg (cfg, t)) = s ∧
    (Memory.spec 0).clientResult s (csrFpAtProg (cfg, t)) =
      (if hs : salt < sMaxWhp c n_max then
        if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
       else 0) ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s (csrFpAtProg (cfg, t)) := by
  intro cfg fbMem qMem t ht
  have hidx : lo + t < n_max := by omega
  obtain ⟨hfp_st, hfp_res, _, hfp_vp⟩ := fpOfQuotRtProg_spec (salt := salt)
    (b := csrBucketOfIdx fbMem (lo + t) (numBucketsWhp n_max)) (q := qMem (lo + t)) henv hseed
    (s := s)
  refine ⟨⟨⟨c, U, V, w, n_max, θ, henv, rfl, rfl, hseed⟩, hidx⟩, ?_⟩
  dsimp only [cfg]; unfold csrFpAtProg; simp only [pure_bind]
  exact csrLookupQuot_bind_spec
    (k := fun b q => fpOfQuotRtProg (((mkHashRt c U w n_max base, salt), b), q))
    henv hidx ⟨hfp_st, hfp_res, hfp_vp⟩

private theorem realizes_fpInnerBody :
    Realizes .exact (pdInnerBodyProg csrFpAtProg)
      (WordEncoding.encode (α := (((((ChkRt × HashRt) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => CsrFpAtPre w (d.1.1.1, d.1.2) s)
      (fun _ _ => 0) := by
  unfold pdInnerBodyProg
  realize [realizes_csrFpAt]
  all_goals first
    | exact h
    | fits [h.1.fits_one]

private theorem realizes_fpOuterBody :
    Realizes .exact (pdOuterBodyProg csrFpAtProg)
      (WordEncoding.encode (α := ((((ChkRt × HashRt) × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => CsrFpAtPre w (d.1.1, d.1.2) s)
      (fun _ _ => 0) := by
  have hInner := realizes_forRangeFoldProg realizes_fpInnerBody
    (memoryCost_pdInnerBody_pos memoryCost_csrFpAt_pos)
  unfold pdOuterBodyProg
  realize [realizes_csrFpAt, hInner]
  all_goals first
    | exact h
    | fits [h.1.fits_one]
    | (rcases d with ⟨⟨⟨⟨⟨crt, hrt⟩, salt⟩, lo⟩, t⟩, ok⟩
       obtain ⟨⟨c, U, V, w₀, n_max, θ, henv, heq_crt, heq_hrt, hseed⟩, hidx⟩ := h
       have hw_eq := henv.2.2.1; subst hw_eq
       generalize ckBase crt = base at henv heq_crt heq_hrt hseed
       subst heq_crt; subst heq_hrt
       exact pdOuterStep_inner_safe
         (csrFpAtProg_spec (salt := salt) (len := t + 1) henv hseed hidx) (Nat.lt_succ_self t))

/-- Step searching candidate salt `salt = 0 .. sMax - 1` (`d = (((ch, (lo, len)), salt), prev)`). -/
@[irreducible] private def findSaltBodyProg :
    (((ChkRt × HashRt) × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | (((ch, (lo_in, len_in)), salt_in), prev_in) => do
    let lo ← pure lo_in
    let len ← pure len_in
    let salt ← pure salt_in
    let prev ← pure prev_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let _ ← Memory.read (ckBase ch.1)
    if prev = zero_v then
      let chk ← forRangeFoldProg (pdOuterBodyProg csrFpAtProg) ((ch, salt), lo) len one_v
      if chk = one_v then pure (salt + one_v) else pure zero_v
    else
      pure prev

private theorem memoryCost_findSaltBody_pos
    (d : (((ChkRt × HashRt) × (ℕ × ℕ)) × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (findSaltBodyProg d) s := by
  rcases d with ⟨⟨⟨ch, lo, len⟩, salt⟩, prev⟩
  unfold findSaltBodyProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 1 ≤ 1 + _
  omega

private def FindSaltBodyPre (w : ℕ)
    (d : (((ChkRt × HashRt) × (ℕ × ℕ)) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  ChkHashEnv w d.1.1.1.1 d.1.1.1.2 s ∧
  d.1.1.2.1 + d.1.1.2.2 ≤ ckNMax d.1.1.1.1 ∧
  d.1.2 < ckSMax d.1.1.1.1

private theorem realizes_findSaltBody :
    Realizes .exact findSaltBodyProg
      (WordEncoding.encode (α := (((ChkRt × HashRt) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      FindSaltBodyPre
      (fun _ _ => 0) := by
  have hFpOuter := realizes_forRangeFoldProg realizes_fpOuterBody
    (memoryCost_pdOuterBody_pos memoryCost_csrFpAt_pos)
  unfold findSaltBodyProg
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  realize [hFpOuter]
  all_goals (
    rcases d with ⟨⟨⟨⟨crt, hrt⟩, lo, len⟩, salt⟩, prev⟩
    dsimp only [FindSaltBodyPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, θ, henv, heq_crt, heq_hrt, hseed⟩, hlen_le, hs_lt⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    generalize ckBase crt = base at henv heq_crt heq_hrt hseed
    subst heq_crt; subst heq_hrt
    have hth := henv.2.2.2.1
    have hsMax_lt := (large_bounds_lt_n_max hth).2.2.2.2.1
    dsimp only [mkChkRt, ckBase, ckNMax, ckSMax] at hlen_le hs_lt ⊢
    simp only [hcs_r] at *
    first
    | exact henv.fits_const (by decide)
    | (have := henv.fits_hdr_addr (off := 0) (by decide); simpa using this)
    | exact henv.fits_of_le_n_max (by omega)
    | exact (pdOuterLoop_spec (csrFpAtProg_spec (salt := salt) henv hseed hlen_le) len le_rfl).1
  )

private theorem findSaltLoop_spec {c U V w n_max base lo len : ℕ}
    {θ : SeedWhp c U n_max} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hlen_le : lo + len ≤ n_max) :
    let crt := mkChkRt c U V w n_max base
    let hrt := mkHashRt c U w n_max base
    let fbMem := fun b => readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w
      s.mem b
    let qMem := fun k => readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem k
    let fpMem : ℕ → ℕ → ℕ := fun salt idx =>
      let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt)
        (csrBucketOfIdx fbMem idx (numBucketsWhp n_max)) (qMem idx)
      if hs : salt < sMaxWhp c n_max then
        if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
      else 0
    let prog := forRangeFoldProg findSaltBodyProg ((crt, hrt), (lo, len)) (sMaxWhp c n_max) 0
    forRangeFoldSafe findSaltBodyProg FindSaltBodyPre w ((crt, hrt), (lo, len))
      (sMaxWhp c n_max) 0 s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = findSaltInRange fpMem lo len (sMaxWhp c n_max) ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  intro crt hrt fbMem qMem fpMem
  have hbase_lt : base < base + largeSpaceWhp c U V w n_max := by wram_omega
  obtain ⟨hsafe, hvp, hst, hres⟩ := validProg_forRangeFold_readOnly (n := sMaxWhp c n_max)
    (body := findSaltBodyProg) (safe := FindSaltBodyPre) (env := ((crt, hrt), (lo, len))) (s := s)
    (F := base + largeSpaceWhp c U V w n_max)
    (fun k => findSaltInRange fpMem lo len k) fun k hs_lt => by
      obtain ⟨_, hfo_st, hfo_res, hfo_vp⟩ := pdOuterLoop_spec (cfg := (((crt, hrt), k), lo))
        (key := fun t => fpMem k (lo + t)) (csrFpAtProg_spec henv hseed hlen_le) len le_rfl
      set prev := findSaltInRange fpMem lo len k with hprev
      unfold findSaltBodyProg
      simp only [pure_bind]
      refine ⟨⟨⟨c, U, V, w, n_max, θ, henv, rfl, rfl, hseed⟩, hlen_le, hs_lt⟩,
        validProg_bind (validProg_read hbase_lt) ?_, ?_, ?_⟩
      · change ValidProg _ _ s (if prev = 0 then _ else _)
        split_ifs
        · refine validProg_bind hfo_vp ?_; rw [hfo_st]
          split_ifs <;> exact validProg_pure _
        · exact validProg_pure _
      · rw [clientState_bind]
        change (Memory.spec 0).clientState s (if prev = 0 then _ else _) = s
        split_ifs
        · rw [clientState_bind, hfo_st]; split_ifs <;> rfl
        · rfl
      · rw [clientResult_bind]
        change (Memory.spec 0).clientResult s (if prev = 0 then _ else _) = _
        dsimp only [findSaltInRange]
        rw [← hprev]
        by_cases hp0 : prev = 0
        · simp only [hp0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rw [clientResult_bind, hfo_res]
          by_cases hc : checkPairwiseDistinctOn (fun t => fpMem k (lo + t)) len = true
          · simp [hc]
          · simp [Bool.eq_false_iff.mpr hc]
        · have hp_bne : (prev != 0) = true := bne_iff_ne.mpr hp0
          simp [hp0, hp_bne]
  exact ⟨hsafe, hst, hres, hvp⟩

/-- Compact 8-word helper writing `s1 - 1` into `offBktMeta[16 * b + 1]` and updating `allOk`
(`d = ((((base, offBm), (gBits, w)), (sMax, b)), (allOk, s1))`). Separating this leaf from
51-word `(ChkRt × HashRt) × (ℕ × ℕ)` keeps `realize` width encoding small and fast. -/
@[irreducible] private def writeSaltResultProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog ℕ
  | ((((base_in, offBm_in), (gBits_in, w_in)), (sMax_in, b_in)), (ok_in, s1_in)) => do
    let base ← pure base_in
    let offBm ← pure offBm_in
    let gBits ← pure gBits_in
    let w ← pure w_in
    let sMax ← pure sMax_in
    let b ← pure b_in
    let allOk ← pure ok_in
    let s1 ← pure s1_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let idxBm ← pure (16 * b + one_v)
    if s1 ≤ sMax then
      if one_v ≤ s1 then
        let sVal ← pure (s1 - one_v)
        writePackedGenProg ((((base, offBm), (gBits, w)), idxBm), sVal)
        if allOk = one_v then pure one_v else pure zero_v
      else
        writePackedGenProg ((((base, offBm), (gBits, w)), idxBm), zero_v)
        pure zero_v
    else
      writePackedGenProg ((((base, offBm), (gBits, w)), idxBm), zero_v)
      pure zero_v

private def WriteSaltResultPre (w : ℕ) :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop
  | ((((base, offBm), (gBits, w_in)), (sMax, b)), _), _ =>
    ∃ c U V w₀ n_max,
      WhpLargeEnv c U V w₀ n_max w base ∧
      offBm = offBktMeta c U V w₀ n_max ∧
      gBits = globalPtrBits n_max ∧
      w_in = w₀ ∧
      sMax = sMaxWhp c n_max ∧
      b < numBucketsWhp n_max

private theorem realizes_writeSaltResult :
    Realizes .exact writeSaltResultProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      WriteSaltResultPre
      (fun _ _ => 0) := by
  unfold writeSaltResultProg
  realize [realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨⟨⟨base, offBm⟩, gBits, w_in⟩, sMax, b⟩, allOk, s1⟩
    dsimp only [WriteSaltResultPre] at h
    obtain ⟨c, U, V, w₀, n_max, henv, rfl, rfl, rfl, rfl, hb_lt⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    have hth := henv.2.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max hth
    have hsMax_lt := (large_bounds_lt_n_max hth).2.2.2.2.1
    dsimp only at *
    first
    | exact henv.fits_const (by decide)
    | omega
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.bktMeta_safe (idx := 16 * b + 1) (by omega)
  )

private theorem writeSaltResultProg_spec {c U V w n_max base b allOk s1 : ℕ}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hs1 : s1 ≤ sMaxWhp c n_max) :
    let prog := writeSaltResultProg
      ((((base, offBktMeta c U V w n_max), (globalPtrBits n_max, w)), (sMaxWhp c n_max, b)),
       (allOk, s1))
    let m' := writePacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem
      (16 * b + 1) (s1 - 1)
    (Memory.spec 0).clientState s prog = { mem := m', frontier := s.frontier } ∧
    (Memory.spec 0).clientResult s prog = (if allOk = 1 ∧ s1 ≠ 0 then 1 else 0) ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hw := henv.2.1
  have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  have hbm_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.1
  have hidx : 16 * b + 1 < 16 * numBucketsWhp n_max := by omega
  dsimp only
  unfold writeSaltResultProg; dsimp only
  simp only [pure_bind, hs1, ↓reduceIte]
  by_cases h1 : 1 ≤ s1
  · have hne0 : s1 ≠ 0 := by omega
    simp only [h1, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [clientState_bind, clientState_writePackedGen]
      split_ifs <;> rfl
    · rw [clientResult_bind, clientState_writePackedGen]
      by_cases hok : allOk = 1 <;> simp [hok, hne0]
    · refine validProg_bind (validProg_writePacked hw hgk hidx hbm_b) ?_
      split_ifs <;> exact validProg_pure _
  · have hs0 : s1 = 0 := by omega
    subst hs0
    simp only [h1, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [clientState_bind, clientState_writePackedGen]; rfl
    · rw [clientResult_bind, clientState_writePackedGen]; rfl
    · exact validProg_bind (validProg_writePacked hw hgk hidx hbm_b)
        (validProg_pure _)

/-- Step finding `salt1Of b` for bucket `b` and writing `salt1Of b - 1` into `offBktMeta[16*b + 1]`
(`d = (((crt, hrt), b), allOk)`). -/
@[irreducible] private def findSaltsBktBodyProg :
    ((ChkRt × HashRt) × ℕ) × ℕ → Memory.Prog ℕ
  | (((crt, hrt), b_in), ok_in) => do
    let b ← pure b_in
    let allOk ← pure ok_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let b1 ← pure (b + one_v)
    let lo ← readPackedGenProg (((ckBase crt, ckOffFb crt), (ckGBits crt, ckW crt)), b)
    let hi ← readPackedGenProg (((ckBase crt, ckOffFb crt), (ckGBits crt, ckW crt)), b1)
    if lo ≤ hi then
      if hi ≤ ckNMax crt then
        let len ← pure (hi - lo)
        let fsRes ← forRangeFoldProg findSaltBodyProg ((crt, hrt), (lo, len)) (ckSMax crt) zero_v
        writeSaltResultProg
          ((((ckBase crt, ckOffBm crt), (ckGBits crt, ckW crt)), (ckSMax crt, b)),
           (allOk, fsRes))
      else pure zero_v
    else pure zero_v

private theorem memoryCost_findSaltsBktBody_pos
    (d : ((ChkRt × HashRt) × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (findSaltsBktBodyProg d) s := by
  rcases d with ⟨⟨⟨crt, hrt⟩, b⟩, allOk⟩
  unfold findSaltsBktBodyProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 1 ≤ 2 + _
  omega

private def FindSaltsBktBodyPre (w : ℕ)
    (d : ((ChkRt × HashRt) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  ChkHashEnv w d.1.1.1 d.1.1.2 s ∧ d.1.2 < ckM d.1.1.1

private theorem findSaltInRange_le {fpAt : ℕ → ℕ → ℕ} {lo len k : ℕ} :
    findSaltInRange fpAt lo len k ≤ k := by
  induction k with
  | zero => simp [findSaltInRange]
  | succ k ih =>
    dsimp only [findSaltInRange]
    split_ifs <;> omega

private theorem checkNoEqBefore_congr {f g : ℕ → ℕ} {target r : ℕ} (h : ∀ t < r, f t = g t) :
    checkNoEqBefore f target r = checkNoEqBefore g target r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [checkNoEqBefore]
    rw [ih fun t ht => h t (Nat.lt_succ_of_lt ht), h r (Nat.lt_succ_self r)]

private theorem checkPairwiseDistinctOn_congr {f g : ℕ → ℕ} {m : ℕ} (h : ∀ t < m, f t = g t) :
    checkPairwiseDistinctOn f m = checkPairwiseDistinctOn g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [checkPairwiseDistinctOn]
    rw [ih fun t ht => h t (Nat.lt_succ_of_lt ht), h m (Nat.lt_succ_self m),
      checkNoEqBefore_congr fun t ht => h t (Nat.lt_succ_of_lt ht)]

/-- `findSaltInRange` only reads `fpAt salt idx` for `salt < k` and `lo ≤ idx < lo + len`. -/
private theorem findSaltInRange_congr {f g : ℕ → ℕ → ℕ} {lo len k : ℕ}
    (h : ∀ salt < k, ∀ idx, lo ≤ idx → idx < lo + len → f salt idx = g salt idx) :
    findSaltInRange f lo len k = findSaltInRange g lo len k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [findSaltInRange]
    rw [ih fun salt hs => h salt (Nat.lt_succ_of_lt hs), checkPairwiseDistinctOn_congr
      fun t ht => h k (Nat.lt_succ_self k) (lo + t) (Nat.le_add_right lo t) (by omega)]

private theorem realizes_findSaltsBktBody :
    Realizes .exact findSaltsBktBodyProg
      (WordEncoding.encode (α := ((ChkRt × HashRt) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      FindSaltsBktBodyPre
      (fun _ _ => 0) := by
  have hFindSalt := realizes_forRangeFoldProg realizes_findSaltBody memoryCost_findSaltBody_pos
  unfold findSaltsBktBodyProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen, hFindSalt, realizes_writeSaltResult]
  all_goals (
    rcases d with ⟨⟨⟨crt, hrt⟩, b⟩, allOk⟩
    dsimp only [FindSaltsBktBodyPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, θ, henv, heq_crt, heq_hrt, hseed⟩, hb_lt⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    generalize ckBase crt = base at henv heq_crt heq_hrt hseed
    subst heq_crt
    have hth := henv.2.2.2.1
    have hM_le := henv.numBuckets_le_n_max
    have hsMax_lt := (large_bounds_lt_n_max hth).2.2.2.2.1
    dsimp only [mkChkRt, ckBase, ckW, ckNMax, ckM, ckSMax, ckGBits, ckOffFb, ckOffBm] at *
    simp only [hcs, clientResult_readPackedGen] at *
    first
    | exact henv.fits_const (by decide)
    | omega
    | exact henv.fits_of_le_n_max (by omega)
    | exact chk_fb_safe henv (by omega)
    | exact ⟨c, U, V, w, n_max, henv, rfl, rfl, rfl, rfl, hb_lt⟩
    | (subst heq_hrt
       set lo := readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem b
       set hi := readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem (b + 1)
       obtain ⟨hfsl_sf, _, _, _⟩ :=
         findSaltLoop_spec (lo := lo) (len := hi - lo) henv hseed (by omega) (s := s)
       have hrt_eta :
           (((mkHashRt c U w n_max base).1.1, (mkHashRt c U w n_max base).1.2),
            ((mkHashRt c U w n_max base).2.1.1, (mkHashRt c U w n_max base).2.1.2),
            ((mkHashRt c U w n_max base).2.2.1.1, (mkHashRt c U w n_max base).2.2.1.2),
            (mkHashRt c U w n_max base).2.2.2.1, (mkHashRt c U w n_max base).2.2.2.2) =
           mkHashRt c U w n_max base := rfl
       dsimp only [mkChkRt] at hfsl_sf
       simp only [hrt_eta] at *
       exact hfsl_sf)
  )

private def allSaltsFoundRec (salt1Of : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => allSaltsFoundRec salt1Of b && (salt1Of b != 0)

private theorem findSaltsBktLoop_spec {c U V w n_max base : ℕ} {θ : SeedWhp c U n_max}
    {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed₀ : SeedWhpMemRep base c U w n_max θ s₀.mem)
    (hfb_adj : ∀ b < numBucketsWhp n_max,
      let fbMem := fun k => readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w
        s₀.mem k
      fbMem b ≤ fbMem (b + 1) ∧ fbMem (b + 1) ≤ n_max) :
    let crt := mkChkRt c U V w n_max base
    let hrt := mkHashRt c U w n_max base
    let M := numBucketsWhp n_max
    let fbMem := fun k => readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w
      s₀.mem k
    let qMem := fun k => readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s₀.mem k
    let fpMem : ℕ → ℕ → ℕ := fun salt idx =>
      let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt)
        (csrBucketOfIdx fbMem idx M) (qMem idx)
      if hs : salt < sMaxWhp c n_max then
        if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
      else 0
    let salt1Of : ℕ → ℕ := fun b =>
      findSaltInRange fpMem (fbMem b) (fbMem (b + 1) - fbMem b) (sMaxWhp c n_max)
    let prog := forRangeFoldProg findSaltsBktBodyProg (crt, hrt) M 1
    let s' := (Memory.spec 0).clientState s₀ prog
    forRangeFoldSafe findSaltsBktBodyProg FindSaltsBktBodyPre w (crt, hrt) M 1 s₀ ∧
    s'.frontier = s₀.frontier ∧
    (Memory.spec 0).clientResult s₀ prog = (if allSaltsFoundRec salt1Of M then 1 else 0) ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s₀ prog ∧
    (∀ b < M,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem (16 * b + 1) =
        salt1Of b - 1) ∧
    (∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
      s'.mem a = s₀.mem a) := by
  intro crt hrt M fbMem qMem fpMem salt1Of
  have hw := henv.2.1
  have hth := henv.2.2.2.1
  have hsMax_lt := (large_bounds_lt_n_max hth).2.2.2.2.1
  have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  have hbm_b := seg_add_le (base := base) hseg.2.2.2.2.1
  have hfb_b := seg_add_le (base := base) hseg.2.2.2.2.2.1
  have hbm_end : offBktMeta c U V w n_max +
      packedWords (16 * M) (globalPtrBits n_max) w = offFbStart c U V w n_max := rfl
  have hq_le_bm := offQuot_le_offBktMeta c U V w n_max
  have h32_q : 32 ≤ offQuotWhp c w n_max := by wram_omega
  have hql_end := hseg.1
  have hl_v : offValWhp c U w n_max =
      offQuotWhp c w n_max + packedWords n_max (quotBitsWhp U n_max) w := rfl
  have hl_pa : offPermAct c U V w n_max =
      offValWhp c U w n_max + packedWords n_max (valBits V) w := rfl
  have hpa_le_bm : offPermAct c U V w n_max ≤ offBktMeta c U V w n_max := by wram_omega
  obtain ⟨hsafe, hvp, hres, hf, hsalts, hout⟩ := validProg_forRangeFold_of_inv (n := M)
    (body := findSaltsBktBodyProg) (safe := FindSaltsBktBodyPre) (env := (crt, hrt)) (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (init := 1) (s := s₀)
    (fun k a t => a = (if allSaltsFoundRec salt1Of k then 1 else 0) ∧
      t.frontier = s₀.frontier ∧
      (∀ b < k, readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w t.mem
        (16 * b + 1) = salt1Of b - 1) ∧
      ∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
        t.mem a = s₀.mem a)
    ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    fun b₀ hb_lt a s ⟨ha, hf, hsalts, hout⟩ => by
      subst ha
      generalize hok : (if allSaltsFoundRec salt1Of b₀ then 1 else 0) = ok₀
      have hseed_s : SeedWhpMemRep base c U w n_max θ s.mem :=
        SeedWhpMemRep.congr_hash hw (fun a _ ha2 => (hout a (Or.inl (by omega))).symm) hseed₀
      have hpre : FindSaltsBktBodyPre w (((crt, hrt), b₀), ok₀) s :=
        ⟨⟨c, U, V, w, n_max, θ, henv, rfl, rfl, hseed_s⟩, hb_lt⟩
      have hfb_eq : ∀ k ≤ M,
          readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem k = fbMem k :=
        fun k hk =>
          readPacked_congr hw (fun a ⟨ha1, _⟩ => hout a (Or.inr ha1)) (Nat.lt_succ_of_le hk)
      have hq_eq : ∀ idx < n_max,
          readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem idx = qMem idx :=
        fun idx hidx => readPacked_congr hw (fun a ⟨_, ha2⟩ => hout a (Or.inl (by omega))) hidx
      obtain ⟨hlo_le_hi, hhi_le_n⟩ := hfb_adj b₀ hb_lt
      set lo := fbMem b₀
      set hi := fbMem (b₀ + 1)
      set len := hi - lo
      have hlo_len : lo + len ≤ n_max := by dsimp only [fbMem] at hlo_le_hi hhi_le_n; wram_omega
      obtain ⟨_, hfsl_st, hfsl_res, hfsl_vp⟩ := findSaltLoop_spec (lo := lo) (len := len)
        henv hseed_s hlo_len (s := s)
      -- Identify `findSaltLoop_spec`'s `fpMem` on `s` with `fpMem` on `s₀`
      have hfp_congr : ∀ salt idx, idx < n_max →
          (let fb_s := fun b => readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w
             s.mem b
           let q_s := fun k => readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w
             s.mem k
           let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt)
             (csrBucketOfIdx fb_s idx M) (q_s idx)
           if hs : salt < sMaxWhp c n_max then
             if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
           else 0) = fpMem salt idx := by
        intro salt idx hidx
        dsimp only [fpMem]
        simp only [csrBucketOfIdx_congr hfb_eq, hq_eq idx hidx]
      rw [findSaltInRange_congr (lo := lo) (len := len) (k := sMaxWhp c n_max)
        fun salt _ idx _ hidx => hfp_congr salt idx (by omega)] at hfsl_res
      set s1_val := salt1Of b₀
      have hs1_le : s1_val ≤ sMaxWhp c n_max := findSaltInRange_le
      have hsVal_pow : s1_val - 1 < 2 ^ globalPtrBits n_max :=
        lt_two_pow_globalPtrBits_of_le_n_max (by omega)
      have hidx_bm : 16 * b₀ + 1 < 16 * M := by omega
      set p1 := findSaltsBktBodyProg (((crt, hrt), b₀), ok₀)
      set m1 := writePacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem
        (16 * b₀ + 1) (s1_val - 1)
      have hfsl_res' : (Memory.spec 0).clientResult s
          (forRangeFoldProg findSaltBodyProg
            ((mkChkRt c U V w n_max base, mkHashRt c U w n_max base), (lo, len))
            (sMaxWhp c n_max) 0) = s1_val := hfsl_res
      obtain ⟨hws_st, hws_res, hws_vp⟩ := writeSaltResultProg_spec (b := b₀) (allOk := ok₀)
        (s1 := s1_val) henv hb_lt hs1_le (s := s)
      have hlo_hi' : fbMem b₀ ≤ fbMem (b₀ + 1) := hlo_le_hi
      have hhi_n' : fbMem (b₀ + 1) ≤ n_max := hhi_le_n
      set ok1 := if allSaltsFoundRec salt1Of (b₀ + 1) then 1 else 0
      -- The step reads `lo, hi`, finds the salt, and writes it with the updated flag.
      obtain ⟨r, C, ⟨hs_step, hr_step, -, hvp_step⟩, hr⟩ : ∃ r C, CostBoundedStep w
          (base + largeSpaceWhp c U V w n_max) s p1 { mem := m1, frontier := s.frontier } r C ∧
          r = ok1 := by
        unfold p1 findSaltsBktBodyProg
        simp only [pure_bind]
        refine ⟨_, _,
          (CostBoundedStep.readPackedGen hw (by omega) hfb_b (hfb_eq b₀ hb_lt.le)).bind <|
          (CostBoundedStep.readPackedGen hw (by omega) hfb_b (hfb_eq (b₀ + 1) hb_lt)).bind <|
          .if_pos hlo_hi' <| .if_pos hhi_n' <|
          (CostBoundedStep.mk hfsl_st hfsl_res' le_rfl hfsl_vp).bind <|
          CostBoundedStep.mk hws_st hws_res le_rfl hws_vp, ?_⟩
        dsimp only [ok1, allSaltsFoundRec, s1_val]
        rw [← hok]
        by_cases ha0 : allSaltsFoundRec salt1Of b₀ = true
        · by_cases hsz : salt1Of b₀ = 0 <;> simp [ha0, hsz]
        · simp [Bool.eq_false_iff.mpr ha0]
      subst hr
      set s1 : Memory.State := { mem := m1, frontier := s.frontier }
      have hout1 : ∀ a,
          (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
            s1.mem a = s₀.mem a := by
        intro a ha
        dsimp only [s1, m1]
        rw [writePacked_outside hw _ hidx_bm _ (by omega)]
        exact hout a ha
      have hsalts1 : ∀ b < b₀ + 1,
          readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s1.mem (16 * b + 1) =
            salt1Of b - 1 := by
        intro b hb
        dsimp only [s1, m1]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
        · rw [readPacked_writePacked_of_ne hw _ (by omega)]; exact hsalts b hlt
        · exact readPacked_writePacked_self _ _ _ _ _ hsVal_pow
      rw [hs_step, hr_step]
      exact ⟨hpre, hvp_step, rfl, hf, hsalts1, hout1⟩
  exact ⟨hsafe, hf, hres, hvp, hsalts, hout⟩

/-! ### Part 3e: Top-level `checkGoodSeedOnStateGenProg` -/

@[irreducible] private def checkGoodSeedBodyProg : ChkRt × HashRt → Memory.Prog ℕ
  | (crt, hrt) => do
    let zero_v ← pure 0
    let one_v ← pure 1
    let N ← readPackedGenProg (((ckBase crt, ckOffFb crt), (ckGBits crt, ckW crt)), ckM crt)
    if N ≤ ckNMax crt then
      let bal ← forRangeFoldProg chkBalBodyProg (crt, N) (ckM crt) one_v
      let inj ← forRangeFoldProg (pdOuterBodyProg csrRKeyAtProg) (crt, hrt) N one_v
      let slts ← forRangeFoldProg findSaltsBktBodyProg (crt, hrt) (ckM crt) one_v
      if bal = one_v then
        if inj = one_v then pure slts else pure zero_v
      else
        pure zero_v
    else pure zero_v

private theorem findSaltsBktLoop_safe {c U V w n_max base : ℕ} {θ : SeedWhp c U n_max}
    (henv : WhpLargeEnv c U V w n_max w base) (s₁ : Memory.State)
    (hseed₁ : SeedWhpMemRep base c U w n_max θ s₁.mem) :
    forRangeFoldSafe findSaltsBktBodyProg FindSaltsBktBodyPre w
      (mkChkRt c U V w n_max base, mkHashRt c U w n_max base) (numBucketsWhp n_max) 1 s₁ := by
  set crt := mkChkRt c U V w n_max base
  set hrt := mkHashRt c U w n_max base
  have hw := henv.2.1
  have hq_le_bm := offQuot_le_offBktMeta c U V w n_max
  refine forRangeFoldSafe_of_inv (fun _ _ t => SeedWhpMemRep base c U w n_max θ t.mem) hseed₁
    fun b₀ hb_lt ok₀ s hseed => ?_
  have hpre : FindSaltsBktBodyPre w (((crt, hrt), b₀), ok₀) s :=
    ⟨⟨c, U, V, w, n_max, θ, henv, rfl, rfl, hseed⟩, hb_lt⟩
  have hws_mem : ∀ okv sv s',
      ∃ vVal,
        ((Memory.spec 0).clientState s'
          (writeSaltResultProg
            ((((base, offBktMeta c U V w n_max), (globalPtrBits n_max, w)),
              (sMaxWhp c n_max, b₀)), (okv, sv)))).mem =
          writePacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem
            (16 * b₀ + 1) vVal := by
    intro okv sv s'
    unfold writeSaltResultProg; dsimp only; simp only [pure_bind]
    by_cases hsm : sv ≤ sMaxWhp c n_max
    · simp only [hsm, ↓reduceIte]
      by_cases h1s : 1 ≤ sv
      · simp only [h1s, ↓reduceIte]
        rw [clientState_bind, clientState_writePackedGen]
        exact ⟨sv - 1, by split_ifs <;> rfl⟩
      · simp only [h1s, ↓reduceIte]
        rw [clientState_bind, clientState_writePackedGen]; exact ⟨0, rfl⟩
    · simp only [hsm, ↓reduceIte]
      rw [clientState_bind, clientState_writePackedGen]; exact ⟨0, rfl⟩
  refine ⟨hpre, ?_⟩
  unfold findSaltsBktBodyProg; dsimp only
  simp only [pure_bind]
  rw [clientState_bind, clientState_readPackedGen, clientResult_readPackedGen,
    clientState_bind, clientState_readPackedGen, clientResult_readPackedGen]
  split_ifs with h1 h2
  · rw [clientState_bind]
    set lo := readPacked (ckBase crt + ckOffFb crt) (ckGBits crt) (ckW crt) s.mem b₀
    set hi := readPacked (ckBase crt + ckOffFb crt) (ckGBits crt) (ckW crt) s.mem (b₀ + 1)
    dsimp only [crt, mkChkRt, ckBase, ckW, ckNMax, ckGBits, ckOffFb] at h1 h2 lo hi ⊢
    obtain ⟨_, hfsl_st, _, _⟩ := findSaltLoop_spec (lo := lo) (len := hi - lo)
      henv hseed (by omega) (s := s)
    dsimp only [crt, hrt, mkChkRt, ckSMax, ckOffBm] at hfsl_st ⊢
    rw [hfsl_st]
    obtain ⟨vVal, hm_eq⟩ := hws_mem ok₀
      ((Memory.spec 0).clientResult s
        (forRangeFoldProg findSaltBodyProg
          ((crt, mkHashRt c U w n_max base), (lo, hi - lo)) (sMaxWhp c n_max) 0)) s
    dsimp only [crt, mkChkRt] at hm_eq
    rw [hm_eq]
    exact SeedWhpMemRep.congr_hash hw (fun a _ ha2 =>
      (writePacked_outside hw _ (by omega : 16 * b₀ + 1 < 16 * numBucketsWhp n_max) _ (by
        omega)).symm) hseed
  · exact hseed
  · exact hseed

private theorem realizes_checkGoodSeedBody :
    Realizes .exact checkGoodSeedBodyProg
      (WordEncoding.encode (α := ChkRt × HashRt))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => ChkHashEnv w d.1 d.2 s)
      (fun _ _ => 0) := by
  have hBal := realizes_forRangeFoldProg realizes_chkBalBody memoryCost_chkBalBody_pos
  have hRKey := realizes_forRangeFoldProg realizes_rKeyOuterBody
    (memoryCost_pdOuterBody_pos memoryCost_csrRKeyAt_pos)
  have hSalts := realizes_forRangeFoldProg realizes_findSaltsBktBody memoryCost_findSaltsBktBody_pos
  unfold checkGoodSeedBodyProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen, hBal, hRKey, hSalts]
  all_goals (
    rcases d with ⟨crt, hrt⟩
    obtain ⟨c, U, V, w₀, n_max, θ, henv, heq_crt, heq_hrt, hseed⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    generalize ckBase crt = base at henv heq_crt heq_hrt hseed
    subst heq_crt
    dsimp only [mkChkRt, ckBase, ckW, ckNMax, ckM, ckGBits, ckOffFb] at *
    simp only [hcs, clientResult_readPackedGen] at *
    first
    | exact henv.fits_const (by decide)
    | exact chk_fb_safe henv (Nat.lt_succ_self _)
    | (subst heq_hrt
       set N := readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem
         (numBucketsWhp n_max)
       obtain ⟨hbl_sf, hbl_st, _, _⟩ := chkBalLoop_spec (N := N) henv (by omega) s
       obtain ⟨hrl_sf, hrl_st, _, _⟩ :=
         pdOuterLoop_spec (csrRKeyAtProg_spec henv hseed) N (by omega)
       have hsl_sf := findSaltsBktLoop_safe (V := V) henv s hseed
       dsimp only [mkChkRt] at hbl_sf hbl_st hrl_sf hrl_st hsl_sf
       simp only [hbl_st, hrl_st] at *
       first
       | exact hbl_sf
       | exact hrl_sf
       | exact hsl_sf)
  )

/-- Evaluate `checkGoodSeedOnState c U n_max θ csr` in place on `CsrMemRep` (`d = (wp, base)`),
returning `1` iff `ok = true` and storing `(checkGoodSeedOnState c U n_max θ csr).2 b` at
`offBktMeta[16 * b + 1]` for every `b < numBucketsWhp n_max`. -/
@[irreducible] def checkGoodSeedOnStateGenProg (d : WhpParams × ℕ) : Memory.Prog ℕ := do
  let (wp, base) := d
  let crt ← mkChkRtGenProg (wp.1, base)
  let hrt ← mkHashRtGenProg (wp, base)
  checkGoodSeedBodyProg (crt, hrt)

theorem realizes_checkGoodSeedOnStateGen :
    Realizes .exact checkGoodSeedOnStateGenProg
      (WordEncoding.encode (α := WhpParams × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (wp, base) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem)
      (fun _ _ => 0) := by
  unfold checkGoodSeedOnStateGenProg
  realize [realizes_mkChkRtGen, realizes_mkHashRtGen, realizes_checkGoodSeedBody]
  all_goals (
    rcases d with ⟨wp, base⟩
    obtain ⟨c, U, V, w₀, n_max, θ, henv, rfl, hseed⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    have hth := henv.2.2.2.1
    have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
      unfold mkWhpParams; rw [ite_eq_right (Nat.not_lt.mpr hth)]
    obtain ⟨hmc_st, hmc_res, _, _⟩ := mkChkRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s
    obtain ⟨hmh_st, hmh_res, _, _⟩ := mkHashRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s
    simp only [hwp1, hmc_st, hmc_res, hmh_st, hmh_res] at *
    first
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact ⟨c, U, V, w, n_max, θ, henv, rfl, rfl, hseed⟩
  )

/-- Exact specification of `checkGoodSeedOnStateGenProg`: evaluates
`checkGoodSeedOnState c U n_max θ csr` on any valid `CsrMemRep`, writes `(checkGoodSeedOnState
c U n_max θ csr).2 b` into `offBktMeta[16 * b + 1]` for all `b < numBucketsWhp n_max`, and preserves
both `SeedWhpMemRep` and `CsrMemRep`. -/
theorem checkGoodSeedOnStateGenProg_spec {c U V w n_max base : ℕ} {θ : SeedWhp c U n_max}
    {csr : CsrState} {dict : Dictionary.State U} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : CsrMemRep base c U V w n_max csr s.mem)
    (hv : ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict) :
    let prog := checkGoodSeedOnStateGenProg (mkWhpParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    let res := checkGoodSeedOnState c U n_max θ csr
    (Memory.spec 0).clientResult s prog = (if res.1 then 1 else 0) ∧
    SeedWhpMemRep base c U w n_max θ s'.mem ∧
    CsrMemRep base c U V w n_max csr s'.mem ∧
    (∀ b < numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem (16 * b + 1) =
        res.2 b) ∧
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  have hw := henv.2.1
  have hth := henv.2.2.2.1
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  have hq_le_bm := offQuot_le_offBktMeta c U V w n_max
  have h32_q : 32 ≤ offQuotWhp c w n_max := by wram_omega
  have hql_end := hseg.1
  have hvl_end := hseg.2.1
  have hl_v : offValWhp c U w n_max =
      offQuotWhp c w n_max + packedWords n_max (quotBitsWhp U n_max) w := rfl
  have hl_pa : offPermAct c U V w n_max =
      offValWhp c U w n_max + packedWords n_max (valBits V) w := rfl
  have hpa_le_bm : offPermAct c U V w n_max ≤ offBktMeta c U V w n_max := by wram_omega
  set M := numBucketsWhp n_max
  set N := csr.fbStart M
  have hN_le : N ≤ n_max := hv.2.2.1
  have hmono := fbStart_mono_of_adj hv.2.1
  have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    unfold mkWhpParams; rw [ite_eq_right (Nat.not_lt.mpr hth)]
  have hmc := mkChkRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) hth s
  have hmh := mkHashRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) hth s
  set crt := mkChkRt c U V w n_max base
  set hrt := mkHashRt c U w n_max base
  have hfb_b := seg_add_le (base := base) hseg.2.2.2.2.2.1
  -- Identify `fbMem` and `qMem` on `s` with `csr.fbStart` and `csr.qArr`
  set fbMem := fun b => readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem b
  set qMem := fun k => readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem k
  have hfb_eq : ∀ b ≤ M, fbMem b = csr.fbStart b := hrep.2.1
  have hq_eq : ∀ i < n_max, qMem i = csr.qArr i := fun i hi => (hrep.2.2 i hi).1
  -- Loop 1: balance fold
  obtain ⟨_, hbl_st, hbl_res, hbl_vp⟩ := chkBalLoop_spec henv hN_le s
  have hbal_congr : ∀ k ≤ M,
      checkAllBalancedCsr M (deltaWhp n_max) N fbMem k =
        checkAllBalancedCsr M (deltaWhp n_max) N csr.fbStart k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ihk =>
      dsimp only [checkAllBalancedCsr]
      rw [ihk (Nat.le_of_succ_le hk), hfb_eq k (Nat.le_of_succ_le hk), hfb_eq (k + 1) hk]
  rw [hbal_congr M le_rfl] at hbl_res
  -- Loop 2: `rKeyAt` injectivity fold
  let keyValAt : ℕ → ℕ := fun i =>
    feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) (csrBucketOfIdx csr.fbStart i M)
      (csr.qArr i)
  let rKeyAt : ℕ → ℕ := fun i =>
    if h : keyValAt i < U then fpReducedKey c U n_max θ.fp ⟨keyValAt i, h⟩ else 0
  have hrk : ∀ i < N, CsrRKeyAtPre w ((crt, hrt), i) s ∧
      (Memory.spec 0).clientState s (csrRKeyAtProg ((crt, hrt), i)) = s ∧
      (Memory.spec 0).clientResult s (csrRKeyAtProg ((crt, hrt), i)) = rKeyAt i ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s (csrRKeyAtProg ((crt, hrt), i)) := by
    intro i hi
    obtain ⟨hpre, hst, hres, hvp⟩ := csrRKeyAtProg_spec henv hseed i (hi.trans_le hN_le)
    have hqi : readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem i =
        csr.qArr i := hq_eq i (hi.trans_le hN_le)
    refine ⟨hpre, hst, hres.trans ?_, hvp⟩
    dsimp only [rKeyAt, keyValAt]
    rw [csrBucketOfIdx_congr hfb_eq]
    simp only [hqi]
  obtain ⟨_, hrl_st, hrl_res, hrl_vp⟩ := pdOuterLoop_spec hrk N le_rfl
  -- Loop 3: per-bucket salt fold
  have hfb_adj : ∀ b < M, fbMem b ≤ fbMem (b + 1) ∧ fbMem (b + 1) ≤ n_max := fun b hb => by
    rw [hfb_eq b hb.le, hfb_eq (b + 1) hb]
    exact ⟨hv.2.1 b hb, (hmono (b + 1) M hb le_rfl).trans hN_le⟩
  obtain ⟨_, hsl_f, hsl_res, hsl_vp, hsl_salts, hsl_out⟩ :=
    findSaltsBktLoop_spec henv hseed hfb_adj
  set s_sl := (Memory.spec 0).clientState s
    (forRangeFoldProg findSaltsBktBodyProg (crt, hrt) M 1)
  -- Identify `salt1Of` on `fbMem, qMem` with `checkGoodSeedOnState`'s `salt1Of`
  let fpAt : ℕ → ℕ → ℕ := fun salt i =>
    if hs : salt < sMaxWhp c n_max then
      if hu : keyValAt i < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨keyValAt i, hu⟩ else 0
    else 0
  let salt1Pure : ℕ → ℕ := fun b =>
    findSaltInRange fpAt (csr.fbStart b) (csr.fbStart (b + 1) - csr.fbStart b) (sMaxWhp c n_max)
  have hfp_pt : ∀ salt idx, idx < n_max →
      (let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt)
         (csrBucketOfIdx fbMem idx M) (qMem idx)
       if hs : salt < sMaxWhp c n_max then
         if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
       else 0) = fpAt salt idx := by
    intro salt idx hidx
    dsimp only [fpAt, keyValAt]
    rw [csrBucketOfIdx_congr hfb_eq, hq_eq idx hidx]
  have hsalt1_eq : ∀ b < M,
      findSaltInRange (fun salt idx =>
        let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt)
          (csrBucketOfIdx fbMem idx M) (qMem idx)
        if hs : salt < sMaxWhp c n_max then
          if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
        else 0) (fbMem b) (fbMem (b + 1) - fbMem b) (sMaxWhp c n_max) = salt1Pure b := by
    intro b hb
    rw [hfb_eq b hb.le, hfb_eq (b + 1) hb]
    have hhi_le : csr.fbStart (b + 1) ≤ n_max := (hmono (b + 1) M hb le_rfl).trans hN_le
    have hle_b := hv.2.1 b hb
    dsimp only [salt1Pure]
    exact findSaltInRange_congr fun salt _ idx _ hidx => hfp_pt salt idx (by omega)
  have hall_congr : ∀ k ≤ M,
      allSaltsFoundRec (fun b =>
        findSaltInRange (fun salt idx =>
          let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt)
            (csrBucketOfIdx fbMem idx M) (qMem idx)
          if hs : salt < sMaxWhp c n_max then
            if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
          else 0) (fbMem b) (fbMem (b + 1) - fbMem b) (sMaxWhp c n_max)) k =
      (Nat.rec true (fun b prev => prev && (salt1Pure b != 0)) k) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ihk =>
      dsimp only [allSaltsFoundRec]
      rw [ihk (Nat.le_of_succ_le hk), hsalt1_eq k (Nat.lt_of_succ_le hk)]
  rw [hall_congr M le_rfl] at hsl_res
  have hfbM : readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem
      (numBucketsWhp n_max) = csr.fbStart (numBucketsWhp n_max) := hrep.2.1 M le_rfl
  -- The run: build both runtime bundles, read `N = fbStart M ≤ n_max`, run the three loops.
  obtain ⟨r, C, ⟨hst, hres, -, hvp⟩, hr⟩ : ∃ r C, CostBoundedStep w
      (base + largeSpaceWhp c U V w n_max) s
      (checkGoodSeedOnStateGenProg (mkWhpParams c U V w n_max, base)) s_sl r C ∧
      r = if (checkGoodSeedOnState c U n_max θ csr).1 then 1 else 0 := by
    unfold checkGoodSeedOnStateGenProg checkGoodSeedBodyProg
    simp only [hwp1, pure_bind]
    refine ⟨_, _, (CostBoundedStep.of hmc).bind <| (CostBoundedStep.of hmh).bind <|
      (CostBoundedStep.readPackedGen hw (Nat.lt_succ_self _) hfb_b hfbM).bind <| .if_pos hN_le <|
      (CostBoundedStep.mk hbl_st hbl_res le_rfl hbl_vp).bind <|
      (CostBoundedStep.mk hrl_st hrl_res le_rfl hrl_vp).bind <|
      (CostBoundedStep.mk rfl hsl_res le_rfl hsl_vp).bind <|
      .ite (.ite (.pure _ _) (.pure _ _)) (.pure _ _), ?_⟩
    -- The answer is `1` iff the balance, injectivity and salt checks all pass.
    exact (by decide : ∀ b₁ b₂ b₃ : Bool, (if (if b₁ then 1 else 0) = 1 then
      if (if b₂ then 1 else 0) = 1 then (if b₃ then 1 else 0) else 0 else 0 : ℕ) =
        if b₁ && b₂ && b₃ then 1 else 0) _ _ _
  subst hr
  dsimp only
  rw [hst]
  refine ⟨hres, ?_, ?_, ?_, hsl_f, hvp, fun a ha => ?_⟩
  · -- SeedWhpMemRep
    exact SeedWhpMemRep.congr_hash hw (fun a _ ha2 => (hsl_out a (Or.inl (by omega))).symm) hseed
  · -- CsrMemRep preserved!
    refine ⟨?_, fun b hb => ?_, fun i hi => ⟨?_, ?_⟩⟩
    · rw [hsl_out (base + hdrMode) (Or.inl (by wram_omega))]; exact hrep.1
    · rw [readPacked_congr hw (fun a ⟨ha1, _⟩ => hsl_out a (Or.inr ha1)) (Nat.lt_succ_of_le hb)]
      exact hrep.2.1 b hb
    · rw [readPacked_congr hw (fun a ⟨_, ha2⟩ => hsl_out a (Or.inl (by omega))) hi]
      exact (hrep.2.2 i hi).1
    · rw [readPacked_congr hw (fun a ⟨_, ha2⟩ => hsl_out a (Or.inl (by omega))) hi]
      exact (hrep.2.2 i hi).2
  · -- Salts stored at offBktMeta[16 * b + 1]
    intro b hb
    rw [hsl_salts b hb]
    dsimp only [fbMem, qMem, M] at hsalt1_eq ⊢
    rw [hsalt1_eq b hb]
    rfl
  · -- Footprint outside largeSpaceWhp
    rcases ha with ha_lo | ha_hi
    · exact hsl_out a (Or.inl (by omega))
    · have hfb_le : base + offFbStart c U V w n_max ≤ base + largeSpaceWhp c U V w n_max :=
        (Nat.le_add_right _ _).trans hfb_b
      exact hsl_out a (Or.inr (by omega))

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
