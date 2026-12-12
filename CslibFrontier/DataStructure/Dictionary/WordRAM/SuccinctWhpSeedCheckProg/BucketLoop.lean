/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.ScanBucket
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# Internal Bucket-Balance and Pairwise-Distinctness Loops for `checkGoodSeedOnStateGenProg`

This internal helper module provides the `ChkRt` runtime bundle, bucket load-balance loop
(`chkBalBodyProg`), generic pairwise-distinctness loops (`pdInnerBodyProg`, `pdOuterBodyProg`),
and CSR `r`-key reader (`csrRKeyAtProg`) used by `SuccinctWhpSeedCheckProg.SeedCheck`. It is
imported privately by `SuccinctWhpSeedCheckProg.SeedCheck` and is not re-exported publicly.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.ChkRt`, `mkChkRt`, `ChkHashEnv`,
  `mkChkRtGenProg`, `chkBalBodyProg`, `pdInnerBodyProg`, `pdOuterBodyProg`, `csrRKeyAtProg`.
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

attribute [local simp] clientResult_pure_whp clientState_pure_whp
attribute [local wram_arith] offBktMeta offLocState offPermAct offValWhp offQuotWhp offHashFp
  offHashBkt maxTrieNodesWhp hdrMode hdrPoolFreeTop hdrRebStage hdrBuf0NodeAlloc hdrBuf1NodeAlloc

/-! ## Section 3: Scratch-Free `checkGoodSeedOnStateGenProg` -/

/-- Compact 11-word runtime bundle for `checkGoodSeedOnStateGenProg`:
`((((base, w), (nMax, M)), ((delta, sMax), (gBits, qBits))), ((offFb, offQ), offBm))`. -/
abbrev ChkRt : Type :=
  (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × ℕ)

/-- Base word address extracted from `ChkRt`. -/
@[expose] def ckBase (crt : ChkRt) : ℕ := crt.1.1.1.1
/-- Machine word width `w` extracted from `ChkRt`. -/
@[expose] def ckW (crt : ChkRt) : ℕ := crt.1.1.1.2
/-- Capacity `n_max` extracted from `ChkRt`. -/
@[expose] def ckNMax (crt : ChkRt) : ℕ := crt.1.1.2.1
/-- Bucket count `numBucketsWhp n_max` extracted from `ChkRt`. -/
@[expose] def ckM (crt : ChkRt) : ℕ := crt.1.1.2.2
/-- Slack parameter `deltaWhp n_max` extracted from `ChkRt`. -/
private def ckDelta (crt : ChkRt) : ℕ := crt.1.2.1.1
/-- Maximum salt count `sMaxWhp c n_max` extracted from `ChkRt`. -/
@[expose] def ckSMax (crt : ChkRt) : ℕ := crt.1.2.1.2
/-- Global pointer bit-width `globalPtrBits n_max` extracted from `ChkRt`. -/
@[expose] def ckGBits (crt : ChkRt) : ℕ := crt.1.2.2.1
/-- Quotient bit-width `quotBitsWhp U n_max` extracted from `ChkRt`. -/
@[expose] def ckQBits (crt : ChkRt) : ℕ := crt.1.2.2.2
/-- Offset `offFbStart` extracted from `ChkRt`. -/
@[expose] def ckOffFb (crt : ChkRt) : ℕ := crt.2.1.1
/-- Offset `offQuotWhp` extracted from `ChkRt`. -/
@[expose] def ckOffQ (crt : ChkRt) : ℕ := crt.2.1.2
/-- Offset `offBktMeta` extracted from `ChkRt`. -/
@[expose] def ckOffBm (crt : ChkRt) : ℕ := crt.2.2

/-- Construct `ChkRt` for `(c, U, V, w, n_max, base)`. -/
@[expose] def mkChkRt (c U V w n_max base : ℕ) : ChkRt :=
  ((((base, w), (n_max, numBucketsWhp n_max)),
    ((deltaWhp n_max, sMaxWhp c n_max), (globalPtrBits n_max, quotBitsWhp U n_max))),
   ((offFbStart c U V w n_max, offQuotWhp c w n_max), offBktMeta c U V w n_max))

/-- Parameter-free `ChkRt` envelope (`crt` only, for subroutines not reading hash tables). -/
@[expose] def ChkRtEnvGen (w : ℕ) (crt : ChkRt) : Prop :=
  ∃ c U V w₀ n_max, WhpLargeEnv c U V w₀ n_max w (ckBase crt) ∧
    crt = mkChkRt c U V w₀ n_max (ckBase crt)

/-- Combined `(ChkRt, HashRt)` + `SeedWhpMemRep` envelope. -/
@[expose] def ChkHashEnv (w : ℕ) (crt : ChkRt) (hrt : HashRt) (s : Memory.State) : Prop :=
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max),
    WhpLargeEnv c U V w₀ n_max w (ckBase crt) ∧
    crt = mkChkRt c U V w₀ n_max (ckBase crt) ∧
    hrt = mkHashRt c U w₀ n_max (ckBase crt) ∧
    SeedWhpMemRep (ckBase crt) c U w₀ n_max θ s.mem

/-- Construct `ChkRt` from `(cp, base)` in 0 memory operations. -/
@[irreducible] def mkChkRtGenProg : WhpCoreParams × ℕ → Memory.Prog ChkRt
  | (cp, base_in) => do
    let base ← pure base_in
    let p1 ← pure ((base, wpW cp), (wpNMax cp, wpM cp))
    let p2 ← pure ((wpDelta cp, wpSMax cp), (wpGlobalPtrBits cp, wpQuotBits cp))
    let p3 ← pure ((wpOffFbStart cp, wpOffQuot cp), wpOffBktMeta cp)
    pure ((p1, p2), p3)

theorem realizes_mkChkRtGen :
    Realizes .exact mkChkRtGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := ChkRt))
      (fun w d _ => WhpLargeEnvGen w d.1 d.2)
      (fun _ _ => 0) := by
  unfold mkChkRtGenProg
  realize

theorem mkChkRtGenProg_spec {c U V w n_max base : ℕ}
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

theorem chk_fb_safe {c U V w n_max base idx : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hidx : idx < numBucketsWhp n_max + 1) :
    ∃ N, True ∧ 0 < w ∧ globalPtrBits n_max ≤ w ∧ idx < N ∧
      Fits w (base + offFbStart c U V w n_max + packedWords N (globalPtrBits n_max) w) := by
  obtain ⟨N, _, h1, h2, h3, h4⟩ :=
    henv.packed_safe_of_le (globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1) hidx
      (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
  exact ⟨N, trivial, h1, h2, h3, h4⟩

theorem chk_quot_safe {c U V w n_max base idx : ℕ}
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
@[irreducible] def chkBalBodyProg : ((ChkRt × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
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

theorem memoryCost_chkBalBody_pos (d : ((ChkRt × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (chkBalBodyProg d) s := by
  rcases d with ⟨⟨⟨crt, N⟩, b⟩, okAcc⟩
  unfold chkBalBodyProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 1 ≤ 2 + _
  omega

/-- Precondition for `chkBalBodyProg`. -/
@[expose] def ChkBalBodyPre (w : ℕ) : ((ChkRt × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((crt, N), b), _), _ => ChkRtEnvGen w crt ∧ N ≤ ckNMax crt ∧ b < ckM crt

theorem realizes_chkBalBody :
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

theorem chkBalLoop_spec {c U V w n_max base N : ℕ}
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
@[expose, irreducible] def pdInnerBodyProg {α : Type} (keyAt : α × ℕ → Memory.Prog ℕ) :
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

theorem memoryCost_pdInnerBody_pos {α : Type} {keyAt : α × ℕ → Memory.Prog ℕ}
    (hpos : ∀ x s, 0 < memoryCost (keyAt x) s) (d : ((α × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (pdInnerBodyProg keyAt d) s := by
  rcases d with ⟨⟨⟨cfg, target⟩, j⟩, ok⟩
  unfold pdInnerBodyProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  have := hpos (cfg, j) s
  omega

/-- Outer step of `checkPairwiseDistinctOn key`, reading `key i` with `keyAt (cfg, i)` and running
the inner fold over `j < i` (`d = ((cfg, i), ok)`). -/
@[expose, irreducible] def pdOuterBodyProg {α : Type} (keyAt : α × ℕ → Memory.Prog ℕ) :
    (α × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, i_in), ok_in) => do
    let i ← pure i_in
    let ok ← pure ok_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let ki ← keyAt (cfg, i)
    let inn ← forRangeFoldProg (pdInnerBodyProg keyAt) (cfg, ki) i one_v
    if ok = one_v then pure inn else pure zero_v

theorem memoryCost_pdOuterBody_pos {α : Type} {keyAt : α × ℕ → Memory.Prog ℕ}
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
    forRangeFoldSafe (pdInnerBodyProg keyAt) (fun w (((c, _), j), _) s => KeyPre w (c, j) s) w
      (cfg, target) rem 1 s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if checkNoEqBefore key target rem then 1 else 0) ∧
    ValidProg w F s prog := by
  obtain ⟨hsafe, hvp, hst, hres⟩ := validProg_forRangeFold_readOnly (n := rem)
    (body := pdInnerBodyProg keyAt) (safe := fun w (((c, _), j), _) s => KeyPre w (c, j) s)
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
theorem pdOuterStep_inner_safe {α : Type} {keyAt : α × ℕ → Memory.Prog ℕ}
    {KeyPre : ℕ → α × ℕ → Memory.State → Prop} {w F N : ℕ} {cfg : α} {key : ℕ → ℕ}
    {s : Memory.State}
    (hkey : ∀ j < N, KeyPre w (cfg, j) s ∧ (Memory.spec 0).clientState s (keyAt (cfg, j)) = s ∧
      (Memory.spec 0).clientResult s (keyAt (cfg, j)) = key j ∧ ValidProg w F s (keyAt (cfg, j)))
    {i : ℕ} (hi : i < N) :
    forRangeFoldSafe (pdInnerBodyProg keyAt) (fun w (((c, _), j), _) s => KeyPre w (c, j) s) w
      (cfg, (Memory.spec 0).clientResult s (keyAt (cfg, i))) i 1
      ((Memory.spec 0).clientState s (keyAt (cfg, i))) := by
  rw [(hkey i hi).2.1]
  exact (pdInnerLoop_spec hkey _ i hi.le).1

/-- Outer fold over `0 .. rem - 1` decides `checkPairwiseDistinctOn key rem`, provided
`keyAt (cfg, j)` computes `key j` read-only for `j < N`. -/
theorem pdOuterLoop_spec {α : Type} {keyAt : α × ℕ → Memory.Prog ℕ}
    {KeyPre : ℕ → α × ℕ → Memory.State → Prop} {w F N : ℕ} {cfg : α} {key : ℕ → ℕ}
    {s : Memory.State}
    (hkey : ∀ j < N, KeyPre w (cfg, j) s ∧ (Memory.spec 0).clientState s (keyAt (cfg, j)) = s ∧
      (Memory.spec 0).clientResult s (keyAt (cfg, j)) = key j ∧ ValidProg w F s (keyAt (cfg, j)))
    (rem : ℕ) (hle : rem ≤ N) :
    let prog := forRangeFoldProg (pdOuterBodyProg keyAt) cfg rem 1
    forRangeFoldSafe (pdOuterBodyProg keyAt) (fun w ((c, i), _) s => KeyPre w (c, i) s) w cfg rem
      1 s ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if checkPairwiseDistinctOn key rem then 1 else 0) ∧
    ValidProg w F s prog := by
  obtain ⟨hsafe, hvp, hst, hres⟩ := validProg_forRangeFold_readOnly (n := rem)
    (body := pdOuterBodyProg keyAt) (safe := fun w ((c, i), _) s => KeyPre w (c, i) s)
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
theorem ChkHashEnv.fits_one {w : ℕ} {crt : ChkRt} {hrt : HashRt} {s : Memory.State}
    (h : ChkHashEnv w crt hrt s) : Fits w 1 := by
  obtain ⟨c, U, V, w₀, n_max, θ, henv, -, -, -⟩ := h
  have hw_eq := henv.2.2.1; subst hw_eq
  exact henv.fits_const (by decide)

/-! ### Part 3c: Pairwise-distinct `rKeyAt` check (`checkPairwiseDistinctOn rKeyAt N`) -/

/-- Compute `rKeyAt i` on raw CSR memory (`d = ((crt, hrt), i)` with `i < ckNMax crt`). -/
@[irreducible] def csrRKeyAtProg : (ChkRt × HashRt) × ℕ → Memory.Prog ℕ
  | ((crt, hrt), i_in) => do
    let i ← pure i_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let sb ← scanBucketLoopProg
      (((((ckBase crt, ckOffFb crt), (ckGBits crt, ckW crt)), (one_v, i)), (zero_v, zero_v)),
       ckM crt)
    let q ← readPackedGenProg (((ckBase crt, ckOffQ crt), (ckQBits crt, ckW crt)), i)
    rKeyOfQuotRtProg ((hrt, sb.2), q)

theorem memoryCost_csrRKeyAt_pos (d : (ChkRt × HashRt) × ℕ) (s : Memory.State) :
    0 < memoryCost (csrRKeyAtProg d) s := by
  rcases d with ⟨⟨crt, hrt⟩, i⟩
  unfold csrRKeyAtProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readPackedGen]
  omega

/-- Precondition for `csrRKeyAtProg`. -/
@[expose] def CsrRKeyAtPre (w : ℕ) : (ChkRt × HashRt) × ℕ → Memory.State → Prop
  | ((crt, hrt), i), s => ChkHashEnv w crt hrt s ∧ i < ckNMax crt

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
theorem csrLookupQuot_bind_spec {c U V w n_max base idx r : ℕ} {s : Memory.State}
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
theorem csrRKeyAtProg_spec {c U V w n_max base : ℕ} {θ : SeedWhp c U n_max}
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
      (fun w (((ch, _), j), _) s => CsrRKeyAtPre w (ch, j) s)
      (fun _ _ => 0) := by
  unfold pdInnerBodyProg
  realize [realizes_csrRKeyAt]
  all_goals (
    rcases d with ⟨⟨⟨ch, _⟩, _⟩, _⟩
    first
    | exact h
    | fits [h.1.fits_one])

theorem realizes_rKeyOuterBody :
    Realizes .exact (pdOuterBodyProg csrRKeyAtProg)
      (WordEncoding.encode (α := ((ChkRt × HashRt) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((ch, i), _) s => CsrRKeyAtPre w (ch, i) s)
      (fun _ _ => 0) := by
  have hInner := realizes_forRangeFoldProg realizes_rKeyInnerBody
    (memoryCost_pdInnerBody_pos memoryCost_csrRKeyAt_pos)
  unfold pdOuterBodyProg
  realize [realizes_csrRKeyAt, hInner]
  all_goals (
    rcases d with ⟨⟨⟨crt, hrt⟩, i⟩, ok⟩
    first
    | exact h
    | fits [h.1.fits_one]
    | (obtain ⟨⟨c, U, V, w₀, n_max, θ, henv, heq_crt, heq_hrt, hseed⟩, hi⟩ := h
       have hw_eq := henv.2.2.1; subst hw_eq
       generalize ckBase crt = base at henv heq_crt heq_hrt hseed
       subst heq_crt; subst heq_hrt
       exact pdOuterStep_inner_safe (csrRKeyAtProg_spec henv hseed) hi))


end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
