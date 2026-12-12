/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.ScanBucket
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.Internal
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# Active-Slot and Target-Index Evaluator (`permEvalActDestProg`)

This module implements and certifies `permEvalActDestProg`, which evaluates the `(actBit, destVal)`
pair for slot `x` in both `fastToCsr` (`mode = 1`) and `csrToFast` (`mode ≠ 1`) modes.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.permEvalActDestProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_permEvalActDest`,
  `permEvalActDestProg_step`, `clientResult_permEvalActDestProg_of_ne_one`,
  `clientResult_permEvalActDestProg_one`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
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

attribute [local wram_arith] offPoolOwner offPoolFreeStack offBackAux offQuotWhp offHashFp
  offHashBkt

/-- Evaluate `(actBit, destVal)` for `permuteByTarget` in mode `1` (`fastToCsr`) or mode `0`
(`csrToFast`), guaranteeing `destVal < prNMax prt` unconditionally (`d = ((prt, mode), x)`). -/
@[irreducible] def permEvalActDestProg : (PermRt × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((prt, mode_in), x_in) => do
    let mode ← pure mode_in
    let x ← pure x_in
    let base ← pure (prBase prt)
    let w ← pure (prW prt)
    let nMax ← pure (prNMax prt)
    let M ← pure (prM prt)
    let cf ← pure (prCF prt)
    let cb ← pure (prCB prt)
    let frontTotal ← pure (prFrontTotal prt)
    let poolSize ← pure (prPoolSize prt)
    let gBits ← pure (prGBits prt)
    let offBm ← pure (prOffBktMeta prt)
    let offFb ← pure (prOffFbStart prt)
    let offBp ← pure (prOffBackPtr prt)
    let offPo ← pure (prOffPoolOwner prt)
    let zero_v ← pure 0
    let one_v ← pure 1
    if mode = one_v then
      if x < frontTotal then
        if zero_v < cf then
          let b ← pure (x / cf)
          let loc ← pure (x % cf)
          if b < M then
            let idxCnt ← pure (16 * b)
            let cnt ← readPackedGenProg (((base, offBm), (gBits, w)), idxCnt)
            if loc < cnt then
              let fbb ← readPackedGenProg (((base, offFb), (gBits, w)), b)
              if fbb < nMax then
                let remN ← pure (nMax - fbb)
                if loc < remN then
                  pure (one_v, fbb + loc)
                else pure (zero_v, zero_v)
              else pure (zero_v, zero_v)
            else pure (zero_v, zero_v)
          else pure (zero_v, zero_v)
        else pure (zero_v, zero_v)
      else
        let poolIdx ← pure (x - frontTotal)
        if poolIdx < poolSize then
          if zero_v < cb then
            let enc ← readPackedGenProg (((base, offPo), (gBits, w)), poolIdx)
            let b ← pure (enc / cb)
            let k ← pure (enc % cb)
            if b < M then
              let idxCnt ← pure (16 * b)
              let cnt ← readPackedGenProg (((base, offBm), (gBits, w)), idxCnt)
              if nMax < cnt then
                pure (zero_v, zero_v)
              else if cf < cnt then
                let remCnt ← pure (cnt - cf)
                if k < remCnt then
                  let idxBp ← pure (b * cb + k)
                  let bpVal ← readPackedGenProg (((base, offBp), (gBits, w)), idxBp)
                  if bpVal = poolIdx then
                    let loc ← pure (cf + k)
                    let fbb ← readPackedGenProg (((base, offFb), (gBits, w)), b)
                    if fbb < nMax then
                      let remN ← pure (nMax - fbb)
                      if loc < remN then
                        pure (one_v, fbb + loc)
                      else pure (zero_v, zero_v)
                    else pure (zero_v, zero_v)
                  else pure (zero_v, zero_v)
                else pure (zero_v, zero_v)
              else pure (zero_v, zero_v)
            else pure (zero_v, zero_v)
          else pure (zero_v, zero_v)
        else pure (zero_v, zero_v)
    else
      let N ← readPackedGenProg (((base, offFb), (gBits, w)), M)
      if x < N then
        let sb ← scanBucketLoopProg
          (((((base, offFb), (gBits, w)), (one_v, x)), (zero_v, zero_v)), M)
        let b ← pure sb.2
        if b < M then
          let fbb ← readPackedGenProg (((base, offFb), (gBits, w)), b)
          if x < fbb then
            pure (zero_v, zero_v)
          else
            let loc ← pure (x - fbb)
            if loc < cf then
              pure (one_v, b * cf + loc)
            else
              let k ← pure (loc - cf)
              if k < cb then
                let idxBp ← pure (b * cb + k)
                let bpVal ← readPackedGenProg (((base, offBp), (gBits, w)), idxBp)
                if bpVal < poolSize then
                  pure (one_v, frontTotal + bpVal)
                else pure (zero_v, zero_v)
              else pure (zero_v, zero_v)
        else pure (zero_v, zero_v)
      else pure (zero_v, zero_v)

private theorem front_add_pool_lt_n_max {n_max bpVal : ℕ} (h : bpVal < poolSizeWhp n_max) :
    numBucketsWhp n_max * capFrontWhp n_max + bpVal < n_max := by
  wram_omega

theorem realizes_permEvalActDest :
    Realizes .exact permEvalActDestProg
      (WordEncoding.encode (α := (PermRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => match d with
        | ((prt, _), x) =>
          ∃ c U V w₀ n_max,
            WhpLargeEnv c U V w₀ n_max w (prBase prt) ∧
            prt = mkPermRt c U V w₀ n_max (prBase prt) ∧
            x < n_max)
      (fun _ _ => 0) := by
  unfold permEvalActDestProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen, realizes_scanBucketLoop]
  all_goals (
    rcases d with ⟨⟨prt, mode⟩, x⟩
    clear hwords hmem
    obtain ⟨c, U, V, w₀, n_max, henv, heq_prt, hx_lt⟩ := h
    have hw := henv.2.1
    have hw_eq := henv.2.2.1
    subst hw_eq
    generalize prBase prt = base at henv heq_prt
    subst heq_prt
    obtain ⟨hM_lt, hM1_le, h16M, hMcb, hps, _, _, _, _⟩ := perm_bounds henv
    have hcs_sb := (scanBucketLoop_invariant (target := x) henv (Or.inl ⟨rfl, rfl⟩) (s := s)).2.1
    dsimp only [mkPermRt, prBase, prW, prNMax, prM, prCF, prCB, prFrontTotal, prPoolSize, prGBits,
      prOffBktMeta, prOffFbStart, prOffBackPtr, prOffPoolOwner] at *
    simp only [hcs, hcs_sb] at *
    have hMcf_le : numBucketsWhp n_max * capFrontWhp n_max ≤ n_max :=
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.mul_div_le _ _)
    first
    | exact henv.fits_const (by decide)
    | omega
    | exact henv.fits_of_le_n_max (by omega)
    | (refine (henv.fits_of_le_n_max hMcb).of_le (mul_add_lt_mul_bound ?_ ?_).le
       · assumption
       · first | exact Nat.mod_lt _ (by assumption) | assumption)
    | (apply to_true_exists (w := w)
       refine pr_bp_safe henv _ (mul_add_lt_mul_bound ?_ ?_)
       · assumption
       · first | exact Nat.mod_lt _ (by assumption) | assumption)
    | (refine (henv.fits_of_le_n_max hMcf_le).of_le (mul_add_lt_mul_bound ?_ ?_).le <;> assumption)
    | (refine henv.fits_of_le_n_max (front_add_pool_lt_n_max ?_).le; assumption)
    | (apply to_true_exists (w := w); refine henv.bktMeta_safe ?_; omega)
    | (apply to_true_exists (w := w); refine henv.fbStart_safe ?_; omega)
    | (apply to_true_exists (w := w); refine pr_po_safe henv _ ?_; omega)
    | exact (scanBucketLoop_invariant (target := x) henv (Or.inl ⟨rfl, rfl⟩)).1
  )

/-- Structural `CostBoundedStep` invariant of `permEvalActDestProg`: leaves memory unchanged,
satisfies `ValidProg`, and returns `(actBit, destVal)` with `destVal < n_max`. -/
theorem permEvalActDestProg_step {c U V w n_max base mode x : ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) :
    ∃ r C,
      CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
        (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x)) s r C ∧
      r.2 < n_max := by
  have hw := henv.2.1
  have hn_pos : 0 < n_max := (whpThreshold_pos c).trans_le henv.2.2.2.1
  have hMcf_le : numBucketsWhp n_max * capFrontWhp n_max ≤ n_max :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.mul_div_le _ _)
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  have hbm_b := seg_add_le (base := base) hseg.2.2.2.2.1
  have hfb_b := seg_add_le (base := base) hseg.2.2.2.2.2.1
  have hbp_b := seg_add_le (base := base) hseg.2.2.2.2.2.2.1
  have hpo_b := seg_add_le (base := base) hseg.2.2.2.2.2.2.2.2.1
  obtain ⟨_, hsb_st, _, hsb_vp⟩ :=
    scanBucketLoop_invariant (target := x) henv (Or.inl ⟨rfl, rfl⟩) (s := s)
  let F := base + largeSpaceWhp c U V w n_max
  have hret : ∀ {r : ℕ × ℕ}, r.2 < n_max →
      ∃ r' C, CostBoundedStep w F s (pure r) s r' C ∧ r'.2 < n_max :=
    fun hr => ⟨_, 0, .pure s _, hr⟩
  have hzero : ∃ r' C, CostBoundedStep w F s (pure (0, 0)) s r' C ∧ r'.2 < n_max := hret hn_pos
  have hbind : ∀ {α} {f : Memory.Prog α} {g : α → Memory.Prog (ℕ × ℕ)} {a C₁},
      CostBoundedStep w F s f s a C₁ →
      (∃ r C₂, CostBoundedStep w F s (g a) s r C₂ ∧ r.2 < n_max) →
      ∃ r C, CostBoundedStep w F s (f >>= g) s r C ∧ r.2 < n_max :=
    fun hf ⟨r, C₂, hg, hr⟩ => ⟨r, _, hf.bind hg, hr⟩
  unfold permEvalActDestProg
  dsimp only [mkPermRt, prBase, prW, prNMax, prM, prCF, prCB, prFrontTotal, prPoolSize, prGBits,
    prOffBktMeta, prOffFbStart, prOffBackPtr, prOffPoolOwner]
  simp only [pure_bind]
  by_cases hm : mode = 1
  · simp only [hm, ↓reduceIte]
    by_cases hft : x < numBucketsWhp n_max * capFrontWhp n_max
    · simp only [hft, ↓reduceIte]
      by_cases hcf : 0 < capFrontWhp n_max
      · simp only [hcf, ↓reduceIte]
        by_cases hb : x / capFrontWhp n_max < numBucketsWhp n_max
        · simp only [hb, ↓reduceIte]
          refine hbind (.readPackedGen hw (by omega) hbm_b rfl) ?_
          split_ifs
          · refine hbind (.readPackedGen hw (by omega) hfb_b rfl) ?_
            split_ifs <;> first | exact hzero | exact hret (by omega)
          · exact hzero
        · simp only [hb, ↓reduceIte]; exact hzero
      · simp only [hcf, ↓reduceIte]; exact hzero
    · simp only [hft, ↓reduceIte]
      by_cases hps : x - numBucketsWhp n_max * capFrontWhp n_max < poolSizeWhp n_max
      · simp only [hps, ↓reduceIte]
        by_cases hcb : 0 < capBackWhp n_max
        · simp only [hcb, ↓reduceIte]
          refine hbind (.readPackedGen hw hps hpo_b rfl) ?_
          split_ifs with hb
          · refine hbind (.readPackedGen hw (by omega) hbm_b rfl) ?_
            split_ifs
            · exact hzero
            · refine hbind (.readPackedGen hw
                (mul_add_lt_mul_bound hb (Nat.mod_lt _ hcb)) hbp_b rfl) ?_
              split_ifs
              · refine hbind (.readPackedGen hw (by omega) hfb_b rfl) ?_
                split_ifs <;> first | exact hzero | exact hret (by omega)
              · exact hzero
            · exact hzero
            · exact hzero
          · exact hzero
        · simp only [hcb, ↓reduceIte]; exact hzero
      · simp only [hps, ↓reduceIte]; exact hzero
  · simp only [hm, ↓reduceIte]
    refine hbind (.readPackedGen hw (Nat.lt_succ_self _) hfb_b rfl) ?_
    split_ifs
    · refine hbind ⟨hsb_st, rfl, le_rfl, hsb_vp⟩ ?_
      split_ifs with hb
      · refine hbind (.readPackedGen hw (by omega) hfb_b rfl) ?_
        split_ifs with hxf hloc hk
        · exact hzero
        · exact hret ((mul_add_lt_mul_bound hb hloc).trans_le hMcf_le)
        · refine hbind (.readPackedGen hw (mul_add_lt_mul_bound hb hk) hbp_b rfl) ?_
          split_ifs with hbp'
          · exact hret (front_add_pool_lt_n_max hbp')
          · exact hzero
        · exact hzero
      · exact hzero
    · exact hzero


/-- Exact evaluation of `permEvalActDestProg` in mode `mode ≠ 1` (`csrToFast`). -/
theorem clientResult_permEvalActDestProg_of_ne_one {c U V w n_max base mode x : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hm : mode ≠ 1) (s : Memory.State) :
    let M := numBucketsWhp n_max
    let cf := capFrontWhp n_max
    let cb := capBackWhp n_max
    let gBits := globalPtrBits n_max
    let fbRd := fun k => readPacked (base + offFbStart c U V w n_max) gBits w s.mem k
    let b := csrBucketOfIdx fbRd x M
    let bpVal := readPacked (base + offBackPtr c U V w n_max) gBits w s.mem
      (b * cb + (x - fbRd b - cf))
    (Memory.spec 0).clientResult s (permEvalActDestProg ((mkPermRt c U V w n_max base, mode), x)) =
      if x < fbRd M then
        if b < M then
          if x < fbRd b then (0, 0)
          else if x - fbRd b < cf then (1, b * cf + (x - fbRd b))
          else if x - fbRd b - cf < cb then
            if bpVal < poolSizeWhp n_max then (1, M * cf + bpVal) else (0, 0)
          else (0, 0)
        else (0, 0)
      else (0, 0) := by
  obtain ⟨_, hsb_st, hsb_res, _⟩ :=
    scanBucketLoop_invariant (target := x) henv (Or.inl ⟨rfl, rfl⟩) (s := s)
  simp only [Nat.one_mul] at hsb_res
  dsimp only
  unfold permEvalActDestProg
  dsimp only [mkPermRt, prBase, prW, prNMax, prM, prCF, prCB, prFrontTotal, prPoolSize, prGBits,
    prOffBktMeta, prOffFbStart, prOffBackPtr, prOffPoolOwner]
  simp only [pure_bind, hm, ↓reduceIte]
  rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen]
  by_cases hxN : x < readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem
      (numBucketsWhp n_max)
  · simp only [hxN, ↓reduceIte]
    rw [clientResult_bind, hsb_st, hsb_res]
    dsimp only
    by_cases hb : csrBucketOfIdx (fun k => readPacked (base + offFbStart c U V w n_max)
        (globalPtrBits n_max) w s.mem k) x (numBucketsWhp n_max) < numBucketsWhp n_max
    · simp only [hb, ↓reduceIte]
      rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen]
      let fb_b := readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem
        (csrBucketOfIdx (fun k => readPacked (base + offFbStart c U V w n_max)
          (globalPtrBits n_max) w s.mem k) x (numBucketsWhp n_max))
      by_cases h1 : x < fb_b
      · rw [ite_eq_left h1, ite_eq_left h1]
        rfl
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : x - fb_b < capFrontWhp n_max
        · rw [ite_eq_left h2, ite_eq_left h2]
          rfl
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : x - fb_b - capFrontWhp n_max < capBackWhp n_max
          · rw [ite_eq_left h3, ite_eq_left h3]
            rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen]
            split_ifs <;> rfl
          · rw [ite_eq_right h3, ite_eq_right h3]
            rfl
    · simp only [hb, ↓reduceIte]
      rfl
  · simp only [hxN, ↓reduceIte]
    rfl

/-- In mode `1` (`fastToCsr`), `permEvalActDestProg` returns `(1, fastToCsrDest n_max fs x)` on the
live slots `fastToCsrAct n_max fs x` and `(0, 0)` elsewhere, from any memory holding the
`bktCount`, `backPtr` and `poolOwner` arrays of `fs` and the prefix sums `buildFbStart` of the
counts. -/
theorem clientResult_permEvalActDestProg_one {c U V w n_max base x : ℕ} {fs : FastState}
    {s : Memory.State}
    (hbm : ∀ b < numBucketsWhp n_max, readPacked (base + offBktMeta c U V w n_max)
      (globalPtrBits n_max) w s.mem (16 * b) = fs.bktCount b)
    (hfb : ∀ b < numBucketsWhp n_max, readPacked (base + offFbStart c U V w n_max)
      (globalPtrBits n_max) w s.mem b = buildFbStart (numBucketsWhp n_max) fs.bktCount b)
    (hbp : ∀ b < numBucketsWhp n_max, ∀ k < capBackWhp n_max,
      readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s.mem
        (b * capBackWhp n_max + k) = fs.backPtr b k)
    (hpo : ∀ j < poolSizeWhp n_max, readPacked (base + offPoolOwner c U V w n_max)
      (globalPtrBits n_max) w s.mem j = fs.poolOwner j)
    (hcnt : ∀ b < numBucketsWhp n_max,
      buildFbStart (numBucketsWhp n_max) fs.bktCount b + fs.bktCount b ≤ n_max) :
    (Memory.spec 0).clientResult s (permEvalActDestProg ((mkPermRt c U V w n_max base, 1), x)) =
      if fastToCsrAct n_max fs x then (1, fastToCsrDest n_max fs x) else (0, 0) := by
  unfold permEvalActDestProg
  dsimp only [mkPermRt, prBase, prW, prNMax, prM, prCF, prCB, prFrontTotal, prPoolSize, prGBits,
    prOffBktMeta, prOffFbStart, prOffBackPtr, prOffPoolOwner]
  simp only [pure_bind, ↓reduceIte]
  unfold fastToCsrAct fastToCsrDest
  by_cases hft : x < numBucketsWhp n_max * capFrontWhp n_max
  · simp only [hft, ↓reduceIte]
    by_cases hcf : 0 < capFrontWhp n_max
    · simp only [hcf, ↓reduceIte]
      by_cases hb : x / capFrontWhp n_max < numBucketsWhp n_max
      · simp only [hb, ↓reduceIte]
        rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen, hbm _ hb]
        by_cases hloc : x % capFrontWhp n_max < fs.bktCount (x / capFrontWhp n_max)
        · simp only [hloc, ↓reduceIte]
          rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen, hfb _ hb]
          have := hcnt _ hb
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          rfl
        · simp [clientResult_pure_whp, hloc]
      · simp [clientResult_pure_whp, hb]
    · simp [clientResult_pure_whp, hcf]
  · simp only [hft, ↓reduceIte]
    set pIdx := x - numBucketsWhp n_max * capFrontWhp n_max
    by_cases hps : pIdx < poolSizeWhp n_max
    · simp only [hps, ↓reduceIte]
      by_cases hcb : 0 < capBackWhp n_max
      · simp only [hcb, ↓reduceIte]
        rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen, hpo _ hps]
        set b := fs.poolOwner pIdx / capBackWhp n_max
        set k := fs.poolOwner pIdx % capBackWhp n_max
        by_cases hb : b < numBucketsWhp n_max
        · simp only [hb, ↓reduceIte]
          rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen, hbm _ hb]
          have := hcnt _ hb
          rw [ite_eq_right (by omega : ¬n_max < fs.bktCount b)]
          by_cases hcf : capFrontWhp n_max < fs.bktCount b
          · simp only [hcf, ↓reduceIte]
            by_cases hk : k < fs.bktCount b - capFrontWhp n_max
            · simp only [hk, ↓reduceIte]
              rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen,
                hbp _ hb k (Nat.mod_lt _ hcb)]
              by_cases heq : fs.backPtr b k = pIdx
              · have hlt : capFrontWhp n_max + k < fs.bktCount b := by omega
                simp only [heq, hlt, ↓reduceIte, and_self, decide_true]
                rw [clientResult_bind, clientState_readPackedGen, clientResult_readPackedGen,
                  hfb _ hb, ite_eq_left (by omega), ite_eq_left (by omega)]
                simp only [clientResult_pure_whp, Nat.add_assoc]
              · simp [clientResult_pure_whp, heq]
            · have hk' : ¬(capFrontWhp n_max + k < fs.bktCount b) := by omega
              simp [clientResult_pure_whp, hk, hk']
          · have hk' : ¬(capFrontWhp n_max + k < fs.bktCount b) := by omega
            simp [clientResult_pure_whp, hcf, hk']
        · simp [clientResult_pure_whp, hb]
      · simp [clientResult_pure_whp, hcb]
    · simp [clientResult_pure_whp, hps]

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
