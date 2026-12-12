/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSeedCheckProg.BucketLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# Certified Scratch-Free `checkGoodSeedOnStateGenProg`

This module implements per-bucket collision-free salt discovery into `offBktMeta` and the top-level
scratch-free `checkGoodSeedOnStateGenProg` subroutine.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.checkGoodSeedOnStateGenProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_checkGoodSeedOnStateGen`,
  `checkGoodSeedOnStateGenProg_spec`.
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

private theorem offQuot_le_offBktMeta (c U V w n_max : ℕ) :
    offQuotWhp c w n_max ≤ offBktMeta c U V w n_max := by wram_omega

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
      (fun w (((cfg, _), j), _) s => CsrFpAtPre w (cfg, j) s)
      (fun _ _ => 0) := by
  unfold pdInnerBodyProg
  realize [realizes_csrFpAt]
  all_goals (
    rcases d with ⟨⟨⟨_, _⟩, _⟩, _⟩
    first
    | exact h
    | fits [h.1.fits_one])

private theorem realizes_fpOuterBody :
    Realizes .exact (pdOuterBodyProg csrFpAtProg)
      (WordEncoding.encode (α := ((((ChkRt × HashRt) × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, i), _) s => CsrFpAtPre w (cfg, i) s)
      (fun _ _ => 0) := by
  have hInner := realizes_forRangeFoldProg realizes_fpInnerBody
    (memoryCost_pdInnerBody_pos memoryCost_csrFpAt_pos)
  unfold pdOuterBodyProg
  realize [realizes_csrFpAt, hInner]
  all_goals (
    rcases d with ⟨⟨⟨⟨⟨crt, hrt⟩, salt⟩, lo⟩, t⟩, ok⟩
    first
    | exact h
    | fits [h.1.fits_one]
    | (obtain ⟨⟨c, U, V, w₀, n_max, θ, henv, heq_crt, heq_hrt, hseed⟩, hidx⟩ := h
       have hw_eq := henv.2.2.1; subst hw_eq
       generalize ckBase crt = base at henv heq_crt heq_hrt hseed
       subst heq_crt; subst heq_hrt
       exact pdOuterStep_inner_safe
         (csrFpAtProg_spec (salt := salt) (len := t + 1) henv hseed hidx) (Nat.lt_succ_self t)))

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

private def csrFpAt (c U n_max : ℕ) (θ : SeedWhp c U n_max) (fb q : ℕ → ℕ) (salt idx : ℕ) : ℕ :=
  let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt)
    (csrBucketOfIdx fb idx (numBucketsWhp n_max)) (q idx)
  if hs : salt < sMaxWhp c n_max then
    if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
  else 0

private theorem csrFpAt_congr {c U n_max : ℕ} {θ : SeedWhp c U n_max}
    {fb₁ fb₂ q₁ q₂ : ℕ → ℕ} {salt idx : ℕ}
    (hfb : ∀ k ≤ numBucketsWhp n_max, fb₁ k = fb₂ k) (hq : q₁ idx = q₂ idx) :
    csrFpAt c U n_max θ fb₁ q₁ salt idx = csrFpAt c U n_max θ fb₂ q₂ salt idx := by
  simp only [csrFpAt, csrBucketOfIdx_congr hfb, hq]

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
    let fpMem : ℕ → ℕ → ℕ := csrFpAt c U n_max θ fbMem qMem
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

private theorem seedCheck_seg_bounds (c U V w n_max base : ℕ) :
    32 ≤ offQuotWhp c w n_max ∧
    offQuotWhp c w n_max + packedWords n_max (quotBitsWhp U n_max) w = offValWhp c U w n_max ∧
    offValWhp c U w n_max + packedWords n_max (valBits V) w = offPermAct c U V w n_max ∧
    offPermAct c U V w n_max ≤ offBktMeta c U V w n_max ∧
    base + offBktMeta c U V w n_max +
      packedWords (16 * numBucketsWhp n_max) (globalPtrBits n_max) w ≤
      base + largeSpaceWhp c U V w n_max ∧
    base + offFbStart c U V w n_max +
      packedWords (numBucketsWhp n_max + 1) (globalPtrBits n_max) w ≤
      base + largeSpaceWhp c U V w n_max ∧
    offBktMeta c U V w n_max +
      packedWords (16 * numBucketsWhp n_max) (globalPtrBits n_max) w =
      offFbStart c U V w n_max := by
  obtain ⟨hbm_b, hfb_b, hbm_end, _⟩ := WhpLargeEnv.bktMeta_fbStart_seg c U V w n_max base
  exact ⟨by wram_omega, rfl, rfl, by wram_omega, hbm_b, hfb_b, hbm_end⟩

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
    let salt1Of : ℕ → ℕ := fun b =>
      findSaltInRange (csrFpAt c U n_max θ fbMem qMem) (fbMem b) (fbMem (b + 1) - fbMem b)
        (sMaxWhp c n_max)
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
  intro crt hrt M fbMem qMem salt1Of
  have hw := henv.2.1
  have hsMax_lt := (large_bounds_lt_n_max henv.2.2.2.1).2.2.2.2.1
  obtain ⟨h32_q, hl_v, hl_pa, hpa_le_bm, _, hfb_b, hbm_end⟩ :=
    seedCheck_seg_bounds c U V w n_max base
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
      have hfb_eq (k : ℕ) (hk : k ≤ M) :
          readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem k = fbMem k :=
        readPacked_congr hw (fun a ⟨ha1, _⟩ => hout a (Or.inr ha1)) (Nat.lt_succ_of_le hk)
      have hq_eq (idx : ℕ) (hidx : idx < n_max) :
          readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem idx = qMem idx :=
        readPacked_congr hw (fun a ⟨_, ha2⟩ => hout a (Or.inl (by omega))) hidx
      obtain ⟨hlo_le_hi, hhi_le_n⟩ := hfb_adj b₀ hb_lt
      set lo := fbMem b₀
      set len := fbMem (b₀ + 1) - lo
      have hlo_len : lo + len ≤ n_max := by
        dsimp only [lo, len, fbMem] at hlo_le_hi hhi_le_n ⊢
        wram_omega
      obtain ⟨_, hfsl_st, hfsl_res, hfsl_vp⟩ := findSaltLoop_spec (lo := lo) (len := len)
        henv hseed_s hlo_len (s := s)
      rw [findSaltInRange_congr (lo := lo) (len := len) (k := sMaxWhp c n_max)
        fun salt _ idx _ hidx =>
          csrFpAt_congr (θ := θ) (salt := salt) hfb_eq (hq_eq idx (by omega))] at hfsl_res
      set s1_val := salt1Of b₀
      have hs1_le : s1_val ≤ sMaxWhp c n_max := findSaltInRange_le
      obtain ⟨hws_st, hws_res, hws_vp⟩ := writeSaltResultProg_spec (b := b₀) (allOk := ok₀)
        (s1 := s1_val) henv hb_lt hs1_le (s := s)
      set m1 := writePacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem
        (16 * b₀ + 1) (s1_val - 1)
      obtain ⟨r, C, ⟨hs_step, hr_step, -, hvp_step⟩, hr⟩ : ∃ r C, CostBoundedStep w
          (base + largeSpaceWhp c U V w n_max) s (findSaltsBktBodyProg (((crt, hrt), b₀), ok₀))
          { mem := m1, frontier := s.frontier } r C ∧
          r = if allSaltsFoundRec salt1Of (b₀ + 1) then 1 else 0 := by
        unfold findSaltsBktBodyProg
        simp only [pure_bind]
        refine ⟨_, _,
          (CostBoundedStep.readPackedGen hw (by omega) hfb_b (hfb_eq b₀ hb_lt.le)).bind <|
          (CostBoundedStep.readPackedGen hw (by omega) hfb_b (hfb_eq (b₀ + 1) hb_lt)).bind <|
          .if_pos (show fbMem b₀ ≤ fbMem (b₀ + 1) from hlo_le_hi) <|
          .if_pos (show fbMem (b₀ + 1) ≤ n_max from hhi_le_n) <|
          (CostBoundedStep.mk hfsl_st hfsl_res le_rfl hfsl_vp).bind <|
          CostBoundedStep.mk hws_st hws_res le_rfl hws_vp, ?_⟩
        dsimp only [allSaltsFoundRec, s1_val]
        rw [← hok]
        by_cases ha0 : allSaltsFoundRec salt1Of b₀ = true
        · by_cases hsz : salt1Of b₀ = 0 <;> simp [ha0, hsz]
        · simp [Bool.eq_false_iff.mpr ha0]
      subst hr
      rw [hs_step, hr_step]
      refine ⟨⟨⟨c, U, V, w, n_max, θ, henv, rfl, rfl, hseed_s⟩, hb_lt⟩, hvp_step, rfl, hf,
        fun b hb => ?_, fun a ha => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
        · rw [readPacked_writePacked_of_ne hw _ (by omega)]
          exact hsalts b hlt
        · exact readPacked_writePacked_self _ _ _ _ _
            (lt_two_pow_globalPtrBits_of_le_n_max (by omega))
      · dsimp only [m1]
        rw [writePacked_outside hw _ (show 16 * b₀ + 1 < 16 * numBucketsWhp n_max by omega) _
          (by omega)]
        exact hout a ha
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
    obtain ⟨hmc_st, hmc_res, _, _⟩ := mkChkRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s
    obtain ⟨hmh_st, hmh_res, _, _⟩ := mkHashRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s
    simp only [mkWhpParams_fst, hmc_st, hmc_res, hmh_st, hmh_res] at *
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
  obtain ⟨h32_q, hl_v, hl_pa, hpa_le_bm, _, hfb_b, _⟩ := seedCheck_seg_bounds c U V w n_max base
  set M := numBucketsWhp n_max
  set N := csr.fbStart M
  have hN_le : N ≤ n_max := hv.2.2.1
  have hmono := fbStart_mono_of_adj hv.2.1
  set crt := mkChkRt c U V w n_max base
  set hrt := mkHashRt c U w n_max base
  set fbMem := fun b => readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem b
  set qMem := fun k => readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem k
  have hfb_eq : ∀ b ≤ M, fbMem b = csr.fbStart b := hrep.2.1
  have hq_eq : ∀ i < n_max, qMem i = csr.qArr i := fun i hi => (hrep.2.2 i hi).1
  obtain ⟨_, hbl_st, hbl_res, hbl_vp⟩ := chkBalLoop_spec henv hN_le s
  have hbal_congr : ∀ k ≤ M, checkAllBalancedCsr M (deltaWhp n_max) N fbMem k =
      checkAllBalancedCsr M (deltaWhp n_max) N csr.fbStart k :=
    Nat.rec (fun _ => rfl) fun k ih hk => by
      simp only [checkAllBalancedCsr, ih (Nat.le_of_succ_le hk),
        hfb_eq k (Nat.le_of_succ_le hk), hfb_eq (k + 1) hk]
  rw [hbal_congr M le_rfl] at hbl_res
  let keyValAt (i : ℕ) : ℕ :=
    feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt)
      (csrBucketOfIdx csr.fbStart i M) (csr.qArr i)
  let rKeyAt (i : ℕ) : ℕ :=
    if h : keyValAt i < U then fpReducedKey c U n_max θ.fp ⟨keyValAt i, h⟩ else 0
  have hrk (i : ℕ) (hi : i < N) : CsrRKeyAtPre w ((crt, hrt), i) s ∧
      (Memory.spec 0).clientState s (csrRKeyAtProg ((crt, hrt), i)) = s ∧
      (Memory.spec 0).clientResult s (csrRKeyAtProg ((crt, hrt), i)) = rKeyAt i ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s (csrRKeyAtProg ((crt, hrt), i)) := by
    obtain ⟨hpre, hst, hres, hvp⟩ := csrRKeyAtProg_spec henv hseed i (hi.trans_le hN_le)
    refine ⟨hpre, hst, hres.trans ?_, hvp⟩
    dsimp only [rKeyAt, keyValAt]
    simp only [M, csrBucketOfIdx_congr hrep.2.1, (hrep.2.2 i (hi.trans_le hN_le)).1]
  obtain ⟨_, hrl_st, hrl_res, hrl_vp⟩ := pdOuterLoop_spec hrk N le_rfl
  obtain ⟨_, hsl_f, hsl_res, hsl_vp, hsl_salts, hsl_out⟩ :=
    findSaltsBktLoop_spec henv hseed (s₀ := s) fun b hb => by
      dsimp only
      rw [hrep.2.1 b hb.le, hrep.2.1 (b + 1) hb]
      exact ⟨hv.2.1 b hb, (hmono (b + 1) M hb le_rfl).trans hN_le⟩
  set s_sl := (Memory.spec 0).clientState s (forRangeFoldProg findSaltsBktBodyProg (crt, hrt) M 1)
  let salt1Pure (b : ℕ) : ℕ :=
    findSaltInRange (csrFpAt c U n_max θ csr.fbStart csr.qArr)
      (csr.fbStart b) (csr.fbStart (b + 1) - csr.fbStart b) (sMaxWhp c n_max)
  have hsalt1_eq (b : ℕ) (hb : b < M) :
      findSaltInRange (csrFpAt c U n_max θ fbMem qMem) (fbMem b) (fbMem (b + 1) - fbMem b)
        (sMaxWhp c n_max) = salt1Pure b := by
    rw [hfb_eq b hb.le, hfb_eq (b + 1) hb]
    have := (hmono (b + 1) M hb le_rfl).trans hN_le
    have := hv.2.1 b hb
    exact findSaltInRange_congr fun _ _ idx _ hidx =>
      csrFpAt_congr (θ := θ) hfb_eq (hq_eq idx (by omega))
  have hall_congr : ∀ k ≤ M,
      allSaltsFoundRec (fun b => findSaltInRange (csrFpAt c U n_max θ fbMem qMem)
        (fbMem b) (fbMem (b + 1) - fbMem b) (sMaxWhp c n_max)) k =
      Nat.rec true (fun b prev => prev && (salt1Pure b != 0)) k :=
    Nat.rec (fun _ => rfl) fun k ih hk => by
      simp only [allSaltsFoundRec, ih (Nat.le_of_succ_le hk), hsalt1_eq k (Nat.lt_of_succ_le hk)]
  rw [hall_congr M le_rfl] at hsl_res
  obtain ⟨r, C, ⟨hst, hres, -, hvp⟩, hr⟩ : ∃ r C, CostBoundedStep w
      (base + largeSpaceWhp c U V w n_max) s
      (checkGoodSeedOnStateGenProg (mkWhpParams c U V w n_max, base)) s_sl r C ∧
      r = if (checkGoodSeedOnState c U n_max θ csr).1 then 1 else 0 := by
    simp only [checkGoodSeedOnStateGenProg, checkGoodSeedBodyProg, mkWhpParams_fst, pure_bind]
    refine ⟨_, _,
      (CostBoundedStep.of (mkChkRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
        (base := base) hth s)).bind <|
      (CostBoundedStep.of (mkHashRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
        (base := base) hth s)).bind <|
      (CostBoundedStep.readPackedGen hw (Nat.lt_succ_self _) hfb_b (hrep.2.1 M le_rfl)).bind <|
      .if_pos hN_le <| (CostBoundedStep.mk hbl_st hbl_res le_rfl hbl_vp).bind <|
      (CostBoundedStep.mk hrl_st hrl_res le_rfl hrl_vp).bind <|
      (CostBoundedStep.mk rfl hsl_res le_rfl hsl_vp).bind <|
      .ite (.ite (.pure _ _) (.pure _ _)) (.pure _ _), ?_⟩
    exact (by decide : ∀ b₁ b₂ b₃ : Bool, (if (if b₁ then 1 else 0) = 1 then
      if (if b₂ then 1 else 0) = 1 then (if b₃ then 1 else 0) else 0 else 0 : ℕ) =
        if b₁ && b₂ && b₃ then 1 else 0) _ _ _
  subst hr
  dsimp only
  rw [hst]
  refine ⟨hres,
    SeedWhpMemRep.congr_hash hw (fun a _ ha2 => (hsl_out a (Or.inl (by omega))).symm) hseed,
    ⟨by
       rw [hsl_out (base + hdrMode) (Or.inl (by wram_omega))]
       exact hrep.1,
     fun b hb => (readPacked_congr hw (fun a ⟨ha1, _⟩ => hsl_out a (Or.inr ha1))
       (Nat.lt_succ_of_le hb)).trans (hrep.2.1 b hb),
     fun i hi => ⟨(readPacked_congr hw (fun a ⟨_, ha2⟩ => hsl_out a (Or.inl (by omega))) hi).trans
       (hrep.2.2 i hi).1, (readPacked_congr hw (fun a ⟨_, ha2⟩ => hsl_out a (Or.inl (by omega)))
       hi).trans (hrep.2.2 i hi).2⟩⟩,
    fun b hb => (hsl_salts b hb).trans (congrArg (· - 1) (hsalt1_eq b hb)),
    hsl_f, hvp, fun a ha => ha.elim (fun h => hsl_out a (Or.inl (by omega)))
      fun h => hsl_out a (Or.inr ((Nat.le_add_right _ _).trans hfb_b |>.trans h))⟩


end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
