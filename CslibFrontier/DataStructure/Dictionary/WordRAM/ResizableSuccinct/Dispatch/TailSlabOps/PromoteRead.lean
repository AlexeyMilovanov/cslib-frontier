/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.WindowHelpers

/-!
# Slab Promotion Step Definitions and Read Specification (`compPromoteStepGenProg`)

Defines the per-coordinate promotion step `compPromoteStepGenProg` and its metadata/dense-index read
specification `compPromoteStep_read_spec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM

attribute [local simp] Realization.memoryCost_bind' Realization.memoryCost_map

/-- Read tail-pointer pair `(t_u, t_top)` from compacted `GlobalMeta` for promotion step `k`. -/
@[expose] def compPromoteReadPtrsProg : ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | (((cp, metaBase), b), k) => do
    let u := cpSlabSizeSubOne cp - k
    let r_top := cpSlabSize cp + u
    let ptr_u_idx := cpGmTailPtrBase cp + (b * cpTailCap cp + u)
    let ptr_top_idx := cpGmTailPtrBase cp + (b * cpTailCap cp + r_top)
    let t_u ← readCompGMGenProg ((cp, metaBase), ptr_u_idx)
    let t_top ← readCompGMGenProg ((cp, metaBase), ptr_top_idx)
    pure (t_u, t_top)

/-- Read `(b_win, n')` from compacted `GlobalMeta` counts for promotion step `k`. -/
@[expose] def compPromoteReadCountsProg : (CompParams × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((cp, metaBase), k) => do
    let p_new ← readCompGMGenProg ((cp, metaBase), 0)
    let n_tails ← readCompGMGenProg ((cp, metaBase), 1)
    pure (p_new * cpSlabSize cp + k, n_tails - 1)

/-- Read combined `((b_win, n'), (t_u, t_top))` metadata tuple for promotion step `k`. -/
@[expose] def compPromoteReadGMProg : ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | (((cp, metaBase), b), k) => do
    let ts ← compPromoteReadPtrsProg (((cp, metaBase), b), k)
    let wn ← compPromoteReadCountsProg ((cp, metaBase), k)
    pure (wn, ts)

/-- Read circular-window indices `(c_u, (c_top, c_last))` from `TailToDense` for promotion. -/
@[expose] def compPromoteReadTDProg :
    (CompParams × ℕ) × (ℕ × (ℕ × ℕ)) → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((cp, metaBase), (n', (t_u, t_top))) => do
    let c_u ← readCompTDGenProg ((cp, metaBase), t_u)
    let c_top ← readCompTDGenProg ((cp, metaBase), t_top)
    let c_last ← readCompTDGenProg ((cp, metaBase), n')
    pure (c_u, (c_top, c_last))

/-- Convert circular-window indices `(c_u, (c_top, c_last))` into dense item indices. -/
@[expose] def compPromoteCalcDenseProg :
    (CompParams × ℕ) × (ℕ × (ℕ × ℕ)) → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((cp, b_win), (c_u, (c_top, c_last))) => do
    let d_u ← denseOfCircGenProg (cp, (b_win, c_u))
    let d_top ← denseOfCircGenProg (cp, (b_win, c_top))
    let d_last ← denseOfCircGenProg (cp, (b_win, c_last))
    pure (d_u, (d_top, d_last))

/-- Resolve dense indices `(d_u, (d_top, d_last))` from promotion step metadata `gmInfo`. -/
@[expose] def compPromoteReadDenseProg :
    (CompParams × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((cp, metaBase), ((b_win, n'), (t_u, t_top))) => do
    let cs ← compPromoteReadTDProg ((cp, metaBase), (n', (t_u, t_top)))
    compPromoteCalcDenseProg ((cp, b_win), cs)

/-- Read promoted item `(q_u, v_u)` and rotate dense slots `d_top → d_u`, `d_last → d_top`,
`b_win → d_last`. -/
@[expose] def compPromoteMoveItemsProg :
    ((CompParams × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((cp, itemBase), b_win), (d_u, (d_top, d_last))) => do
    let q_u ← readCompQuotGenProg ((cp, itemBase), d_u)
    let v_u ← readCompValGenProg ((cp, itemBase), d_u)
    copyCompItemGenProg ((cp, itemBase), (d_top, d_u))
    copyCompItemGenProg ((cp, itemBase), (d_last, d_top))
    copyCompItemGenProg ((cp, itemBase), (b_win, d_last))
    pure (q_u, v_u)

/-- Shrink the circular tail window on the left, write `(q_u, v_u)` at `b_win`, and remove the
promoted tail entry from `GlobalMeta`. -/
@[expose] def compPromoteFinishStepProg :
    (((CompParams × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog Unit
  | ((((cp, (metaBase, itemBase)), b), (b_win, n')), (q_u, v_u)) => do
    winShrinkLeftGenProg ((cp, metaBase), (b_win, n'))
    writeCompItemGenProg (((cp, itemBase), b_win), (q_u, v_u))
    gmRemoveTailOnlyProg ((cpToGmParams cp, metaBase), b)

/-- Single step `k` of `K`-step compacted slab promotion for bucket `b`. -/
@[expose] def compPromoteStepGenProg :
    ((CompParams × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | (((cp, (metaBase, itemBase)), b), k) => do
    let gmInfo ← compPromoteReadGMProg (((cp, metaBase), b), k)
    let ds ← compPromoteReadDenseProg ((cp, metaBase), gmInfo)
    let (wn, _) := gmInfo
    let qv ← compPromoteMoveItemsProg (((cp, itemBase), wn.1), ds)
    compPromoteFinishStepProg (((((cp, (metaBase, itemBase)), b), wn), qv))
    pure (k + 1)

@[simp] theorem memoryCost_compPromoteStepGenProg
    (x : ((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (compPromoteStepGenProg x) s = 98 := by
  rcases x with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, k⟩
  simp [compPromoteStepGenProg, compPromoteReadGMProg, compPromoteReadPtrsProg,
    compPromoteReadCountsProg, compPromoteReadDenseProg, compPromoteReadTDProg,
    compPromoteCalcDenseProg, compPromoteMoveItemsProg, compPromoteFinishStepProg,
    writeCompItemGenProg]

theorem one_le_memoryCost_compPromoteStepGenProg
    (x : ((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (compPromoteStepGenProg x) s := by
  rw [memoryCost_compPromoteStepGenProg]; omega

/-- Precondition for `compPromoteStepGenProg`. -/
@[expose] def CompPromoteStepPre (w : ℕ) :
    ((CompParams × (ℕ × ℕ)) × ℕ) × ℕ → Memory.State → Prop
  | (((cp, (metaBase, itemBase)), b), k), s =>
    ∃ U V N m_cap s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      0 < bucketBits N ∧
      PromoteStepInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b k s_fix ∧
      WindowCoupled metaBase itemBase U V w N
        (compGmAt metaBase U w N s.mem 0 * slabSize N + k)
        (compGmAt metaBase U w N s.mem 1)
        ((compGmAt metaBase U w N s.mem 0 * slabSize N + k) + compGmAt metaBase U w N s.mem 1)
        s_fix s ∧
      (compGmAt metaBase U w N s.mem 0 * slabSize N + k) + compGmAt metaBase U w N s.mem 1 ≤ m_cap

/-- Precondition for `compPromoteReadDenseProg`. -/
@[expose] def CompPromoteReadDensePre (w : ℕ) :
    (CompParams × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.State → Prop
  | ((cp, metaBase), ((b_win, n'), (t_u, t_top))), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      0 < bucketBits N ∧
      b_win + (n' + 1) ≤ N ∧
      t_u < n' + 1 ∧ t_top < n' + 1 ∧ n' + 1 ≤ maxTailItems N ∧
      WindowInv (maxTailItems N) b_win (n' + 1)
        (compTDAt metaBase U w N s.mem) (compDTAt metaBase U w N s.mem)

/-- Precondition for `compPromoteMoveItemsProg`. -/
@[expose] def CompPromoteMoveItemsPre (w : ℕ) :
    ((CompParams × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (((cp, itemBase), b_win), (d_u, (d_top, d_last))), s =>
    ∃ m_cap,
      CompItemEnv w cp itemBase m_cap s ∧
      b_win < m_cap ∧ d_u < m_cap ∧ d_top < m_cap ∧ d_last < m_cap

/-- Precondition for `compPromoteFinishStepProg`. -/
@[expose] def CompPromoteFinishStepPre (w : ℕ) :
    (((CompParams × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop
  | ((((cp, (metaBase, itemBase)), b), (b_win, n')), (_q_u, _v_u)), s =>
    ∃ U V N m_cap,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      0 < bucketBits N ∧
      b < numBuckets N ∧
      b_win ≤ N ∧
      b_win < m_cap ∧
      n' < maxTailItems N ∧
      compDTAt metaBase U w N s.mem (b_win % maxTailItems N) < maxTailItems N ∧
      compTDAt metaBase U w N s.mem n' < maxTailItems N ∧
      TailBijection N (compGmAt metaBase U w N s.mem)
        (fun b' => compGmAt metaBase U w N s.mem (gmRIdx b'))
        (compGmAt metaBase U w N s.mem 1) ∧
      1 ≤ compGmAt metaBase U w N s.mem (gmRIdx b)

theorem compPromoteStep_read_spec {metaBase itemBase U V w N m_cap b k : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hstep : PromoteStepInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b k s_fix)
    (hcpl : WindowCoupled metaBase itemBase U V w N
      (compGmAt metaBase U w N s.mem 0 * slabSize N + k)
      (compGmAt metaBase U w N s.mem 1)
      ((compGmAt metaBase U w N s.mem 0 * slabSize N + k) + compGmAt metaBase U w N s.mem 1)
      s_fix s) :
    let gm := compGmAt metaBase U w N s.mem
    let td := compTDAt metaBase U w N s.mem
    let u := (slabSize N - 1) - k
    let r_top := slabSize N + u
    let b_win := gm 0 * slabSize N + k
    let n' := gm 1 - 1
    let t_u := gm (gmTailPtrIdx N b u)
    let t_top := gm (gmTailPtrIdx N b r_top)
    let d_u := denseOfCirc (maxTailItems N) b_win (td t_u)
    let d_top := denseOfCirc (maxTailItems N) b_win (td t_top)
    let d_last := denseOfCirc (maxTailItems N) b_win (td n')
    (Memory.spec 0).clientState s
      (compPromoteReadGMProg (((mkCompParams U V w N, metaBase), b), k)) = s ∧
    (Memory.spec 0).clientResult s
      (compPromoteReadGMProg (((mkCompParams U V w N, metaBase), b), k)) =
      ((b_win, n'), (t_u, t_top)) ∧
    (Memory.spec 0).clientState s
      (compPromoteReadDenseProg ((mkCompParams U V w N, metaBase), ((b_win, n'), (t_u, t_top)))) =
      s ∧
    (Memory.spec 0).clientResult s
      (compPromoteReadDenseProg ((mkCompParams U V w N, metaBase), ((b_win, n'), (t_u, t_top)))) =
      (d_u, (d_top, d_last)) ∧
    ValidProg w 0 s (compPromoteReadGMProg (((mkCompParams U V w N, metaBase), b), k)) ∧
    ValidProg w 0 s
      (compPromoteReadDenseProg
        ((mkCompParams U V w N, metaBase), ((b_win, n'), (t_u, t_top)))) := by
  intro gm td u r_top b_win n' t_u t_top d_u d_top d_last
  rcases hstep with ⟨hb, hk_lt, htail_fix, _, hrb_fix, _⟩
  have htail : TailBijection N gm (fun b' => gm (gmRIdx b')) (gm 1) :=
    tailBijection_of_gm_eq hcpl.gm_eq htail_fix
  have hrb : gm (gmRIdx b) = 2 * slabSize N - k := (congrFun hcpl.gm_eq (gmRIdx b)).trans hrb_fix
  have hK_pos : 0 < slabSize N := slabSize_pos N
  have hTcap : tailCapPerBucket N = 2 * slabSize N := ite_eq_right hb_pos.ne'
  have hr_le_nt := r_le_ntails_of_tailBijection htail hb
  have hptr_u_lt : gmTailPtrIdx N b u < globalMetaLen N :=
    gmTailPtrIdx_lt hb_pos hb (by dsimp only [u]; omega)
  have hptr_top_lt : gmTailPtrIdx N b r_top < globalMetaLen N :=
    gmTailPtrIdx_lt hb_pos hb (by dsimp only [r_top, u]; omega)
  have h0_lt : 0 < globalMetaLen N := by unfold globalMetaLen; omega
  have h1_lt : 1 < globalMetaLen N := by unfold globalMetaLen; omega
  have htu_lt : t_u < gm 1 := htail.ptr_lt b hb u (by dsimp only [u]; omega)
  have httop_lt : t_top < gm 1 := htail.ptr_lt b hb r_top (by dsimp only [r_top, u]; omega)
  have hn'_lt : n' < gm 1 := by dsimp only [n']; omega
  have hptrs : StepSpec w 0 s
      (compPromoteReadPtrsProg (((mkCompParams U V w N, metaBase), b), k)) s (t_u, t_top) := by
    dsimp only [compPromoteReadPtrsProg, cpSlabSizeSubOne_mk, cpSlabSize_mk, cpGmTailPtrBase_mk,
      cpTailCap_mk, t_u, t_top, u, r_top, gm, gmTailPtrIdx]
    exact (stepSpec_readCompGM henv.compMetaEnv hptr_u_lt).bind <|
      (stepSpec_readCompGM henv.compMetaEnv hptr_top_lt).bind (.pure _ _)
  have hcnts : StepSpec w 0 s
      (compPromoteReadCountsProg ((mkCompParams U V w N, metaBase), k)) s (b_win, n') := by
    dsimp only [compPromoteReadCountsProg, cpSlabSize_mk, b_win, n', gm]
    exact (stepSpec_readCompGM henv.compMetaEnv h0_lt).bind <|
      (stepSpec_readCompGM henv.compMetaEnv h1_lt).bind (.pure _ _)
  have hgm : StepSpec w 0 s
      (compPromoteReadGMProg (((mkCompParams U V w N, metaBase), b), k))
      s ((b_win, n'), (t_u, t_top)) := by
    dsimp only [compPromoteReadGMProg]
    exact hptrs.bind (hcnts.bind (.pure _ _))
  have htd : StepSpec w 0 s
      (compPromoteReadTDProg ((mkCompParams U V w N, metaBase), (n', (t_u, t_top))))
      s (td t_u, (td t_top, td n')) := by
    dsimp only [compPromoteReadTDProg, td]
    exact (stepSpec_readCompTD henv.compMetaEnv (lt_of_lt_of_le htu_lt htail.ntails_le)).bind <|
      (stepSpec_readCompTD henv.compMetaEnv (lt_of_lt_of_le httop_lt htail.ntails_le)).bind <|
      (stepSpec_readCompTD henv.compMetaEnv (lt_of_lt_of_le hn'_lt htail.ntails_le)).bind
        (.pure _ _)
  have hds : StepSpec w 0 s
      (compPromoteReadDenseProg ((mkCompParams U V w N, metaBase), ((b_win, n'), (t_u, t_top))))
      s (d_u, (d_top, d_last)) := by
    dsimp only [compPromoteReadDenseProg]
    refine htd.bind ?_
    dsimp only [compPromoteCalcDenseProg, d_u, d_top, d_last]
    exact (stepSpec_denseOfCirc fun _ => hcpl.win_inv.td_lt _ htu_lt).bind <|
      (stepSpec_denseOfCirc fun _ => hcpl.win_inv.td_lt _ httop_lt).bind <|
      (stepSpec_denseOfCirc fun _ => hcpl.win_inv.td_lt _ hn'_lt).bind (.pure _ _)
  exact ⟨hgm.state_eq, hgm.result_eq, hds.state_eq, hds.result_eq, hgm.valid, hds.valid⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
