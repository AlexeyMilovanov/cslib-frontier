/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.PromoteRead

/-!
# `WindowCoupled` Simulation for One Slab-Promotion Step (`compPromoteStep_effect`)

Proves `WindowCoupled` and `CompOpFrame` preservation for a single step `compPromoteStepGenProg`
against `promoteStepProg`.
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

theorem compPromoteStep_effect {metaBase itemBase U V w N m_cap b k : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hstep : PromoteStepInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b k s_fix)
    (hcpl : WindowCoupled metaBase itemBase U V w N
      (compGmAt metaBase U w N s.mem 0 * slabSize N + k)
      (compGmAt metaBase U w N s.mem 1)
      ((compGmAt metaBase U w N s.mem 0 * slabSize N + k) + compGmAt metaBase U w N s.mem 1)
      s_fix s)
    (hm_cap : (compGmAt metaBase U w N s.mem 0 * slabSize N + k) +
      compGmAt metaBase U w N s.mem 1 ≤ m_cap) :
    let d := (((mkCompParams U V w N, (metaBase, itemBase)), b), k)
    let s' := (Memory.spec 0).clientState s (compPromoteStepGenProg d)
    let s_fix' := (Memory.spec 0).clientState s_fix
      (promoteStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, b), k))
    (Memory.spec 0).clientResult s (compPromoteStepGenProg d) = k + 1 ∧
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    WindowCoupled metaBase itemBase U V w N
      (compGmAt metaBase U w N s'.mem 0 * slabSize N + (k + 1))
      (compGmAt metaBase U w N s'.mem 1)
      ((compGmAt metaBase U w N s'.mem 0 * slabSize N + (k + 1)) +
        compGmAt metaBase U w N s'.mem 1)
      s_fix' s' ∧
    (compGmAt metaBase U w N s'.mem 0 * slabSize N + (k + 1)) +
      compGmAt metaBase U w N s'.mem 1 ≤ m_cap := by
  intro d s' s_fix'
  have hwg : 0 < ghostW w := by unfold ghostW; omega
  have hK_pos : 0 < slabSize N := slabSize_pos N
  have hM_pos : 0 < maxTailItems N := maxTailItems_pos_of_bucketBits_pos hb_pos
  have hmax_eq : max (maxTailItems N) 1 = maxTailItems N := Nat.max_eq_left hM_pos
  obtain ⟨hst_gm, hres_gm, hst_ds, hres_ds, _⟩ :=
    compPromoteStep_read_spec henv hb_pos hstep hcpl
  rcases hstep with ⟨hb, hk_lt, htail_fix, hslab_fix, hrb_fix, htot_fix⟩
  set gm := compGmAt metaBase U w N s.mem
  set td := compTDAt metaBase U w N s.mem
  set u := (slabSize N - 1) - k
  set r_top := slabSize N + u
  set b_win := gm 0 * slabSize N + k
  set n' := gm 1 - 1
  set t_u := gm (gmTailPtrIdx N b u)
  set t_top := gm (gmTailPtrIdx N b r_top)
  set d_u := denseOfCirc (maxTailItems N) b_win (td t_u)
  set d_top := denseOfCirc (maxTailItems N) b_win (td t_top)
  set d_last := denseOfCirc (maxTailItems N) b_win (td n')
  have hgm_fix_eq : gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem = gm :=
    hcpl.gm_eq.symm
  have htail : TailBijection N gm (fun b' => gm (gmRIdx b')) (gm 1) :=
    tailBijection_of_gm_eq hcpl.gm_eq htail_fix
  have hrb : gm (gmRIdx b) = 2 * slabSize N - k := by simpa only [gm, hcpl.gm_eq] using hrb_fix
  have htot_N : b_win + gm 1 ≤ N := by simpa only [b_win, gm, hcpl.gm_eq] using htot_fix
  have hr_le_nt : gm (gmRIdx b) ≤ gm 1 := r_le_ntails_of_tailBijection htail hb
  have hn1_eq : n' + 1 = gm 1 := by dsimp only [n']; omega
  have hr_top_eq : r_top = gm (gmRIdx b) - 1 := by dsimp only [r_top, u]; omega
  have htu_lt : t_u < n' + 1 := by rw [hn1_eq]; exact htail.ptr_lt b hb u (by dsimp only [u]; omega)
  have httop_lt : t_top < n' + 1 := by
    rw [hn1_eq]; exact htail.ptr_lt b hb r_top (by dsimp only [r_top, u]; omega)
  have hM_le : n' + 1 ≤ maxTailItems N := by rw [hn1_eq]; exact htail.ntails_le
  have hcpl0 : WindowCoupled metaBase itemBase U V w N b_win (n' + 1) (b_win + (n' + 1))
      s_fix s := by simpa only [hn1_eq] using hcpl
  have hp_u := physByBase_tail_denseOfCirc hb_pos hcpl0.win_inv htu_lt
  have hp_top := physByBase_tail_denseOfCirc hb_pos hcpl0.win_inv httop_lt
  have hp_last := physByBase_tail_denseOfCirc hb_pos hcpl0.win_inv (Nat.lt_succ_self n')
  set qA := quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
  set vA := valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
  set g_u := N - 1 - t_u
  set g_top := N - 1 - t_top
  set g_last := N - 1 - n'
  have hqu_eq : compQuotAt itemBase U V w N (b_win + (n' + 1)) s.mem d_u = qA g_u := by
    rw [hcpl0.quot_eq d_u hp_u.2.1, hp_u.2.2]
  have hvu_eq : compValAt itemBase U V w N (b_win + (n' + 1)) s.mem d_u = vA g_u := by
    rw [hcpl0.val_eq d_u hp_u.2.1, hp_u.2.2]
  have hm_cap0 : b_win + (n' + 1) ≤ m_cap := by rw [hn1_eq]; exact hm_cap
  have htot_N0 : b_win + (n' + 1) ≤ N := by rw [hn1_eq]; exact htot_N
  set s₁ := (Memory.spec 0).clientState s
    (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (d_top, d_u)))
  set s₂ := (Memory.spec 0).clientState s₁
    (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (d_last, d_top)))
  set s₃ := (Memory.spec 0).clientState s₂
    (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (b_win, d_last)))
  set s₄ := (Memory.spec 0).clientState s₃
    (winShrinkLeftGenProg ((mkCompParams U V w N, metaBase), (b_win, n')))
  set s₆ := (Memory.spec 0).clientState s₄
    (writeCompItemGenProg (((mkCompParams U V w N, itemBase), b_win), (qA g_u, vA g_u)))
  set s₇ := (Memory.spec 0).clientState s₆
    (gmRemoveTailOnlyProg ((mkGmParams w N (offCompGM U w N), metaBase), b))
  have hmv : ProgRun s
      (compPromoteMoveItemsProg (((mkCompParams U V w N, itemBase), b_win),
        (d_u, (d_top, d_last)))) s₃ (qA g_u, vA g_u) := by
    dsimp only [compPromoteMoveItemsProg]
    exact (hqu_eq ▸ progRun_readCompQuot hp_u.2.1 s).bind <|
      (hvu_eq ▸ progRun_readCompVal hp_u.2.1 s).bind <|
      (ProgRun.unit s _).bind <| (ProgRun.unit s₁ _).bind <| (ProgRun.unit s₂ _).bind (.pure _ _)
  have hstep_run : ProgRun s (compPromoteStepGenProg d) s₇ (k + 1) := by
    dsimp only [d, compPromoteStepGenProg, compPromoteFinishStepProg, cpToGmParams_mk]
    exact (ProgRun.mk hst_gm hres_gm).bind <| (ProgRun.mk hst_ds hres_ds).bind <|
      hmv.bind <| ((ProgRun.unit s₃ _).bind <| (ProgRun.unit s₄ _).bind (ProgRun.unit s₆ _)).bind
        (.pure _ _)
  have hst_all : s' = s₇ := hstep_run.state_eq
  obtain ⟨hfr1, hcpl1, hg_f1, hl_f1, hq_f1, hv_f1, htd1_eq, hdt1_eq⟩ :=
    windowCoupled_copyCompItem_step henv.pos_w henv.meta_le_item hb_pos htot_N0 hM_le hm_cap0
      hcpl0 hp_top.2.1 hp_u.2.1 hp_top.2.2 hp_u.2.2
  obtain ⟨hfr2, hcpl2, hg_f2, hl_f2, hq_f2, hv_f2, htd2_step, _⟩ :=
    windowCoupled_copyCompItem_step henv.pos_w henv.meta_le_item hb_pos htot_N0 hM_le hm_cap0
      hcpl1 hp_last.2.1 hp_top.2.1 (hdt1_eq.symm ▸ hp_last.2.2) (hdt1_eq.symm ▸ hp_top.2.2)
  set sf₃ := (Memory.spec 0).clientState
    ((Memory.spec 0).clientState _
      (writeQuotProg U (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, b_win), qA g_u)))
    (writeValProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, b_win), vA g_u))
  obtain ⟨hg_f3, hl_f3, hq_f3, hv_f3⟩ := writeQuotValProg_effect hwg (by omega : b_win < N)
    (quotAt_lt _ _ _ _ _ _ _) (valAt_lt _ _ _ _ _ _ _ _) _
  have hcpl6 : WindowCoupled metaBase itemBase U V w N (b_win + 1) n' ((b_win + 1) + n')
      sf₃ s₆ := by
    have h := windowCoupled_shrinkLeft_write henv.pos_w henv.meta_le_item hb_pos
      htot_N0 hM_le hcpl2 (quotAt_lt _ _ _ _ _ _ g_u) (valAt_lt _ _ _ _ _ _ _ g_u)
      hg_f3 hl_f3 hq_f3 hv_f3
    dsimp only [s₆] at h ⊢
    rw [clientState_writeCompItemGenProg]
    rwa [htd2_step.trans htd1_eq] at h
  have hgm6_eq : compGmAt metaBase U w N s₆.mem = gm :=
    hcpl6.gm_eq.trans ((hg_f3.trans (hg_f2.trans hg_f1)).trans hgm_fix_eq)
  obtain ⟨hfr7_gm, hgm7⟩ := gmRemoveTailOnlyProg_effect (off := offCompGM U w N)
    (base := metaBase) henv.pos_w hb_pos hb s₆
    (tailBijection_of_gm_eq hgm6_eq htail) (by rw [gmSliceAt_comp_eq, hgm6_eq]; omega)
  have hfr7 := compGmFrame_of_gmSliceFrame (itemBase := itemBase) (V := V)
    (m_items := (b_win + 1) + n') hfr7_gm henv.pos_w henv.meta_le_item
  rw [gmSliceAt_comp_eq, gmSliceAt_comp_eq, hgm6_eq] at hgm7
  obtain ⟨_, _, _, htd3_step, hdt3_step⟩ := copyCompItem_meta_frame henv.pos_w henv.meta_le_item
    b_win d_last s₂
  obtain ⟨hf_w4, _, _, _, _, _, _, hout_w4⟩ :=
    winShrinkLeftGenProg_effect (metaBase := metaBase) (itemBase := itemBase) (U := U) (V := V)
      (w := w) (N := N) (m_items := m_cap) (b_win := b_win) (n_win := n')
      henv.pos_w henv.meta_le_item (by omega) s₃
      (by rw [hdt3_step, ← hmax_eq]; exact hcpl2.dt_lt _)
      (by rw [htd3_step, ← hmax_eq]; exact hcpl2.td_lt _)
  have hframe : CompOpFrame metaBase itemBase U V w N m_cap s s' :=
    hst_all.symm ▸ (hfr1.trans <| hfr2.trans <|
      (compOpFrame_copyCompItem henv.pos_w (by omega)
        (lt_of_lt_of_le hp_last.2.1 hm_cap0) s₂).trans <|
      (compOpFrame_tailWindow hf_w4 hout_w4).trans <|
      (compOpFrame_writeCompItem henv.pos_w (by omega) s₄).trans <|
      CompOpFrame.of_gmFrame hfr7)
  obtain ⟨_, _, _, hq_ps, hv_ps, hl_ps, hgm_ps⟩ :=
    promoteStepProg_effect (base := 0) (U := U) (V := V) (w := ghostW w) (n_max := N)
      (h_space := epochHashSpace U (ghostW w) N) hwg hb_pos s_fix
      ⟨hb, hk_lt, htail_fix, hslab_fix, hrb_fix, htot_fix⟩
  have hpres := gmRemoveTail_preserves_nonTail hb (by omega : 1 ≤ gm (gmRIdx b)) htail
  have hgm7_1 : compGmAt metaBase U w N s₇.mem 1 = n' := by rw [hgm7, hpres.2.1]
  have hbwin1_eq : compGmAt metaBase U w N s₇.mem 0 * slabSize N + (k + 1) = b_win + 1 := by
    rw [hgm7, hpres.1]; dsimp only [b_win]; omega
  refine ⟨hstep_run.result_eq, hframe, ?_, ?_⟩
  · rw [hst_all, hbwin1_eq, hgm7_1]
    exact windowCoupled_of_gm_update hcpl6 hfr7
      (hgm7.trans (hgm_fix_eq ▸ hgm_ps.symm))
      (hl_ps.trans (hl_f3.trans (hl_f2.trans hl_f1)).symm)
      (by rw [hq_ps, hgm_fix_eq, ← hr_top_eq, hq_f3, hq_f2, hq_f1])
      (by rw [hv_ps, hgm_fix_eq, ← hr_top_eq, hv_f3, hv_f2, hv_f1])
  · simp only [hst_all, hbwin1_eq, hgm7_1]; omega

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
