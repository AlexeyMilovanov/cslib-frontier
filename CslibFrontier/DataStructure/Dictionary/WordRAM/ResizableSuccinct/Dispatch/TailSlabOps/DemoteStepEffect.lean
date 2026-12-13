/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.DemoteRead

/-!
# `WindowCoupled` Simulation for One Slab-Demotion Step (`compDemoteStep_effect`)

Proves `WindowCoupled` and `CompOpFrame` preservation for a single step `compDemoteStepGenProg`
against `demoteStepProg`.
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

theorem compDemoteStep_effect {metaBase itemBase U V w N m_cap b k : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hstep : DemoteStepInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b k s_fix)
    (hcpl : WindowCoupled metaBase itemBase U V w N
      ((compGmAt metaBase U w N s.mem 0 - 1) * slabSize N + (slabSize N - k))
      (compGmAt metaBase U w N s.mem 1)
      (((compGmAt metaBase U w N s.mem 0 - 1) * slabSize N + (slabSize N - k)) +
        compGmAt metaBase U w N s.mem 1)
      s_fix s)
    (hm_cap : ((compGmAt metaBase U w N s.mem 0 - 1) * slabSize N + (slabSize N - k)) +
      compGmAt metaBase U w N s.mem 1 ≤ m_cap) :
    let d := (((mkCompParams U V w N, (metaBase, itemBase)), b), k)
    let s' := (Memory.spec 0).clientState s (compDemoteStepGenProg d)
    let s_fix' := (Memory.spec 0).clientState s_fix
      (demoteStepProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, b), k))
    (Memory.spec 0).clientResult s (compDemoteStepGenProg d) = k + 1 ∧
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    WindowCoupled metaBase itemBase U V w N
      ((compGmAt metaBase U w N s'.mem 0 - 1) * slabSize N + (slabSize N - (k + 1)))
      (compGmAt metaBase U w N s'.mem 1)
      (((compGmAt metaBase U w N s'.mem 0 - 1) * slabSize N + (slabSize N - (k + 1))) +
        compGmAt metaBase U w N s'.mem 1)
      s_fix' s' ∧
    ((compGmAt metaBase U w N s'.mem 0 - 1) * slabSize N + (slabSize N - (k + 1))) +
      compGmAt metaBase U w N s'.mem 1 ≤ m_cap := by
  intro d s' s_fix'
  have hwg : 0 < ghostW w := by unfold ghostW; omega
  have hb0 : bucketBits N ≠ 0 := hb_pos.ne'
  have hK_pos : 0 < slabSize N := slabSize_pos N
  have hM_pos : 0 < maxTailItems N := maxTailItems_pos_of_bucketBits_pos hb_pos
  have hmax_eq : max (maxTailItems N) 1 = maxTailItems N := Nat.max_eq_left hM_pos
  obtain ⟨hst_gm, hres_gm, _⟩ := compDemoteStep_read_spec henv hb_pos hstep hcpl.gm_eq
  rcases hstep with ⟨hb, hk_lt, htail_fix, hslab_fix, hrb_fix, hqb_fix, htot_fix⟩
  set gm := compGmAt metaBase U w N s.mem
  have hgm_fix_eq : gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem = gm :=
    hcpl.gm_eq.symm
  have htail : TailBijection N gm (fun b' => gm (gmRIdx b')) (gm 1) :=
    tailBijection_of_gm_eq hcpl.gm_eq htail_fix
  have hslab : SlabBijection N gm (fun b' => gm (gmQIdx b')) (gm 0) :=
    slabBijection_of_gm_eq hcpl.gm_eq hslab_fix
  have hrb : gm (gmRIdx b) = k := by simpa only [gm, hcpl.gm_eq] using hrb_fix
  have hqb : 1 ≤ gm (gmQIdx b) := by simpa only [gm, hcpl.gm_eq] using hqb_fix
  have htot_N : (gm 0 - 1) * slabSize N + (slabSize N - k) + gm 1 ≤ N := by
    simpa only [gm, hcpl.gm_eq] using htot_fix
  set u := (slabSize N - 1) - k
  set g_del := gm (gmSlabTopIdx b) * slabSize N + u
  set g_last := (gm 0 - 1) * slabSize N + u
  set m := ((gm 0 - 1) * slabSize N + (slabSize N - k)) + gm 1
  have hbwin_eq : (gm 0 - 1) * slabSize N + (slabSize N - k) = g_last + 1 := by
    dsimp only [g_last, u]; omega
  have hg_del_lt_b : g_del < g_last + 1 :=
    Nat.lt_succ_of_le (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hslab.top_lt hb (by omega)))) u)
  have hg_del_m : g_del < m := by dsimp only [m]; omega
  have hg_last_m : g_last < m := by dsimp only [m]; omega
  have hg_del_cap : g_del < m_cap := lt_of_lt_of_le hg_del_m hm_cap
  have hg_last_cap : g_last < m_cap := lt_of_lt_of_le hg_last_m hm_cap
  have hr_cap : gm (gmRIdx b) < tailCapPerBucket N := by
    unfold tailCapPerBucket; rw [ite_eq_right hb0, hrb]; omega
  have ht_cap : gm 1 < maxTailItems N := ntails_lt_maxTailItems_of_r_lt hb hr_cap htail
  set qA := quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
  set vA := valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
  have hcpl0 : WindowCoupled metaBase itemBase U V w N (g_last + 1) (gm 1) m s_fix s := by
    simpa only [hbwin_eq] using hcpl
  have hrd : ProgRun s
      (compDemoteReadItemsProg ((mkCompParams U V w N, itemBase), (g_del, g_last)))
      s ((qA g_del, vA g_del), (qA g_last, vA g_last)) := by
    dsimp only [compDemoteReadItemsProg]
    have hq_at {g} (hg : g < m) (hgb : g < g_last + 1) :
        compQuotAt itemBase U V w N m s.mem g = qA g := by
      rw [hcpl0.quot_eq g hg, physByBase_slab _ hgb]
    have hv_at {g} (hg : g < m) (hgb : g < g_last + 1) :
        compValAt itemBase U V w N m s.mem g = vA g := by
      rw [hcpl0.val_eq g hg, physByBase_slab _ hgb]
    exact (hq_at hg_del_m hg_del_lt_b ▸ progRun_readCompQuot hg_del_m s).bind <|
      (hv_at hg_del_m hg_del_lt_b ▸ progRun_readCompVal hg_del_m s).bind <|
      (hq_at hg_last_m (Nat.lt_succ_self _) ▸ progRun_readCompQuot hg_last_m s).bind <|
      (hv_at hg_last_m (Nat.lt_succ_self _) ▸ progRun_readCompVal hg_last_m s).bind <| .pure _ _
  set s₁ := (Memory.spec 0).clientState s
    (winGrowLeftGenProg ((mkCompParams U V w N, metaBase), (g_last, gm 1)))
  obtain ⟨hf_w1, htd_w1, hdt_w1, hlm_w1, hgm_w1, hq_w1, hv_w1, hout_w1⟩ :=
    winGrowLeftGenProg_effect (metaBase := metaBase) (itemBase := itemBase) (U := U) (V := V)
      (w := w) (N := N) (m_items := m) (b_win := g_last) (n_win := gm 1)
      henv.pos_w henv.meta_le_item ht_cap s
  set s₂ := (Memory.spec 0).clientState s₁
    (compAppendTailGMGenProg ((mkCompParams U V w N, metaBase), b))
  obtain ⟨_, hfr2, hgm2⟩ := compAppendTailGMGenProg_effect (metaBase := metaBase)
    (itemBase := itemBase) (U := U) (V := V) (w := w) (N := N) (m_items := m) (b := b)
    henv.pos_w henv.meta_le_item hb_pos hb s₁
    (tailBijection_of_gm_eq hgm_w1 htail) (by rw [hgm_w1]; exact hr_cap)
  rw [hgm_w1] at hgm2
  set s₄ := (Memory.spec 0).clientState s₂
    (writeCompItemGenProg (((mkCompParams U V w N, itemBase), g_del), (qA g_last, vA g_last)))
  set s₆ := (Memory.spec 0).clientState s₄
    (writeCompItemGenProg (((mkCompParams U V w N, itemBase), g_last), (qA g_del, vA g_del)))
  have hstep_run : ProgRun s (compDemoteStepGenProg d) s₆ (k + 1) := by
    dsimp only [d, compDemoteStepGenProg, compDemoteFinishStepProg, compDemoteWinAppendProg,
      compDemoteSwapItemsProg]
    refine ProgRun.bind ⟨hst_gm, hres_gm⟩ ?_; dsimp only
    refine ProgRun.bind hrd ?_; dsimp only
    refine ProgRun.bind (a := ()) ?_ (.pure s₆ (k + 1))
    refine ProgRun.bind (a := ()) ?_ ((ProgRun.unit s₂ _).bind (ProgRun.unit s₄ _))
    exact (ProgRun.unit s _).bind <| (ProgRun.mk rfl rfl).bind (.pure _ _)
  have hst_all : s' = s₆ := hstep_run.state_eq
  have hframe : CompOpFrame metaBase itemBase U V w N m_cap s s' :=
    hst_all.symm ▸ ((compOpFrame_tailWindow hf_w1 hout_w1).trans <|
      (CompOpFrame.of_gmFrame hfr2).trans <|
      (compOpFrame_writeCompItem henv.pos_w hg_del_cap s₂).trans <|
      compOpFrame_writeCompItem henv.pos_w hg_last_cap s₄)
  obtain ⟨_, _, _, hq_ds, hv_ds, hl_ds, hgm_ds⟩ :=
    demoteStepProg_effect (base := 0) (U := U) (V := V) (w := ghostW w) (n_max := N)
      (h_space := epochHashSpace U (ghostW w) N) hwg hb_pos s_fix
      ⟨hb, hk_lt, htail_fix, hslab_fix, hrb_fix, hqb_fix, htot_fix⟩
  obtain ⟨hlm4, hgm4, htd4, hdt4, hq4, hv4⟩ :=
    writeCompItemGenProg_effect henv.pos_w henv.meta_le_item hg_del_m
      (quotAt_lt _ _ _ _ _ _ g_last) (valAt_lt _ _ _ _ _ _ _ g_last) s₂
  obtain ⟨hlm6_step, hgm6_step, htd6_step, hdt6_step, hq6, hv6⟩ :=
    writeCompItemGenProg_effect henv.pos_w henv.meta_le_item hg_last_m
      (quotAt_lt _ _ _ _ _ _ g_del) (valAt_lt _ _ _ _ _ _ _ g_del) s₄
  have hgm6 : compGmAt metaBase U w N s₆.mem = gmAppendTail N gm b :=
    hgm6_step.trans (hgm4.trans hgm2)
  have htd6 : compTDAt metaBase U w N s₆.mem =
      (winGrowLeft (maxTailItems N) g_last (gm 1)
        (compTDAt metaBase U w N s.mem, compDTAt metaBase U w N s.mem)).1 :=
    htd6_step.trans (htd4.trans (hfr2.td_eq.trans htd_w1))
  have hdt6 : compDTAt metaBase U w N s₆.mem =
      (winGrowLeft (maxTailItems N) g_last (gm 1)
        (compTDAt metaBase U w N s.mem, compDTAt metaBase U w N s.mem)).2 :=
    hdt6_step.trans (hdt4.trans (hfr2.dt_eq.trans hdt_w1))
  have hpres := gmAppendTail_preserves_nonTail gm hb hr_cap ht_cap
  have hgm6_1 : compGmAt metaBase U w N s₆.mem 1 = gm 1 + 1 := by rw [hgm6, hpres.2.1]
  have hbwin6_eq : (compGmAt metaBase U w N s₆.mem 0 - 1) * slabSize N +
      (slabSize N - (k + 1)) = g_last := by
    rw [hgm6, hpres.1]; dsimp only [g_last, u]; omega
  have hm6_eq : g_last + (gm 1 + 1) = m := by dsimp only [m]; rw [hbwin_eq]; omega
  have hwspec := winGrowLeft_spec hcpl0.win_inv (by omega : gm 1 + 1 ≤ maxTailItems N)
    (fun i => hmax_eq ▸ hcpl0.td_lt i) (fun i => hmax_eq ▸ hcpl0.dt_lt i)
  have hp_gl := physByBase_winGrowLeft (N := N) (b := g_last) (n := gm 1)
    (td := compTDAt metaBase U w N s.mem) (dt := compDTAt metaBase U w N s.mem)
    hb_pos (by omega)
  have hp_rng := physByBase_range_and_inj hb_pos (by rw [← hbwin_eq]; exact htot_N)
    ht_cap.le hcpl0.win_inv
  have hp_ne_tail {idx : ℕ} (hidx : idx < m) (heq_last : idx ≠ g_last) :
      physByBase N (g_last + 1) (compDTAt metaBase U w N s.mem) idx ≠ N - 1 - gm 1 := by
    rcases hp_rng.1 idx (by dsimp only [m] at hidx; omega) with ⟨_, hp_eq⟩ | ⟨_, _, _⟩ <;> omega
  have hp_ne_del {idx : ℕ} (hidx : idx < m) (heq_del : idx ≠ g_del) :
      physByBase N (g_last + 1) (compDTAt metaBase U w N s.mem) idx ≠ g_del := fun hp_eq =>
    heq_del <| hp_rng.2 idx (by dsimp only [m] at hidx; omega)
      g_del (by omega) (hp_eq.trans (physByBase_slab _ hg_del_lt_b).symm)
  -- The compact array swaps its last slab item into the deleted slot. The fixed array
  -- puts the displaced item at the new tail address. Both fields follow the same permutation.
  let dt := compDTAt metaBase U w N s.mem
  let dt' := (winGrowLeft (maxTailItems N) g_last (gm 1) (compTDAt metaBase U w N s.mem, dt)).2
  have swap_field (compact fixed : ℕ → ℕ) {idx : ℕ} (hidx : idx < m)
      (hold : compact idx = fixed (physByBase N (g_last + 1) dt idx)) :
      Function.update (Function.update compact g_del (fixed g_last)) g_last (fixed g_del) idx =
        Function.update (Function.update fixed g_del (fixed g_last)) (N - 1 - gm 1) (fixed g_del)
          (physByBase N g_last dt' idx) := by
    dsimp only [dt', winGrowLeft]
    rcases eq_or_ne idx g_last with rfl | hlast
    · rw [Function.update_self, hp_gl.1, Function.update_self]
    · rw [Function.update_of_ne hlast, hp_gl.2 idx (by dsimp only [m] at hidx; omega) hlast,
        Function.update_of_ne (hp_ne_tail hidx hlast)]
      rcases eq_or_ne idx g_del with rfl | hdel
      · rw [Function.update_self, physByBase_slab _ hg_del_lt_b, Function.update_self]
      · rw [Function.update_of_ne hdel, Function.update_of_ne (hp_ne_del hidx hdel)]
        exact hold
  refine ⟨hstep_run.result_eq, hframe, ?_, ?_⟩
  · rw [hst_all]
    refine ⟨hgm6.trans (hgm_fix_eq ▸ hgm_ds.symm),
      (hlm6_step.trans (hlm4.trans (hfr2.lm_eq.trans hlm_w1))).trans (hcpl0.lm_eq.trans hl_ds.symm),
      by simpa only [hbwin6_eq, hgm6_1, htd6, hdt6, winGrowLeft] using hwspec.1,
      fun i => by simpa only [htd6, hmax_eq, winGrowLeft] using hwspec.2.1 i,
      fun i => by simpa only [hdt6, hmax_eq, winGrowLeft] using hwspec.2.2 i,
      fun idx hidx => ?_, fun idx hidx => ?_⟩
    · rw [hbwin6_eq, hgm6_1, hm6_eq] at hidx ⊢
      rw [hdt6, hq6, hq4, hq_ds, hgm_fix_eq, hfr2.quot_eq, hq_w1]
      exact swap_field _ qA hidx (hcpl0.quot_eq idx hidx)
    · rw [hbwin6_eq, hgm6_1, hm6_eq] at hidx ⊢
      rw [hdt6, hv6, hv4, hv_ds, hgm_fix_eq, hfr2.val_eq, hv_w1]
      exact swap_field _ vA hidx (hcpl0.val_eq idx hidx)
  · rw [hst_all, hbwin6_eq, hgm6_1, hm6_eq]; exact hm_cap

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
