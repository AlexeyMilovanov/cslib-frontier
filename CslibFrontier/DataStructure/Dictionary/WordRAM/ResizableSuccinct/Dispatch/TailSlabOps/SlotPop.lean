/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.WindowHelpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.TailRemove
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.DemoteSlab
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Amortized `O(1)` Compacted Slot Pop (`compPopBackSlotGenProg`)

Implements and certifies `compPopBackSlotGenProg`, removing the last logical slot
`bCount N gm b - 1` of non-empty bucket `b` and demoting the top full slab into `K` tail items when
`r_b - 1 = 0 ∧ 0 < q_b`, with `O(1)` amortized `memoryCost` against `98 * slotPotential N gm`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compPopBackSlotGenProg`,
  `CompPopBackSlotPre`: compacted bucket-pop operation and its parameter-free realization
  precondition.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compPopBackSlotGenProg_effect`,
  `realizesBounded_compPopBackSlotGen`, `validProg_compPopBackSlotGen`: `FixedCoupled` equivalence
  to `popBackSlotProg`, `O(1)` amortized cost bound, `RealizesBounded .exact` certificate, and
  `ValidProg` admissibility.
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

attribute [local simp] Realization.memoryCost_bind'
attribute [local irreducible] ValidProg
attribute [local valid_prog] validProg_pure validProg_bind validProg_ite
attribute [local wram_arith] ghostW

private def compPopBackSingleGenProg : CompParams × ℕ → Memory.Prog Unit
  | (cp, metaBase) => do
    let c ← readCompGMGenProg ((cp, metaBase), 0)
    writeCompGMGenProg (((cp, metaBase), 0), c - 1)

private def compPopBackFinishProg :
    ((CompParams × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | (((cp, (metaBase, itemBase)), b), (r_b_new, q_b)) =>
    if r_b_new = 0 then
      if 0 < q_b then
        compDemoteSlabGenProg ((cp, (metaBase, itemBase)), b)
      else
        pure ()
    else
      pure ()

private def compPopBackMultiGenProg : (CompParams × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((cp, (metaBase, itemBase)), b) => do
    compRemoveLastTailItemGenProg ((cp, (metaBase, itemBase)), b)
    let q_idx := 4 + (b + b + b)
    let r_b_new ← readCompGMGenProg ((cp, metaBase), q_idx + 1)
    let q_b ← readCompGMGenProg ((cp, metaBase), q_idx)
    compPopBackFinishProg (((cp, (metaBase, itemBase)), b), (r_b_new, q_b))

/-- Remove the last logical slot `bCount N gm b - 1` of non-empty bucket `b` in compacted layout
`(metaBase, itemBase)`, demoting the top full slab into `K = slabSize N` tail items when
`r_b - 1 = 0 ∧ 0 < q_b` (`¬ReadsWidth`). -/
def compPopBackSlotGenProg : (CompParams × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((cp, (metaBase, itemBase)), b) =>
    if cpBucketBits cp = 0 then
      compPopBackSingleGenProg (cp, metaBase)
    else
      compPopBackMultiGenProg ((cp, (metaBase, itemBase)), b)

/-- Precondition for `compPopBackSlotGenProg`. -/
@[expose] def CompPopBackSlotPre (w : ℕ) : (CompParams × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((cp, (metaBase, itemBase)), b), s =>
    ∃ U V N m_cap s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      b < numBuckets N ∧
      1 ≤ bCount N (compGmAt metaBase U w N s.mem) b ∧
      totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap

/-- `compPopBackSlotGenProg` maintains `FixedCoupled` with `popBackSlotProg`, preserves outside
memory via `CompOpFrame`, and satisfies the `O(1)` amortized `memoryCost` bound against
`98 * slotPotential N gm`. -/
theorem compPopBackSlotGenProg_effect {metaBase itemBase U V w N m_cap b : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N)
    (hbc : 1 ≤ bCount N (compGmAt metaBase U w N s.mem) b)
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap) :
    let d := ((mkCompParams U V w N, (metaBase, itemBase)), b)
    let s' := (Memory.spec 0).clientState s (compPopBackSlotGenProg d)
    let s_fix' := (Memory.spec 0).clientState s_fix
      (popBackSlotProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' ∧
    memoryCost (compPopBackSlotGenProg d) s +
      98 * slotPotential N (compGmAt metaBase U w N s'.mem) ≤
      98 * slotPotential N (compGmAt metaBase U w N s.mem) + 242 := by
  intro d s' s_fix'
  have hwg : 0 < ghostW w := by wram_omega
  set gm₀ := compGmAt metaBase U w N s.mem
  have hslot_fix : SlotStoreInv N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      s_fix.mem) := slotStoreInv_of_gm_eq hcpl.gm_eq.symm hslot
  by_cases hb0 : bucketBits N = 0
  · obtain rfl : b = 0 := Nat.lt_one_iff.mp (by simpa [numBuckets, hb0] using hb)
    unfold bCount at hbc; simp only [hb0, ↓reduceIte] at hbc
    have hgm0_le : gm₀ 0 ≤ N := hslot.single_valid hb0
    have h0_lt : 0 < globalMetaLen N := by wram_omega
    have hc_pow : gm₀ 0 - 1 < 2 ^ globalPtrBits N :=
      lt_two_pow_globalPtrBits_of_le_n_max (by omega)
    have hs'_eq : s' = (Memory.spec 0).clientState s
        (writeCompGMGenProg (((mkCompParams U V w N, metaBase), 0), gm₀ 0 - 1)) := by
      dsimp only [s', d, compPopBackSlotGenProg, compPopBackSingleGenProg]
      simp only [cpBucketBits_mk, hb0, ↓reduceIte]
      rw [StateTransitionSpec.clientState_bind, clientResult_readCompGMGenProg h0_lt,
        clientState_readCompGMGenProg]
    have hs_fix'_eq : s_fix' = (Memory.spec 0).clientState s_fix
        (writeGMProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, 0), gm₀ 0 - 1)) := by
      dsimp only [s_fix', popBackSlotProg, popBackSlotGenProg]
      simp only [p_bucketBits_mk, hb0, ↓reduceIte, readGMGenProg_mk, writeGMGenProg_mk]
      rw [StateTransitionSpec.clientState_bind, clientState_readGMProg,
        clientResult_readGMProg s_fix h0_lt, congrFun hcpl.gm_eq.symm 0]
    have het0 : epochTotalSlots N (compGmAt metaBase U w N s.mem) = gm₀ 0 := ite_eq_left hb0
    obtain ⟨hfr1, hcpl'⟩ := fixedCoupled_singleBucket_writeGM (m_cap := m_cap) henv.pos_w
      henv.meta_le_item hb0 hc_pow hcpl.gm_eq hcpl.lm_eq hcpl.td_lt hcpl.dt_lt
      (fun idx hidx => (compQuotAt_of_lt (n₂ := gm₀ 0) s.mem hidx (by omega)).trans <| by
        simpa only [het0, physByBase, hb0, ↓reduceIte] using hcpl.quot_eq idx (by rw [het0]; omega))
      (fun idx hidx => (compValAt_of_lt (n₂ := gm₀ 0) s.mem hidx (by omega)).trans <| by
        simpa only [het0, physByBase, hb0, ↓reduceIte] using hcpl.val_eq idx (by rw [het0]; omega))
    exact ⟨hs'_eq.symm ▸ hfr1, hs'_eq.symm ▸ hs_fix'_eq.symm ▸ hcpl', by
      simp [d, compPopBackSlotGenProg, compPopBackSingleGenProg, hb0, slotPotential]⟩
  · have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hb0
    have hr_pos : 1 ≤ gm₀ (gmRIdx b) := pos_gmRIdx_of_pos_bCount hb_pos hslot hb hbc
    obtain ⟨hfr1, hcpl1, hgm1_eq⟩ :=
      compRemoveLastTailItem_effect henv hb_pos hcpl hslot hb hr_pos hm_cap
    set s₁ := (Memory.spec 0).clientState s (compRemoveLastTailItemGenProg d)
    set s_fix₁ := (Memory.spec 0).clientState s_fix
      (removeLastTailItemProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b))
    obtain ⟨_, _, hr1, _, hq1, _⟩ :=
      gmRemoveTail_preserves_nonTail hb hr_pos (hslot.multi_tail hb_pos)
    have hq_idx_lt : gmQIdx b < globalMetaLen N := gmQIdx_lt hb_pos hb
    have hr_idx_lt : gmRIdx b < globalMetaLen N := gmRIdx_lt hb_pos hb
    have hq_eq : 4 + (b + b + b) = gmQIdx b := by wram_omega
    have hr_eq : gmQIdx b + 1 = gmRIdx b := rfl
    have hrb1_s : compGmAt metaBase U w N s₁.mem (gmRIdx b) = gm₀ (gmRIdx b) - 1 := by
      rw [hgm1_eq, hr1]
    have hqb1_s : compGmAt metaBase U w N s₁.mem (gmQIdx b) = gm₀ (gmQIdx b) := by
      rw [hgm1_eq, hq1 b hb]
    have hrb1_f : gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₁.mem (gmRIdx b) =
        gm₀ (gmRIdx b) - 1 := by rw [← hcpl1.gm_eq, hrb1_s]
    have hqb1_f : gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₁.mem (gmQIdx b) =
        gm₀ (gmQIdx b) := by rw [← hcpl1.gm_eq, hqb1_s]
    let finish := compPopBackFinishProg (d, (gm₀ (gmRIdx b) - 1, gm₀ (gmQIdx b)))
    have hstate : s' = (Memory.spec 0).clientState s₁ finish := by
      dsimp only [s', d, finish, compPopBackSlotGenProg, compPopBackMultiGenProg]
      simp only [cpBucketBits_mk, hb0, ↓reduceIte, hq_eq, hr_eq]
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        clientResult_readCompGMGenProg hr_idx_lt, clientState_readCompGMGenProg,
        StateTransitionSpec.clientState_bind, clientResult_readCompGMGenProg hq_idx_lt,
        clientState_readCompGMGenProg, hrb1_s, hqb1_s]
    have hstateFix := (popBackSlotProg_execution s_fix s_fix₁ hb0 rfl _ _
      ((readGM_r_result hb_pos hb s_fix₁).trans hrb1_f)
      ((readGM_q_result hb_pos hb s_fix₁).trans hqb1_f)).1
    have hcost : memoryCost (compPopBackSlotGenProg d) s = 76 + memoryCost finish s₁ := by
      prog_cost [d, finish, s₁, compPopBackSlotGenProg, compPopBackMultiGenProg, cpBucketBits_mk,
        hb0, hq_eq, hr_eq, memoryCost_compRemoveLastTailItemGenProg, memoryCost_readCompGMGenProg,
        clientResult_readCompGMGenProg hr_idx_lt, clientState_readCompGMGenProg,
        clientResult_readCompGMGenProg hq_idx_lt, hrb1_s, hqb1_s]
    -- The ghost run accounts for the potential in both branches. Only the
    -- compacted program's frame, coupling, and charge depend on demotion.
    suffices hrun : CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
        FixedCoupled metaBase itemBase U V w N s_fix' s' ∧
        memoryCost (compPopBackSlotGenProg d) s ≤
          58 * popBackWork (slabSize N) (gm₀ (gmQIdx b)) (gm₀ (gmRIdx b)) + 144 by
      obtain ⟨hframe, hcpl', hcharge⟩ := hrun
      have hpotential := (popBackSlotProg_effect_multi hwg hb_pos s_fix hslot_fix hb
        (hcpl.gm_eq ▸ hbc) s_fix' rfl).2
      rw [← hcpl.gm_eq, ← hcpl'.gm_eq] at hpotential
      exact ⟨hframe, hcpl', by dsimp only [gm₀] at hcharge ⊢; omega⟩
    by_cases hdem : gm₀ (gmRIdx b) - 1 = 0 ∧ 0 < gm₀ (gmQIdx b)
    · obtain ⟨hr0, hq_pos⟩ := hdem
      have hs'_eq : s' = (Memory.spec 0).clientState s₁ (compDemoteSlabGenProg d) := by
        simpa only [finish, d, compPopBackFinishProg, hr0, hq_pos, ↓reduceIte] using hstate
      have hs_fix'_eq : s_fix' = (Memory.spec 0).clientState s_fix₁
          (demoteSlabProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b)) :=
        hstateFix.trans (ite_eq_left ⟨hr0, hq_pos⟩)
      obtain ⟨_, _, hcount, hdemote⟩ := removeTail_slab_spec hb_pos hslot hb hr_pos hgm1_eq
        hcpl1.gm_eq
      have hpre_dem := hdemote (hrb1_s.trans hr0) (hqb1_s ▸ hq_pos)
      have hm_cap1 := Nat.le_of_succ_le (hcount.le.trans hm_cap)
      obtain ⟨hfr2, hcpl2, hcost2⟩ :=
        compDemoteSlab_effect (henv.of_mem_eq (s' := s₁) (by rw [hfr1.frontier_eq]))
          hb_pos hpre_dem hcpl1 hm_cap1
      have hcost_tot : memoryCost (compPopBackSlotGenProg d) s ≤ 76 + (58 * slabSize N + 68) := by
        rw [hcost]
        simpa only [finish, d, s₁, compPopBackFinishProg, hr0, hq_pos, ↓reduceIte] using
          Nat.add_le_add_left hcost2 76
      have hr1_eq : gm₀ (gmRIdx b) = 1 := by omega
      refine ⟨hs'_eq ▸ hfr1.trans hfr2, hs'_eq ▸ hs_fix'_eq ▸ hcpl2, ?_⟩
      rw [popBackWork, ite_eq_left ⟨hr1_eq, hq_pos⟩]; omega
    · have hndem1 : ¬ (gm₀ (gmRIdx b) = 1 ∧ 0 < gm₀ (gmQIdx b)) :=
        fun ⟨h1, h2⟩ => hdem ⟨by omega, h2⟩
      have hs'_eq : s' = s₁ := by
        rw [hstate]
        dsimp only [finish, d, compPopBackFinishProg]
        rw [← ite_and, ite_eq_right hdem, StateTransitionSpec.clientState_pure]
      have hs_fix'_eq : s_fix' = s_fix₁ := hstateFix.trans (ite_eq_right hdem)
      have hcost_tot : memoryCost (compPopBackSlotGenProg d) s = 76 := by
        simp only [hcost, finish, d, compPopBackFinishProg, ← ite_and, ite_eq_right hdem,
          memoryCost_pure, Nat.add_zero]
      refine ⟨hs'_eq ▸ hfr1, hs'_eq ▸ hs_fix'_eq ▸ hcpl1, ?_⟩
      simp [hcost_tot, popBackWork, hndem1]

private def CompPopBackFinishPre (w : ℕ) :
    ((CompParams × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | (((cp, (metaBase, itemBase)), b), (r_b_new, q_b)), s =>
    CompMetaEnv w cp metaBase s ∧
    (r_b_new = 0 → 0 < q_b → CompDemoteSlabPre w ((cp, (metaBase, itemBase)), b) s)

private theorem realizesBounded_compPopBackFinish :
    RealizesBounded .exact compPopBackFinishProg
      (WordEncoding.encode (α := ((CompParams × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      CompPopBackFinishPre (fun _ _ => 0) := by
  realize [realizesBounded_compDemoteSlabGen]
  rcases d with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, ⟨r_b_new, q_b⟩⟩
  dsimp only at *
  exact h.2 ‹r_b_new = 0› ‹0 < q_b›

private theorem realizesBounded_compPopBackMultiGen :
    RealizesBounded .exact compPopBackMultiGenProg
      (WordEncoding.encode (α := (CompParams × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      CompRemoveLastTailPre (fun _ _ => 0) := by
  realize [realizesBounded_compRemoveLastTailItemGen, realizesBounded_readCompGMGen,
    realizesBounded_compPopBackFinish]
  all_goals (
    rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
    dsimp only at *
    obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos, hm_cap⟩ := h
    have hr_lt := gmRIdx_lt hb_pos hb
    have hq_lt := gmQIdx_lt hb_pos hb
    have hq_eq : 4 + (b + b + b) = gmQIdx b := by wram_omega
    have hr_eq : gmQIdx b + 1 = gmRIdx b := rfl
    obtain ⟨hfr1, hcpl1, hgm1⟩ :=
      compRemoveLastTailItem_effect henv hb_pos hcpl hslot hb hr_pos hm_cap
    have henv1 := henv.of_mem_eq (s' := (Memory.spec 0).clientState s
      (compRemoveLastTailItemGenProg ((mkCompParams U V w N, (metaBase, itemBase)), b)))
      (by rw [hfr1.frontier_eq]))
  · exact ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos, hm_cap⟩
  all_goals try
    exact fits_of_le_globalMetaLen_comp hb_pos henv.pos_w henv.le_U henv.lt_pow_U
      (by wram_omega)
  · exact ⟨henv1.compMetaEnv, by simpa only [cpN_mk, hq_eq, hr_eq] using hr_lt⟩
  · exact ⟨(henv.of_mem_eq (by rw [clientState_readCompGMGenProg, hfr1.frontier_eq])).compMetaEnv,
      by simpa only [cpN_mk, hq_eq] using hq_lt⟩
  · simp only [hq_eq, hr_eq]
    rw [clientResult_readCompGMGenProg hr_lt, clientState_readCompGMGenProg,
      clientResult_readCompGMGenProg hq_lt, clientState_readCompGMGenProg]
    refine ⟨henv1.compMetaEnv, fun hr0 hq => ?_⟩
    obtain ⟨_, _, hcount, hdemote⟩ := removeTail_slab_spec hb_pos hslot hb hr_pos hgm1 hcpl1.gm_eq
    have hcap := Nat.le_of_succ_le (hcount.le.trans hm_cap)
    have hpre := hdemote hr0 hq
    exact ⟨U, V, N, m_cap, _, rfl, henv1, hb_pos, hpre, hcpl1, hcap⟩

private def CompPopBackSinglePre (w : ℕ) : CompParams × ℕ → Memory.State → Prop
  | (cp, metaBase), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      1 ≤ compGmAt metaBase U w N s.mem 0

private theorem realizesBounded_compPopBackSingleGen :
    RealizesBounded .exact compPopBackSingleGenProg
      (WordEncoding.encode (α := CompParams × ℕ)) (WordEncoding.encode (α := Unit))
      CompPopBackSinglePre (fun _ _ => 0) := by
  realize [realizesBounded_readCompGMGen, realizesBounded_writeCompGMGen]
  all_goals (
    rcases d with ⟨cp, metaBase⟩
    dsimp only at *
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hc_pos⟩ := h
    have h0_lt : 0 < globalMetaLen N := by wram_omega)
  · exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, by simp only [cpN_mk]; exact h0_lt⟩
  · rw [clientResult_readCompGMGenProg h0_lt]; exact hc_pos
  · rw [clientState_readCompGMGenProg]
    exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, by simp only [cpN_mk]; exact h0_lt⟩

theorem realizesBounded_compPopBackSlotGen :
    RealizesBounded .exact compPopBackSlotGenProg
      (WordEncoding.encode (α := (CompParams × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      CompPopBackSlotPre (fun _ _ => 0) := by
  realize [realizesBounded_compPopBackSingleGen, realizesBounded_compPopBackMultiGen]
  all_goals (
    rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
    dsimp only at *
    obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hcpl, hslot, hb, hbc, hm_cap⟩ := h)
  · rw [cpBucketBits_mk] at hc
    obtain rfl : b = 0 := Nat.lt_one_iff.mp (by simpa [numBuckets, hc] using hb)
    unfold bCount at hbc; simp only [hc, ↓reduceIte] at hbc
    exact ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V,
      rfl, henv.meta_le_frontier, hbc⟩
  · rw [cpBucketBits_mk] at hc
    have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hc
    exact ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb,
      pos_gmRIdx_of_pos_bCount hb_pos hslot hb hbc, hm_cap⟩

theorem validProg_compPopBackSlotGen {w : ℕ} {d : (CompParams × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompPopBackSlotPre w d s) :
    ValidProg w 0 s (compPopBackSlotGenProg d) := by
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
  obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hcpl, hslot, hb, hbc, hm_cap⟩ := h
  have h0_lt : 0 < globalMetaLen N := by wram_omega
  dsimp only [compPopBackSlotGenProg, compPopBackSingleGenProg, compPopBackMultiGenProg,
    compPopBackFinishProg]
  simp only [cpBucketBits_mk]
  apply validProg_ite
  · intro _
    valid_prog [validProg_readCompGMGen (d := ((mkCompParams U V w N, metaBase), 0))
        ⟨henv.compMetaEnv, h0_lt⟩] with [clientState_readCompGMGenProg]
    exact validProg_writeCompGMGen ⟨henv.compMetaEnv, h0_lt⟩
  · intro hb0
    have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hb0
    have hr_pos := pos_gmRIdx_of_pos_bCount hb_pos hslot hb hbc
    obtain ⟨hfr1, hcpl1, hgm1⟩ :=
      compRemoveLastTailItem_effect henv hb_pos hcpl hslot hb hr_pos hm_cap
    refine validProg_bind
      (validProg_compRemoveLastTailItemGen
        ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos, hm_cap⟩)
      ?_
    set s₁ := (Memory.spec 0).clientState s
      (compRemoveLastTailItemGenProg ((mkCompParams U V w N, (metaBase, itemBase)), b))
    have henv1 := henv.of_mem_eq (s' := s₁) (by rw [hfr1.frontier_eq])
    have hq_lt := gmQIdx_lt hb_pos hb
    have hr_lt := gmRIdx_lt hb_pos hb
    have hqr : 4 + (b + b + b) + 1 = gmRIdx b ∧ 4 + (b + b + b) = gmQIdx b := by wram_omega
    have rd {i : ℕ} (hi : i < globalMetaLen N) :=
      validProg_readCompGMGen (d := ((mkCompParams U V w N, metaBase), i)) ⟨henv1.compMetaEnv, hi⟩
    rw [hqr.1, hqr.2]
    valid_prog [rd hr_lt, rd hq_lt]
      with [clientState_readCompGMGenProg,
        clientResult_readCompGMGenProg hr_lt, clientResult_readCompGMGenProg hq_lt]
    rename_i hr0_eq hq_pos_eq
    obtain ⟨_, _, hcount, hdemote⟩ :=
      removeTail_slab_spec hb_pos hslot hb hr_pos hgm1 hcpl1.gm_eq
    exact validProg_compDemoteSlabGen ⟨U, V, N, m_cap, _, rfl, henv1, hb_pos,
      hdemote hr0_eq hq_pos_eq, hcpl1, Nat.le_of_succ_le (hcount.le.trans hm_cap)⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

end
