/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Invariants

import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.HandlePool

/-!
# Graph-Adjacency Unlinking and Handle Recycling for Dynamic EDCS

This module defines the `Basis.standard` Word-RAM graph-edge unlinking and handle-recycling
subroutine (`unlinkAndFreeGCode`) and proves its execution, invariant-preservation, potential
monotonicity, and memory-frame certificate (`exec_unlinkAndFreeGCode`).

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.unlinkAndFreeGCode`: unlink handle `rH` from both
  `G`-adjacency doubly-linked lists, decrement `numG`, and push `rH` onto `freeStack` (`≤ 105`
  steps).

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_unlinkAndFreeGCode`: execution, invariant,
  semantic update (`memHandleEdge`, `memGraph`, `memMatching`), maintenance-potential monotonicity,
  and memory-frame certificate for `unlinkAndFreeGCode`.

## Implementation notes

The proof privately imports the shared edge-operation frame infrastructure (`EdgeFrameRegions`,
`EdgeOpPreserved`, `exec_storeEdgeArr_step`, `edcs_dl_addrs_ok`) from `EDCS.Core.HandlePool`,
factors the raw Word-RAM trace and list-erasure preservation into private helpers
(`exec_dlUnlink_edcs`, `pool_list_erase_preserve`, `exec_unlinkAndFreeG_raw`), and assembles
`PoolInv`, `SubgraphInv`, `MatchInv`, and potential monotonicity inline in
`exec_unlinkAndFreeGCode`.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM

local macro "edcs_addr" : tactic =>
  `(tactic| (
    dsimp only [sNL, sNR, sMaxE, sBeta, sBetaScan, sGamma, sPhasesK, sEpochR,
      sBump, sFreeTop, sNumG, sNumH, sActLCnt, sActRCnt, sOvLLen, sOvRLen,
      sScLLen, sScRLen, sMatchCard, sEpochRem, sEpochTau,
      pUEnd, pVEnd, pAlive, pInH, pPrevL, pNextL, pPrevR, pNextR,
      pPosHL, pPosHR, pInM, pPosM, pMatchEdges, pFreeStack,
      pHeadL, pDegHL, pScanDegL, pActL, pActLPos, pMatchL, pOvStackL, pInOvL, pScStackL, pInScL,
      pHeadR, pDegHR, pScanDegR, pActR, pActRPos, pMatchR, pOvStackR, pInOvR, pScStackR, pInScR,
      pAdjHL, pAdjHR, pHK,
      aUEnd, aVEnd, aAlive, aInH, aPrevL, aNextL, aPrevR, aNextR,
      aPosHL, aPosHR, aInM, aPosM, aMatchEdges, aFreeStack,
      aHeadL, aDegHL, aScanDegL, aActL, aActLPos, aMatchL, aOvStackL, aInOvL, aScStackL, aInScL,
      aHeadR, aDegHR, aScanDegR, aActR, aActRPos, aMatchR, aOvStackR, aInOvR, aScStackR, aInScR,
      aAdjHL, aAdjHR, aHK, aRightBase, aLeftBase, Params.space, Params.wordBound]
    omega))

/-! ## Unlink and Handle-Recycling Subroutines -/

private def freeHandleCode : Code .standard 48 :=
  .seq (loadHdr rVal sFreeTop)
    (.seq (storeArr pFreeStack rVal rH)
      (.seq (ram[ rVal ← rVal + rOne ]) (storeHdr sFreeTop rVal)))

private def unlinkGCode : Code .standard 48 :=
  .seq (dlUnlinkCode pHeadL pPrevL pNextL rU)
    (.seq (dlUnlinkCode pHeadR pPrevR pNextR rV)
      (.seq (storeArr pAlive rH rZero)
        (.seq (loadHdr rVal sNumG)
          (.seq (ram[ rVal ← rVal - rOne ]) (storeHdr sNumG rVal)))))

/-- Unlink edge `rH` (`inH = 0, inM = 0`) from `G`, recycle `rH` onto `freeStack`, and decrement
`numG` (`≤ 105` steps), preserving `HdrInv`, `PoolInv`, `SubgraphInv`, `MatchInv`, and updating
`memHandleEdge`, `memGraph`, and `numG` (`- 1`). -/
def unlinkAndFreeGCode : Code .standard 48 :=
  .seq unlinkGCode freeHandleCode

/-! ## Internal Unlink and List-Erasure Helpers -/

private theorem exec_dlUnlink_edcs {P : Params}
    {w base headPtr prevPtr nextPtr cap hBase pBase nBase v : ℕ}
    {vReg : Fin 48} {h : Fin P.maxEdges} {pre suf : List ℕ} {x : Data 48}
    (hv_ne : vReg ∉ [rPtr, rVal, rVal2])
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h.val) (hv_lt : v < cap)
    (hhdr : HdrInv P base x.mem) (hw : Fits w (P.wordBound base))
    (hp1_lo : 21 ≤ headPtr) (hp1_hi : headPtr ≤ 57) (hp1_val : ptrSlotVal P base headPtr = hBase)
    (hp2_lo : 21 ≤ prevPtr) (hp2_hi : prevPtr ≤ 57) (hp2_val : ptrSlotVal P base prevPtr = pBase)
    (hp3_lo : 21 ≤ nextPtr) (hp3_hi : nextPtr ≤ 57) (hp3_val : ptrSlotVal P base nextPtr = nBase)
    (hp_lo : base + 64 ≤ pBase) (hpn_le : pBase + P.maxEdges ≤ nBase)
    (hnh_le : nBase + P.maxEdges ≤ hBase) (hh_hi : hBase + cap ≤ base + P.space)
    (hxs_lt : ∀ k ∈ pre ++ h.val :: suf, k < P.maxEdges)
    (hdl : DLChain (x.mem (hBase + v)) (fun k => x.mem (pBase + k)) (fun k => x.mem (nBase + k))
      (pre ++ h.val :: suf)) :
    ∃ y, ExecWithin w (dlUnlinkCode headPtr prevPtr nextPtr vReg) x y 32 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      DLChain (y.mem (hBase + v)) (fun k => y.mem (pBase + k)) (fun k => y.mem (nBase + k))
        (pre ++ suf) ∧
      HdrInv P base y.mem ∧
      (∀ a, a ≠ hBase + v → (∀ k ∈ pre, a ≠ nBase + k) → (∀ k ∈ suf, a ≠ pBase + k) →
        y.mem a = x.mem a) ∧
      (∀ a, a ≠ hBase + v → ¬(pBase ≤ a ∧ a < nBase + P.maxEdges) → y.mem a = x.mem a) := by
  have hmem := edcs_dl_addrs_ok hhdr hw hp1_lo hp1_hi hp1_val hp2_lo hp2_hi hp2_val
    hp3_lo hp3_hi hp3_val hp_lo hpn_le hnh_le hh_hi
  obtain ⟨y, e, by_, rry, hdl', fm⟩ := exec_dlUnlinkCode hv_ne hb h0 h1 hv_reg
    hh_reg hv_lt hmem hxs_lt hdl
  have hfm_out : ∀ a, a ≠ hBase + v → ¬(pBase ≤ a ∧ a < nBase + P.maxEdges) →
      y.mem a = x.mem a := fun a ha1 ha2 =>
    fm a ha1
      (fun k hk => by
        have := hxs_lt k (List.mem_append_left _ hk)
        omega)
      (fun k hk => by
        have := hxs_lt k (List.mem_append_right _ (List.mem_cons_of_mem _ hk))
        omega)
  exact ⟨y, e, by_, rry, hdl', hhdr.of_eq fun a ha =>
    hfm_out a (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), fm, hfm_out⟩

private theorem pool_list_erase_preserve {P : Params} {base cap aEnd aHead aPrev aNext : ℕ}
    {mem mem' : ℕ → ℕ} {h : Fin P.maxEdges} {w₀ : Fin cap} {xs₀ pre suf : List ℕ}
    (hlist : ∀ w : Fin cap, ∃ xs,
      DLChain (mem (aHead + w.val)) (fun k => mem (aPrev + k)) (fun k => mem (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w.val)
    (hdl₀ : DLChain (mem (aHead + w₀.val))
      (fun k => mem (aPrev + k)) (fun k => mem (aNext + k)) xs₀)
    (hmem₀ : ∀ k, k ∈ xs₀ ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
      mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w₀.val)
    (hxs₀_eq : xs₀ = pre ++ h.val :: suf)
    (hdl_y : DLChain (mem' (aHead + w₀.val))
      (fun k => mem' (aPrev + k)) (fun k => mem' (aNext + k)) (pre ++ suf))
    (hend_h : mem (aEnd + h.val) = w₀.val)
    (hy_al0 : mem' (aAlive P base + h.val) = 0)
    (hy_al_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aAlive P base + h'.val) = mem (aAlive P base + h'.val))
    (hy_end_eq : ∀ h' : Fin P.maxEdges, mem' (aEnd + h'.val) = mem (aEnd + h'.val))
    (hhead_ne : ∀ w' : Fin cap, w' ≠ w₀ → mem' (aHead + w'.val) = mem (aHead + w'.val))
    (hprev_ne : ∀ k < P.maxEdges, k ∉ suf → mem' (aPrev + k) = mem (aPrev + k))
    (hnext_ne : ∀ k < P.maxEdges, k ∉ pre → mem' (aNext + k) = mem (aNext + k)) :
    ∀ w' : Fin cap, ∃ xs,
      DLChain (mem' (aHead + w'.val)) (fun k => mem' (aPrev + k)) (fun k => mem' (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem' (aAlive P base + h'.val) = 1 ∧ mem' (aEnd + h'.val) = w'.val := by
  intro w'
  rcases eq_or_ne w' w₀ with rfl | hne
  · refine ⟨pre ++ suf, hdl_y, fun k => ?_⟩
    have hmem' : k ∈ pre ++ suf ↔ k ∈ xs₀ ∧ k ≠ h.val := by
      rw [hxs₀_eq, List.mem_append, List.mem_append, List.mem_cons]
      obtain ⟨_, hnd_cons, hdisj⟩ := List.nodup_append.mp (hxs₀_eq ▸ hdl₀.nodup)
      obtain ⟨hnot_suf, _⟩ := List.nodup_cons.mp hnd_cons
      have hnot_pre : h.val ∉ pre := fun hm => hdisj _ hm _ List.mem_cons_self rfl
      constructor
      · rintro (hp' | hs')
        · exact ⟨Or.inl hp', fun heq => hnot_pre (heq ▸ hp')⟩
        · exact ⟨Or.inr (Or.inr hs'), fun heq => hnot_suf (heq ▸ hs')⟩
      · rintro ⟨hp' | rfl | hs', hne'⟩
        · exact Or.inl hp'
        · exact absurd rfl hne'
        · exact Or.inr hs'
    rw [hmem', hmem₀ k]
    constructor
    · rintro ⟨⟨h', rfl, ha', hw'⟩, hne'⟩
      have hne_h : h' ≠ h := fun heq => hne' (congrArg Fin.val heq)
      exact ⟨h', rfl, (hy_al_ne h' hne_h).trans ha', (hy_end_eq h').trans hw'⟩
    · rintro ⟨h', rfl, ha', hw'⟩
      have hne_h : h' ≠ h := fun heq => by
        subst heq
        rw [hy_al0] at ha'
        omega
      rw [hy_al_ne h' hne_h] at ha'
      rw [hy_end_eq h'] at hw'
      exact ⟨⟨h', rfl, ha', hw'⟩, fun heq => hne_h (Fin.ext heq)⟩
  · obtain ⟨xs, hdl, hmem⟩ := hlist w'
    have hxs_disj : ∀ k ∈ xs, k < P.maxEdges ∧ k ∉ pre ∧ k ∉ suf := fun k hk => by
      obtain ⟨h', rfl, _, hw'⟩ := (hmem k).mp hk
      have hnot_xs₀ : h'.val ∉ xs₀ := fun hm => by
        obtain ⟨h'', heq, _, hw''⟩ := (hmem₀ h'.val).mp hm
        have : h'' = h' := Fin.ext heq
        subst this
        exact hne (Fin.ext (hw'.symm.trans hw''))
      rw [hxs₀_eq, List.mem_append, List.mem_cons] at hnot_xs₀
      exact ⟨h'.isLt, fun hm => hnot_xs₀ (Or.inl hm), fun hm => hnot_xs₀ (Or.inr (Or.inr hm))⟩
    refine ⟨xs, hdl.of_mem_eq (hhead_ne w' hne)
      (fun k hk => hprev_ne k (hxs_disj k hk).1 (hxs_disj k hk).2.2)
      (fun k hk => hnext_ne k (hxs_disj k hk).1 (hxs_disj k hk).2.1), fun k => ?_⟩
    rw [hmem k]
    constructor
    · rintro ⟨h', rfl, ha', hw'⟩
      have hne_h : h' ≠ h := fun heq => by
        subst heq
        exact hne (Fin.ext (hw'.symm.trans hend_h))
      exact ⟨h', rfl, (hy_al_ne h' hne_h).trans ha', (hy_end_eq h').trans hw'⟩
    · rintro ⟨h', rfl, ha', hw'⟩
      have hne_h : h' ≠ h := fun heq => by
        subst heq
        rw [hy_al0] at ha'
        omega
      rw [hy_al_ne h' hne_h] at ha'
      rw [hy_end_eq h'] at hw'
      exact ⟨h', rfl, ha', hw'⟩

/-! ## `unlinkAndFreeGCode` Execution Certificate -/

private theorem exec_unlinkAndFreeG_raw {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    {preL sufL preR sufR : List ℕ}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (rh : x.regs rH = h.val) (hu : x.regs rU = u.val) (hv : x.regs rV = v.val)
    (hhdr : HdrInv P base x.mem)
    (hxsL_lt : ∀ k ∈ preL ++ h.val :: sufL, k < P.maxEdges)
    (hdlL : DLChain (x.mem (aHeadL P base + u.val))
      (fun k => x.mem (aPrevL P base + k)) (fun k => x.mem (aNextL P base + k))
      (preL ++ h.val :: sufL))
    (hxsR_lt : ∀ k ∈ preR ++ h.val :: sufR, k < P.maxEdges)
    (hdlR : DLChain (x.mem (aHeadR P base + v.val))
      (fun k => x.mem (aPrevR P base + k)) (fun k => x.mem (aNextR P base + k))
      (preR ++ h.val :: sufR))
    (hng_le : x.mem (base + sNumG) ≤ P.maxEdges)
    (hft_lt : x.mem (base + sFreeTop) < P.maxEdges) :
    ∃ y : Data 48, ExecWithin w unlinkAndFreeGCode x y 105 ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      y.mem (aAlive P base + h.val) = 0 ∧
      y.mem (base + sNumG) = x.mem (base + sNumG) - 1 ∧
      y.mem (aFreeStack P base + x.mem (base + sFreeTop)) = h.val ∧
      y.mem (base + sFreeTop) = x.mem (base + sFreeTop) + 1 ∧
      DLChain (y.mem (aHeadL P base + u.val))
        (fun k => y.mem (aPrevL P base + k)) (fun k => y.mem (aNextL P base + k)) (preL ++ sufL) ∧
      DLChain (y.mem (aHeadR P base + v.val))
        (fun k => y.mem (aPrevR P base + k)) (fun k => y.mem (aNextR P base + k)) (preR ++ sufR) ∧
      (∀ a, a ≠ base + sFreeTop → a ≠ base + sNumG → a ≠ aAlive P base + h.val →
        a ≠ aFreeStack P base + x.mem (base + sFreeTop) →
        a ≠ aHeadL P base + u.val → (∀ k ∈ preL, a ≠ aNextL P base + k) →
        (∀ k ∈ sufL, a ≠ aPrevL P base + k) →
        a ≠ aHeadR P base + v.val → (∀ k ∈ preR, a ≠ aNextR P base + k) →
        (∀ k ∈ sufR, a ≠ aPrevR P base + k) → y.mem a = x.mem a) := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  have hh_lt : h.val < P.maxEdges := h.isLt
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  have hft_lt' : x.mem (base + 9) < P.maxEdges := hft_lt
  -- Phase 1: Unlink `h` from both doubly-linked adjacency lists.
  obtain ⟨x1, e1, b1, rr1, hdlL1, hhdr1, fm1, hfm1_out⟩ := exec_dlUnlink_edcs (P := P)
    (headPtr := pHeadL) (prevPtr := pPrevL) (nextPtr := pNextL) (cap := P.nL)
    (hBase := aHeadL P base) (pBase := aPrevL P base) (nBase := aNextL P base) (vReg := rU)
    (by decide) hb h0 h1 hu rh u.isLt hhdr hw
    (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) hxsL_lt hdlL
  have hdlR1 := hdlR.of_mem_eq (hfm1_out _ (by edcs_addr) (by edcs_addr))
    (fun k hk => by
      have := hxsR_lt k hk
      exact hfm1_out _ (by edcs_addr) (by edcs_addr))
    (fun k hk => by
      have := hxsR_lt k hk
      exact hfm1_out _ (by edcs_addr) (by edcs_addr))
  obtain ⟨x2, e2, b2, rr2, hdlR2, hhdr2, fm2, hfm2_out⟩ := exec_dlUnlink_edcs (P := P)
    (headPtr := pHeadR) (prevPtr := pPrevR) (nextPtr := pNextR) (cap := P.nR)
    (hBase := aHeadR P base) (pBase := aPrevR P base) (nBase := aNextR P base) (vReg := rV)
    (by decide) b1
    ((rr1 rZero (by decide) (by decide) (by decide) (by decide)).trans h0)
    ((rr1 rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((rr1 rV (by decide) (by decide) (by decide) (by decide)).trans hv)
    ((rr1 rH (by decide) (by decide) (by decide) (by decide)).trans rh) v.isLt hhdr1 hw
    (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) hxsR_lt hdlR1
  have hrr2 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → x2.regs i = x.regs i :=
    fun i h1' h2' h3' h4' => (rr2 i h1' h2' h3' h4').trans (rr1 i h1' h2' h3' h4')
  -- Phase 2: Clear `alive[h]`, decrement `numG`, and push `h` onto `freeStack`.
  obtain ⟨x3, e3, b3, rr3, _, mal3, fm3⟩ := exec_storeEdgeArr_step (ptrSlot := pAlive)
    (aBase := aAlive P base) (by decide) (by decide) rfl (by decide) b2
    ((hrr2 rH (by decide) (by decide) (by decide) (by decide)).trans rh)
    ((hrr2 rZero (by decide) (by decide) (by decide) (by decide)).trans h0) hhdr2 hw
  have hng3 : x3.mem (base + sNumG) = x.mem (base + sNumG) :=
    (fm3 _ (by edcs_addr)).trans ((hfm2_out _ (by edcs_addr) (by edcs_addr)).trans
      (hfm1_out _ (by edcs_addr) (by edcs_addr)))
  have h1_3 : x3.regs rOne = 1 :=
    (rr3 rOne (by decide)).trans
      ((hrr2 rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
  obtain ⟨x6, e4, b6, _, rr46, mng6, fm6⟩ := exec_load_modify_storeHdr_step (w := w) (base := base)
    (slot := sNumG) (v := x.mem (base + sNumG)) (v' := x.mem (base + sNumG) - 1)
    (c := ram[ rVal ← rVal - rOne ]) (dst := rVal) (by decide) (by decide) b3 hng3
    (hfit_sp.of_le (by edcs_addr)) fun _ hv rr =>
      exec_subOne_step hv ((rr rOne (by decide) (by decide)).trans h1_3)
        (hfit_sp.of_le (by
          dsimp only [sNumG] at hng_le
          edcs_addr))
  have hft6 : x6.mem (base + sFreeTop) = x.mem (base + sFreeTop) :=
    (fm6 _ (by edcs_addr)).trans ((fm3 _ (by edcs_addr)).trans
      ((hfm2_out _ (by edcs_addr) (by edcs_addr)).trans
        (hfm1_out _ (by edcs_addr) (by edcs_addr))))
  obtain ⟨x7, e7, m7, b7, rv7, rr7⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sFreeTop) (dst := rVal) (by decide) b6 (hfit_sp.of_le (by edcs_addr))
  rw [hft6] at rv7
  have hfs_ptr7 : x7.mem (base + pFreeStack) = aFreeStack P base := by
    rw [m7, fm6 _ (by edcs_addr), fm3 _ (by edcs_addr)]
    exact hhdr2.ptr_eq (s := pFreeStack) (v := aFreeStack P base) (by decide) (by decide) rfl
  have hh7 : x7.regs rH = h.val :=
    (rr7 rH (by decide) (by decide)).trans ((rr46 rH (by decide) (by decide)).trans
      ((rr3 rH (by decide)).trans
        ((hrr2 rH (by decide) (by decide) (by decide) (by decide)).trans rh)))
  obtain ⟨x8, e8, b8, rr8, mfs8, fm8⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := pFreeStack) (idxVal := x.mem (base + sFreeTop)) (val := h.val)
    (idx := rVal) (src := rH) (by decide) (by decide) b7 rv7 hh7 (hfit_sp.of_le (by edcs_addr))
    (by
      rw [hfs_ptr7]
      exact hfit_sp.of_le (by edcs_addr))
  rw [hfs_ptr7] at mfs8 fm8
  have hrv8 : x8.regs rVal = x.mem (base + sFreeTop) := (rr8 rVal (by decide)).trans rv7
  have h1_8 : x8.regs rOne = 1 :=
    (rr8 rOne (by decide)).trans ((rr7 rOne (by decide) (by decide)).trans
      ((rr46 rOne (by decide) (by decide)).trans h1_3))
  obtain ⟨_, y, e9, e10, _, _, rry, mfty, fmy⟩ := exec_addOne_storeHdr_step (w := w) (base := base)
    (slot := sFreeTop) (v := x.mem (base + sFreeTop)) (dst := rVal) (src := rVal)
    (by decide) (by decide) b8 hrv8 h1_8 (hfit_sp.of_le (by edcs_addr))
    (hfit_sp.of_le (by edcs_addr))
  -- Phase 3: Re-establish both unlinked `DLChain`s and final memory frame.
  have he_exec : ExecWithin w unlinkAndFreeGCode x y 105 :=
    ((e1.seq (e2.seq (e3.seq e4))).seq (e7.seq (e8.seq (e9.seq e10)))).mono (by omega)
  clear e1 e2 e3 e4 e7 e8 e9 e10
  have htail : ∀ a, a ≠ base + sFreeTop → a ≠ base + sNumG → a ≠ aAlive P base + h.val →
      a ≠ aFreeStack P base + x.mem (base + sFreeTop) → y.mem a = x2.mem a :=
    fun a h1' h2' h3' h4' =>
      (fmy a h1').trans ((fm8 a h4').trans ((congrFun m7 a).trans ((fm6 a h2').trans (fm3 a h3'))))
  have hdlL_y := hdlL1.of_mem_eq
    ((htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
      (hfm2_out _ (by edcs_addr) (by edcs_addr)))
    (fun k hk => by
      have hk_lt : k < P.maxEdges := by
        rcases List.mem_append.mp hk with hm | hm
        · exact hxsL_lt _ (List.mem_append_left _ hm)
        · exact hxsL_lt _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      exact (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
        (hfm2_out _ (by edcs_addr) (by edcs_addr)))
    (fun k hk => by
      have hk_lt : k < P.maxEdges := by
        rcases List.mem_append.mp hk with hm | hm
        · exact hxsL_lt _ (List.mem_append_left _ hm)
        · exact hxsL_lt _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      exact (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
        (hfm2_out _ (by edcs_addr) (by edcs_addr)))
  have hdlR_y := hdlR2.of_mem_eq
    (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun k hk => by
      have hk_lt : k < P.maxEdges := by
        rcases List.mem_append.mp hk with hm | hm
        · exact hxsR_lt _ (List.mem_append_left _ hm)
        · exact hxsR_lt _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      exact htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun k hk => by
      have hk_lt : k < P.maxEdges := by
        rcases List.mem_append.mp hk with hm | hm
        · exact hxsR_lt _ (List.mem_append_left _ hm)
        · exact hxsR_lt _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      exact htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
  refine ⟨y, he_exec, fun i hi1 hi2 hi3 hi4 =>
      (rry i hi1 hi2).trans ((rr8 i hi1).trans ((rr7 i hi1 hi2).trans
        ((rr46 i hi1 hi2).trans ((rr3 i hi1).trans (hrr2 i hi1 hi2 hi3 hi4))))),
    (fmy _ (by edcs_addr)).trans ((fm8 _ (by edcs_addr)).trans ((congrFun m7 _).trans
      ((fm6 _ (by edcs_addr)).trans mal3))),
    (fmy _ (by edcs_addr)).trans ((fm8 _ (by edcs_addr)).trans ((congrFun m7 _).trans mng6)),
    (fmy _ (by edcs_addr)).trans mfs8, mfty, hdlL_y, hdlR_y,
    fun a h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' =>
      (htail a h1' h2' h3' h4').trans ((fm2 a h8' h9' h10').trans (fm1 a h5' h6' h7'))⟩

/-- Execution certificate for `unlinkAndFreeGCode`: unlinks alive non-EDCS, non-matched edge `h`
from `G` and recycles `h` onto `freeStack` in `≤ 105` `Basis.standard` steps while preserving
`HdrInv`, `PoolInv`, `SubgraphInv`, and `MatchInv`. -/
theorem exec_unlinkAndFreeGCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (rh : x.regs rH = h.val) (hu : x.regs rU = u.val) (hv : x.regs rV = v.val)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem)
    (hsub : SubgraphInv P base x.mem) (hm : MatchInv P base x.mem)
    (hal_h : x.mem (aAlive P base + h.val) = 1)
    (hu_h : x.mem (aUEnd P base + h.val) = u.val)
    (hv_h : x.mem (aVEnd P base + h.val) = v.val)
    (hinH_0 : x.mem (aInH P base + h.val) = 0)
    (hinM_0 : x.mem (aInM P base + h.val) = 0) :
    ∃ y : Data 48, ExecWithin w unlinkAndFreeGCode x y 105 ∧
      y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      HdrInv P base y.mem ∧ PoolInv P base y.mem ∧ SubgraphInv P base y.mem ∧
      MatchInv P base y.mem ∧
      memHandleEdge P base y.mem = Function.update (memHandleEdge P base x.mem) h none ∧
      memGraph P base y.mem = Function.update (memGraph P base x.mem) (u, v) false ∧
      memMatching P base y.mem = memMatching P base x.mem ∧
      y.mem (base + sNumG) = x.mem (base + sNumG) - 1 ∧
      memPotMaint P base y.mem ≤ memPotMaint P base x.mem ∧
      memPotEpoch P base y.mem = memPotEpoch P base x.mem ∧
      (∀ a, a ≠ base + sFreeTop → a ≠ base + sNumG → a ≠ aAlive P base + h.val →
        a ≠ aFreeStack P base + x.mem (base + sFreeTop) →
        ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
        a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val → y.mem a = x.mem a) := by
  -- Phase 1: Establish free-stack spare capacity, positive `numG`, and list splits around `h`.
  have hh_lt : h.val < P.maxEdges := h.isLt
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  have hh_lt_bump : h.val < x.mem (base + sBump) := hp.alive_lt_bump h hal_h
  have hnot_fs : ∀ i < x.mem (base + sFreeTop), x.mem (aFreeStack P base + i) ≠ h.val :=
    fun i hi heq => by
      have := (hp.free_iff h hh_lt_bump).mpr ⟨i, hi, heq⟩
      omega
  have hft_lt_bump : x.mem (base + sFreeTop) < x.mem (base + sBump) :=
    lt_of_injOn_range_not_mem hh_lt_bump hp.freeStack_lt hp.freeStack_nodup hnot_fs
  have hft_lt : x.mem (base + sFreeTop) < P.maxEdges := lt_of_lt_of_le hft_lt_bump hp.bump_le
  have hft_lt9 : x.mem (base + 9) < P.maxEdges := hft_lt
  have hng_le : x.mem (base + sNumG) ≤ P.maxEdges := by
    rw [hp.numG_eq]
    simpa using Finset.card_le_univ
      (Finset.univ.filter fun h' : Fin P.maxEdges => x.mem (aAlive P base + h'.val) = 1)
  obtain ⟨xsL, hdlL, hmemL⟩ := hp.listL u
  obtain ⟨preL, sufL, hxsL_eq⟩ := List.append_of_mem ((hmemL h.val).mpr ⟨h, rfl, hal_h, hu_h⟩)
  have hxsL_lt : ∀ k ∈ preL ++ h.val :: sufL, k < P.maxEdges := fun k hk =>
    let ⟨h', heq, _⟩ := (hmemL k).mp (hxsL_eq ▸ hk)
    heq ▸ h'.isLt
  obtain ⟨xsR, hdlR, hmemR⟩ := hp.listR v
  obtain ⟨preR, sufR, hxsR_eq⟩ := List.append_of_mem ((hmemR h.val).mpr ⟨h, rfl, hal_h, hv_h⟩)
  have hxsR_lt : ∀ k ∈ preR ++ h.val :: sufR, k < P.maxEdges := fun k hk =>
    let ⟨h', heq, _⟩ := (hmemR k).mp (hxsR_eq ▸ hk)
    heq ▸ h'.isLt
  -- Phase 2: Execute `unlinkAndFreeGCode` and build the memory frame decomposition.
  obtain ⟨y, he_exec, hrry, hy_al0, hy_ng, hy_fs, hy_ft, hdlL_y, hdlR_y, fmy⟩ :=
    exec_unlinkAndFreeG_raw hw hb h0 h1 rh hu hv hhdr hxsL_lt (hxsL_eq ▸ hdlL)
      hxsR_lt (hxsR_eq ▸ hdlR) hng_le hft_lt
  have hnot_arr {arr : ℕ} {ls : List ℕ} (hlt : ∀ k ∈ ls, k < P.maxEdges) {a : ℕ}
      (hout : a < arr ∨ arr + P.maxEdges ≤ a) : ∀ k ∈ ls, a ≠ arr + k :=
    fun k hk => by
      have := hlt k hk
      omega
  have hpreL_lt : ∀ k ∈ preL, k < P.maxEdges := fun k hk => hxsL_lt k (List.mem_append_left _ hk)
  have hsufL_lt : ∀ k ∈ sufL, k < P.maxEdges :=
    fun k hk => hxsL_lt k (List.mem_append_right _ (List.mem_cons_of_mem _ hk))
  have hpreR_lt : ∀ k ∈ preR, k < P.maxEdges := fun k hk => hxsR_lt k (List.mem_append_left _ hk)
  have hsufR_lt : ∀ k ∈ sufR, k < P.maxEdges :=
    fun k hk => hxsR_lt k (List.mem_append_right _ (List.mem_cons_of_mem _ hk))
  have hframe_all : ∀ a, a ≠ base + sFreeTop → a ≠ base + sNumG → a ≠ aAlive P base + h.val →
      a ≠ aFreeStack P base + x.mem (base + sFreeTop) →
      ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
      a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val → y.mem a = x.mem a :=
    fun a h1' h2' h3' h4' h5' h6' h7' => by
      dsimp only [aPrevL, aPosHL] at h5'
      exact fmy a h1' h2' h3' h4' h6' (hnot_arr hpreL_lt (by edcs_addr))
        (hnot_arr hsufL_lt (by edcs_addr)) h7' (hnot_arr hpreR_lt (by edcs_addr))
        (hnot_arr hsufR_lt (by edcs_addr))
  have hreg := edcs_edge_frame_regions (P := P) (base := base)
    (ft := x.mem (base + sFreeTop)) (h := h) (u := u) (v := v) hft_lt
    (fun a _ h2 h3 _ _ h6 _ _ h9 h10 h11 h12 => hframe_all a h2 h3 h6 h9 h10 h11 h12)
  have hhdr_y : HdrInv P base y.mem := hhdr.of_eq hreg.hdr
  have hfa (a : ℕ) (h1 : a ≠ base + sFreeTop := by edcs_addr)
      (h2 : a ≠ base + sNumG := by edcs_addr) (h3 : a ≠ aAlive P base + h.val := by edcs_addr)
      (h4 : a ≠ aFreeStack P base + x.mem (base + sFreeTop) := by edcs_addr)
      (h5 : ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) := by edcs_addr)
      (h6 : a ≠ aHeadL P base + u.val := by edcs_addr)
      (h7 : a ≠ aHeadR P base + v.val := by edcs_addr) : y.mem a = x.mem a :=
    hframe_all a h1 h2 h3 h4 h5 h6 h7
  have hy_arr (off : ℕ) (h1 : off = aUEnd P base ∨ off = aVEnd P base ∨
      off = aInH P base ∨ off = aInM P base) (h' : Fin P.maxEdges) :
      y.mem (off + h'.val) = x.mem (off + h'.val) := by
    have := h'.isLt
    rcases h1 with rfl | rfl | rfl | rfl <;> exact hfa _
  have hy_u_eq := hy_arr _ (Or.inl rfl)
  have hy_v_eq := hy_arr _ (Or.inr (Or.inl rfl))
  -- Phase 3: Re-establish `PoolInv`.
  have hbm_y : y.mem (base + sBump) = x.mem (base + sBump) := hfa _
  have hfs_lt_old : ∀ i < x.mem (base + sFreeTop),
      y.mem (aFreeStack P base + i) = x.mem (aFreeStack P base + i) :=
    fun i hi => hfa _ (h4 := by omega)
  have hf_dl {a : ℕ} (ha : aPrevL P base ≤ a ∧ a < aPosHL P base)
      (h1 : ∀ k ∈ preL, a ≠ aNextL P base + k) (h2 : ∀ k ∈ sufL, a ≠ aPrevL P base + k)
      (h3 : ∀ k ∈ preR, a ≠ aNextR P base + k) (h4 : ∀ k ∈ sufR, a ≠ aPrevR P base + k) :
      y.mem a = x.mem a := by
    dsimp only [aPrevL, aPosHL] at ha
    exact fmy a (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) h1 h2
      (by edcs_addr) h3 h4
  have hal_ne_h : ∀ h' : Fin P.maxEdges, y.mem (aAlive P base + h'.val) = 1 →
      h' ≠ h ∧ x.mem (aAlive P base + h'.val) = 1 := fun h' ha' => by
    have hne : h' ≠ h := fun heq => by
      rw [heq, hy_al0] at ha'
      omega
    exact ⟨hne, (hreg.alive_ne h' hne).symm.trans ha'⟩
  have hpool_y : PoolInv P base y.mem := by
    refine ⟨hbm_y.symm ▸ hp.bump_le, by omega,
      fun i hi => by
        rw [hy_ft] at hi
        rw [hbm_y]
        by_cases hlt : i < x.mem (base + sFreeTop)
        · exact (hfs_lt_old i hlt).symm ▸ hp.freeStack_lt i hlt
        · exact (show i = x.mem (base + sFreeTop) by omega) ▸ hy_fs.symm ▸ hh_lt_bump,
      fun i j hi hj heq => by
        rw [hy_ft] at hi hj
        by_cases hi' : i < x.mem (base + sFreeTop) <;> by_cases hj' : j < x.mem (base + sFreeTop)
        · exact hp.freeStack_nodup i j hi' hj' ((hfs_lt_old i hi').symm.trans
            (heq.trans (hfs_lt_old j hj')))
        · exact absurd ((hfs_lt_old i hi').symm.trans
            (heq.trans ((show j = x.mem (base + sFreeTop) by omega) ▸ hy_fs))) (hnot_fs i hi')
        · exact absurd ((hfs_lt_old j hj').symm.trans
            (heq.symm.trans ((show i = x.mem (base + sFreeTop) by omega) ▸ hy_fs))) (hnot_fs j hj')
        · omega,
      fun h' => (eq_or_ne h' h).elim (fun e => Or.inl (e ▸ hy_al0))
        (fun hne => (hreg.alive_ne h' hne).symm ▸ hp.alive_bool h'),
      fun h' ha' => hbm_y.symm ▸ hp.alive_lt_bump h' (hal_ne_h h' ha').2,
      fun h' hlt' => by
        rw [hbm_y] at hlt'
        rcases eq_or_ne h' h with rfl | hne
        · exact ⟨fun _ => ⟨x.mem (base + sFreeTop), by omega, hy_fs⟩, fun _ => hy_al0⟩
        · rw [hreg.alive_ne h' hne, hp.free_iff h' hlt', hy_ft]
          refine ⟨fun ⟨i, hi, heq⟩ => ⟨i, by omega, (hfs_lt_old i hi).trans heq⟩,
            fun ⟨i, hi, heq⟩ => ?_⟩
          by_cases hlt : i < x.mem (base + sFreeTop)
          · exact ⟨i, hlt, (hfs_lt_old i hlt).symm.trans heq⟩
          · exact absurd (Fin.ext (((show i = x.mem (base + sFreeTop) by omega) ▸ hy_fs).symm.trans
              heq).symm) hne,
      fun h' ha' => (hy_u_eq h').symm ▸ (hy_v_eq h').symm ▸ hp.ends_lt h' (hal_ne_h h' ha').2,
      fun h₁ h₂ ha₁ ha₂ hu12 hv12 =>
        hp.simple h₁ h₂ (hal_ne_h h₁ ha₁).2 (hal_ne_h h₂ ha₂).2
          (((hy_u_eq h₁).symm.trans hu12).trans (hy_u_eq h₂))
          (((hy_v_eq h₁).symm.trans hv12).trans (hy_v_eq h₂)),
      by
        rw [hy_ng, hp.numG_eq]
        have hset : (Finset.univ.filter fun h' : Fin P.maxEdges =>
            y.mem (aAlive P base + h'.val) = 1) =
            (Finset.univ.filter fun h' : Fin P.maxEdges =>
              x.mem (aAlive P base + h'.val) = 1).erase h := by
          ext h'
          rcases eq_or_ne h' h with rfl | hne
          · simp [hy_al0]
          · simp [hne, hreg.alive_ne h' hne]
        have hmem_h : h ∈ Finset.univ.filter (fun h' : Fin P.maxEdges =>
            x.mem (aAlive P base + h'.val) = 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal_h⟩
        rw [hset, Finset.card_erase_of_mem hmem_h],
      pool_list_erase_preserve hp.listL hdlL hmemL hxsL_eq hdlL_y hu_h hy_al0 hreg.alive_ne hy_u_eq
        (fun u' hne => by
          have := u'.isLt
          exact hfa _ (h6 := fun heq => hne (Fin.ext (by omega))))
        (fun k hk hns => hf_dl (by edcs_addr) (hnot_arr hpreL_lt (by edcs_addr))
          (fun k' hk' heq => hns (Nat.add_left_cancel heq ▸ hk'))
          (hnot_arr hpreR_lt (by edcs_addr)) (hnot_arr hsufR_lt (by edcs_addr)))
        (fun k hk hnp => hf_dl (by edcs_addr)
          (fun k' hk' heq => hnp (Nat.add_left_cancel heq ▸ hk'))
          (hnot_arr hsufL_lt (by edcs_addr)) (hnot_arr hpreR_lt (by edcs_addr))
          (hnot_arr hsufR_lt (by edcs_addr))),
      pool_list_erase_preserve hp.listR hdlR hmemR hxsR_eq hdlR_y hv_h hy_al0 hreg.alive_ne hy_v_eq
        (fun v' hne => by
          have := v'.isLt
          exact hfa _ (h7 := fun heq => hne (Fin.ext (by omega))))
        (fun k hk hns => hf_dl (by edcs_addr) (hnot_arr hpreL_lt (by edcs_addr))
          (hnot_arr hsufL_lt (by edcs_addr)) (hnot_arr hpreR_lt (by edcs_addr))
          (fun k' hk' heq => hns (Nat.add_left_cancel heq ▸ hk')))
        (fun k hk hnp => hf_dl (by edcs_addr) (hnot_arr hpreL_lt (by edcs_addr))
          (hnot_arr hsufL_lt (by edcs_addr))
          (fun k' hk' heq => hnp (Nat.add_left_cancel heq ▸ hk'))
          (hnot_arr hsufR_lt (by edcs_addr)))⟩
  -- Phase 4: Re-establish `SubgraphInv`, `MatchInv`, semantic updates, and potentials.
  have hpres := edcs_edge_op_sub_match_pot hp hsub hm hinH_0 hinM_0 hreg.scalars
    (hy_arr _ (Or.inr (Or.inr (Or.inl rfl)))) (hy_arr _ (Or.inr (Or.inr (Or.inr rfl))))
    hreg.alive_ne (fun h' _ => hy_u_eq h') (fun h' _ => hy_v_eq h')
    hreg.posH hreg.posM hreg.left hreg.right
  have hhe_upd : memHandleEdge P base y.mem = Function.update (memHandleEdge P base x.mem) h none :=
    funext fun h' => by
      rcases eq_or_ne h' h with rfl | hne
      · simp [memHandleEdge, hy_al0]
      · simp only [Function.update_of_ne hne, memHandleEdge, hreg.alive_ne h' hne, hy_u_eq h',
          hy_v_eq h']
  have hgr_upd : memGraph P base y.mem = Function.update (memGraph P base x.mem) (u, v) false :=
    memGraph_update_of_memHandleEdge_update hhe_upd (fun _ heq => nomatch heq)
      (fun ⟨u', v'⟩ hh' => by
        obtain ⟨_, hu', hv'⟩ := (memHandleEdge_eq_some_iff h u' v').mp hh'
        exact Prod.ext (Fin.ext (hu'.symm.trans hu_h)) (Fin.ext (hv'.symm.trans hv_h)))
      ⟨fun ⟨h', hh'⟩ => by
        rw [hhe_upd] at hh'
        rcases eq_or_ne h' h with rfl | hEq
        · simp at hh'
        · rw [Function.update_of_ne hEq] at hh'
          obtain ⟨hal', hu', hv'⟩ := (memHandleEdge_eq_some_iff h' u v).mp hh'
          exact absurd (hp.simple h' h hal' hal_h (hu'.trans hu_h.symm) (hv'.trans hv_h.symm)) hEq,
        fun hc => Bool.false_ne_true hc |>.elim⟩
  have hpotM : memPotMaint P base y.mem ≤ memPotMaint P base x.mem := by
    have hdiff := edcs_edge_op_potMaint_eq hreg.scalars hpres
    rw [hy_ng] at hdiff
    have hle := Nat.mul_le_mul_left (P.kFlip * (P.beta + P.betaScan))
      (Nat.sub_le_sub_right (Nat.sub_le (x.mem (base + sNumG)) 1) (x.mem (base + sNumH)))
    exact Nat.le_of_add_le_add_right (hdiff.trans_le (Nat.add_le_add_left hle _))
  exact ⟨y, he_exec, (hrry rBase (by decide) (by decide) (by decide) (by decide)).trans hb,
    (hrry rZero (by decide) (by decide) (by decide) (by decide)).trans h0,
    (hrry rOne (by decide) (by decide) (by decide) (by decide)).trans h1,
    hhdr_y, hpool_y, hpres.sub, hpres.matchInv, hhe_upd, hgr_upd, hpres.matching_eq, hy_ng,
    hpotM, hpres.potEpoch_eq, hframe_all⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
