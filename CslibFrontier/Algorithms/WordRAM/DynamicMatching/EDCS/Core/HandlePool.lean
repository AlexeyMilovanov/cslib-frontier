/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Invariants

import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Ring

/-!
# Handle-Pool Allocation and Graph-Adjacency Linking for Dynamic EDCS

This module provides shared edge-operation frame/invariant infrastructure (`EdgeFrameRegions`,
`EdgeOpPreserved`, `exec_storeEdgeArr_step`, `edcs_dl_addrs_ok`) and the `Basis.standard` Word-RAM
edge-handle allocator and graph-adjacency linking routine (`allocAndLinkGCode`) together with its
execution, invariant-preservation, potential-change, and memory-frame certificate.

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.EdgeFrameRegions`, `EdgeOpPreserved`: structured
  frame decompositions shared by `allocAndLinkGCode` and `unlinkAndFreeGCode`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.allocAndLinkGCode`: allocate a free edge handle
  into `rH` and link `(rU, rV)` into both `G`-adjacency doubly-linked lists (`≤ 125` steps).

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.edcs_edge_op_potMaint_eq`: maintenance-potential
  difference identity shared by `allocAndLinkGCode` and `unlinkAndFreeGCode`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.memGraph_update_of_memHandleEdge_update`: derives
  a point update of `memGraph` from a single-handle update of `memHandleEdge`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_allocAndLinkGCode`: execution, invariant,
  semantic update (`memHandleEdge`, `memGraph`, `memMatching`), exact potential increment
  `+ P.kFlip * (P.beta + P.betaScan)`, and memory-frame certificate for `allocAndLinkGCode`.

## Implementation notes

Multi-conjunct internal postconditions and frame decompositions are structured as named `Prop`
records (`AllocHandlePost`, `EdgeFrameRegions`, `EdgeOpPreserved`, `AllocAndLinkPost`), and the
post-insertion invariant and potential assembly is factored into private `allocAndLinkG_post_invs`.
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

/-! ## Shared Edge-Operation Frame and Doubly-Linked List Helpers -/

/-- Memory regions left untouched by a single graph-edge link or unlink at handle `h`. -/
structure EdgeFrameRegions (P : Params) (base : ℕ) (h : Fin P.maxEdges)
    (mem mem' : ℕ → ℕ) : Prop where
  /-- Constant header slots (`0..7` and `21..57`) are preserved. -/
  hdr : ∀ a, (base ≤ a ∧ a < base + 8) ∨ (base + 21 ≤ a ∧ a < base + 58) → mem' a = mem a
  /-- Non-pool scalar header slots (`11..20`) are preserved. -/
  scalars : ∀ s, 11 ≤ s → s ≤ 20 → mem' (base + s) = mem (base + s)
  /-- `alive[h']` is preserved for all handles `h' ≠ h`. -/
  alive_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
    mem' (aAlive P base + h'.val) = mem (aAlive P base + h'.val)
  /-- `uEnd[h']` is preserved for all handles `h' ≠ h`. -/
  uEnd_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
    mem' (aUEnd P base + h'.val) = mem (aUEnd P base + h'.val)
  /-- `vEnd[h']` is preserved for all handles `h' ≠ h`. -/
  vEnd_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
    mem' (aVEnd P base + h'.val) = mem (aVEnd P base + h'.val)
  /-- `inH[h']` is preserved for all handles `h' ≠ h`. -/
  inH_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
    mem' (aInH P base + h'.val) = mem (aInH P base + h'.val)
  /-- `inM[h']` is preserved for all handles `h' ≠ h`. -/
  inM_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
    mem' (aInM P base + h'.val) = mem (aInM P base + h'.val)
  /-- EDCS position arrays `[aPosHL, aInM)` are preserved. -/
  posH : ∀ a, aPosHL P base ≤ a → a < aInM P base → mem' a = mem a
  /-- Matching position/edge arrays `[aPosM, aFreeStack)` are preserved. -/
  posM : ∀ a, aPosM P base ≤ a → a < aFreeStack P base → mem' a = mem a
  /-- Left-vertex EDCS/matching/stack arrays `[aDegHL, aHeadR)` are preserved. -/
  left : ∀ a, aDegHL P base ≤ a → a < aHeadR P base → mem' a = mem a
  /-- Right-vertex and packed-adjacency arrays `[aDegHR, aHK)` are preserved. -/
  right : ∀ a, aDegHR P base ≤ a → a < aHK P base → mem' a = mem a

/-- Derive `EdgeFrameRegions` from the single-edge modification frame of link/unlink routines. -/
theorem edcs_edge_frame_regions {P : Params} {base ft : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    (hft : ft < P.maxEdges)
    (hframe : ∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → a ≠ base + sNumG →
      a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
      a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
      a ≠ aFreeStack P base + ft →
      ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
      a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val →
      mem' a = mem a) :
    EdgeFrameRegions P base h mem mem' := by
  have := h.isLt
  have := u.isLt
  have := v.isLt
  have hdisj : ∀ a,
      ((base ≤ a ∧ a < base + 8) ∨ (base + 11 ≤ a ∧ a < base + 58) ∨
        (aPosHL P base ≤ a ∧ a < aInM P base) ∨
        (aPosM P base ≤ a ∧ a < aFreeStack P base) ∨
        (aDegHL P base ≤ a ∧ a < aHeadR P base) ∨
        (aDegHR P base ≤ a ∧ a < aHK P base)) →
      mem' a = mem a := fun a ha => by
    have ha' := ha
    dsimp only [aPosHL, aInM, aPosM, aFreeStack, aDegHL, aHeadR, aDegHR, aHK,
      aAdjHR, aAdjHL, aRightBase, aLeftBase] at ha'
    exact hframe a
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
      (by rcases ha' with h1 | h1 | h1 | h1 | h1 | h1 <;> edcs_addr)
  have hne_arr : ∀ (off : ℕ) (h' : Fin P.maxEdges), h' ≠ h →
      (off = aAlive P base ∨ off = aUEnd P base ∨ off = aVEnd P base ∨
        off = aInH P base ∨ off = aInM P base) →
      mem' (off + h'.val) = mem (off + h'.val) := fun off h' hne hoff => by
    have := h'.isLt
    have hneq : h'.val ≠ h.val := fun heq => hne (Fin.ext heq)
    rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
      exact hframe _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
        (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
        (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
  exact
    { hdr := fun a ha => hdisj a (ha.elim Or.inl fun h1 => Or.inr (Or.inl ⟨by omega, h1.2⟩))
      scalars := fun s hs1 hs2 => hdisj (base + s) (Or.inr (Or.inl ⟨by omega, by omega⟩))
      alive_ne := fun h' hne => hne_arr _ h' hne (Or.inl rfl)
      uEnd_ne := fun h' hne => hne_arr _ h' hne (Or.inr (Or.inl rfl))
      vEnd_ne := fun h' hne => hne_arr _ h' hne (Or.inr (Or.inr (Or.inl rfl)))
      inH_ne := fun h' hne => hne_arr _ h' hne (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      inM_ne := fun h' hne => hne_arr _ h' hne (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      posH := fun a h1 h2 => hdisj a (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      posM := fun a h1 h2 => hdisj a (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
      left := fun a h1 h2 => hdisj a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))
      right := fun a h1 h2 => hdisj a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))) }

/-- Subgraph, matching, epoch-potential, and degree invariants preserved across a graph-only edge
link or unlink. -/
structure EdgeOpPreserved (P : Params) (base : ℕ) (mem mem' : ℕ → ℕ) : Prop where
  /-- `SubgraphInv` is preserved. -/
  sub : SubgraphInv P base mem'
  /-- `MatchInv` is preserved. -/
  matchInv : MatchInv P base mem'
  /-- Semantic matching `memMatching` is unchanged. -/
  matching_eq : memMatching P base mem' = memMatching P base mem
  /-- Epoch potential `memPotEpoch` is unchanged. -/
  potEpoch_eq : memPotEpoch P base mem' = memPotEpoch P base mem
  /-- Left EDCS degrees are unchanged. -/
  degHL_eq : ∀ u' : Fin P.nL, mem' (aDegHL P base + u'.val) = mem (aDegHL P base + u'.val)
  /-- Right EDCS degrees are unchanged. -/
  degHR_eq : ∀ v' : Fin P.nR, mem' (aDegHR P base + v'.val) = mem (aDegHR P base + v'.val)
  /-- Left scan degrees are unchanged. -/
  scanDegL_eq : ∀ u' : Fin P.nL, mem' (aScanDegL P base + u'.val) = mem (aScanDegL P base + u'.val)
  /-- Right scan degrees are unchanged. -/
  scanDegR_eq : ∀ v' : Fin P.nR, mem' (aScanDegR P base + v'.val) = mem (aScanDegR P base + v'.val)

/-- Shared preservation of `SubgraphInv`, `MatchInv`, `memMatching`, `memPotEpoch`, and EDCS
degree arrays for a graph-only edge update at a handle `h` with `inH[h] = inM[h] = 0`. -/
theorem edcs_edge_op_sub_match_pot {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges}
    (hp : PoolInv P base mem) (hsub : SubgraphInv P base mem) (hm : MatchInv P base mem)
    (hinH_h0 : mem (aInH P base + h.val) = 0) (hinM_h0 : mem (aInM P base + h.val) = 0)
    (hscal : ∀ s, 11 ≤ s → s ≤ 20 → mem' (base + s) = mem (base + s))
    (hinH_eq : ∀ h' : Fin P.maxEdges, mem' (aInH P base + h'.val) = mem (aInH P base + h'.val))
    (hinM_eq : ∀ h' : Fin P.maxEdges, mem' (aInM P base + h'.val) = mem (aInM P base + h'.val))
    (hal_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aAlive P base + h'.val) = mem (aAlive P base + h'.val))
    (hu_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aUEnd P base + h'.val) = mem (aUEnd P base + h'.val))
    (hv_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aVEnd P base + h'.val) = mem (aVEnd P base + h'.val))
    (hposH : ∀ a, aPosHL P base ≤ a → a < aInM P base → mem' a = mem a)
    (hposM : ∀ a, aPosM P base ≤ a → a < aFreeStack P base → mem' a = mem a)
    (hL : ∀ a, aDegHL P base ≤ a → a < aHeadR P base → mem' a = mem a)
    (hR : ∀ a, aDegHR P base ≤ a → a < aHK P base → mem' a = mem a) :
    EdgeOpPreserved P base mem mem' := by
  have hsub_y : SubgraphInv P base mem' := hsub.of_eq hp
    ⟨hscal sNumH (by decide) (by decide), hscal sActLCnt (by decide) (by decide),
      hscal sActRCnt (by decide) (by decide), hscal sOvLLen (by decide) (by decide),
      hscal sOvRLen (by decide) (by decide), hscal sScLLen (by decide) (by decide),
      hscal sScRLen (by decide) (by decide)⟩
    hinH_eq
    (fun h' hh' => by
      have hne : h' ≠ h := fun heq => by
        subst heq
        omega
      have := h'.isLt
      exact ⟨hal_ne h' hne, hu_ne h' hne, hv_ne h' hne,
        hposH _ (by edcs_addr) (by edcs_addr), hposH _ (by edcs_addr) (by edcs_addr)⟩)
    hL hR
  have hmatch_y : MatchInv P base mem' := hm.of_eq (hscal sMatchCard (by decide) (by decide))
    hinM_eq
    (fun h' hh' => by
      have hne : h' ≠ h := fun heq => by
        subst heq
        omega
      have := h'.isLt
      exact ⟨hal_ne h' hne, hu_ne h' hne, hv_ne h' hne, hposM _ (by edcs_addr) (by edcs_addr)⟩)
    (fun i hi => by
      have := lt_of_lt_of_le hi hm.matchCard_le
      exact hposM _ (by edcs_addr) (by edcs_addr))
    (fun u' => by
      have := u'.isLt
      exact hL _ (by edcs_addr) (by edcs_addr))
    (fun v' => by
      have := v'.isLt
      exact hR _ (by edcs_addr) (by edcs_addr))
  have hmt_eq : memMatching P base mem' = memMatching P base mem := by
    ext ⟨u', v'⟩
    have := u'.isLt
    simp [memMatching, hL (aMatchL P base + u'.val) (by edcs_addr) (by edcs_addr)]
  have hpotE : memPotEpoch P base mem' = memPotEpoch P base mem := by
    unfold memPotEpoch
    rw [hscal sEpochTau (by decide) (by decide), hscal sEpochRem (by decide) (by decide)]
  exact
    { sub := hsub_y
      matchInv := hmatch_y
      matching_eq := hmt_eq
      potEpoch_eq := hpotE
      degHL_eq := fun u' => by
        have := u'.isLt
        exact hL _ (by edcs_addr) (by edcs_addr)
      degHR_eq := fun v' => by
        have := v'.isLt
        exact hR _ (by edcs_addr) (by edcs_addr)
      scanDegL_eq := fun u' => by
        have := u'.isLt
        exact hL _ (by edcs_addr) (by edcs_addr)
      scanDegR_eq := fun v' => by
        have := v'.isLt
        exact hR _ (by edcs_addr) (by edcs_addr) }

/-- Maintenance-potential difference identity when a graph-only edge operation changes only
`numG` while preserving all other maintenance scalars and degree/scan arrays. -/
theorem edcs_edge_op_potMaint_eq {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hscal : ∀ s, 11 ≤ s → s ≤ 20 → mem' (base + s) = mem (base + s))
    (hpres : EdgeOpPreserved P base mem mem') :
    memPotMaint P base mem' + P.kFlip * (P.beta + P.betaScan) *
      (mem (base + sNumG) - mem (base + sNumH)) =
    memPotMaint P base mem + P.kFlip * (P.beta + P.betaScan) *
      (mem' (base + sNumG) - mem (base + sNumH)) := by
  unfold memPotMaint
  rw [hscal sNumH (by decide) (by decide), hscal sOvLLen (by decide) (by decide),
    hscal sOvRLen (by decide) (by decide), hscal sScLLen (by decide) (by decide),
    hscal sScRLen (by decide) (by decide)]
  simp only [hpres.degHL_eq, hpres.degHR_eq, hpres.scanDegL_eq, hpres.scanDegR_eq]
  ring

/-- Derive the `memGraph` point update from a single-handle update of `memHandleEdge`. -/
theorem memGraph_update_of_memHandleEdge_update {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    {o : Option (Fin P.nL × Fin P.nR)} {b : Bool}
    (hhe : memHandleEdge P base mem' = Function.update (memHandleEdge P base mem) h o)
    (ho_eq : ∀ e, o = some e → e = (u, v))
    (hold_eq : ∀ e, memHandleEdge P base mem h = some e → e = (u, v))
    (hat_uv : (∃ h', memHandleEdge P base mem' h' = some (u, v)) ↔ b = true) :
    memGraph P base mem' = Function.update (memGraph P base mem) (u, v) b :=
  funext fun ⟨u', v'⟩ => by
    rcases eq_or_ne (u', v') (u, v) with heq | hne
    · cases heq
      rw [Function.update_self, memGraph, Bool.eq_iff_iff, decide_eq_true_eq]
      exact hat_uv
    · simp only [Function.update_of_ne hne, memGraph, hhe]
      congr 1
      apply propext
      refine ⟨fun ⟨h', hh'⟩ => ?_, fun ⟨h', hh'⟩ => ?_⟩
      · rcases eq_or_ne h' h with rfl | hne'
        · simp only [Function.update_self] at hh'
          exact absurd (ho_eq _ hh') hne
        · exact ⟨h', (Function.update_of_ne hne' _ _).symm.trans hh'⟩
      · rcases eq_or_ne h' h with rfl | hne'
        · exact absurd (hold_eq _ hh') hne
        · exact ⟨h', (Function.update_of_ne hne' _ _).trans hh'⟩

/-- Store `src` into edge array `ptrSlot ∈ [21, 35)` at handle `rH`, preserving `HdrInv`. -/
theorem exec_storeEdgeArr_step {P : Params} {w base ptrSlot aBase val : ℕ}
    {h : Fin P.maxEdges} {src : Fin 48} {x : Data 48}
    (hptr_lo : 21 ≤ ptrSlot) (hptr_hi : ptrSlot < 35)
    (hv_ptr : ptrSlotVal P base ptrSlot = aBase)
    (hsrc : src ≠ rPtr) (hb : x.regs rBase = base) (hh : x.regs rH = h.val)
    (hv : x.regs src = val) (hhdr : HdrInv P base x.mem)
    (hw : Fits w (P.wordBound base)) :
    ∃ y, ExecWithin w (storeArr ptrSlot rH src) x y 5 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → y.regs i = x.regs i) ∧
      HdrInv P base y.mem ∧
      y.mem (aBase + h.val) = val ∧
      (∀ a, a ≠ aBase + h.val → y.mem a = x.mem a) := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  have hptr_eq : x.mem (base + ptrSlot) = aBase := hhdr.ptr_eq hptr_lo (by omega) hv_ptr
  have haddr_eq : aBase = base + 64 + (ptrSlot - 21) * P.maxEdges :=
    hv_ptr.symm.trans (ptrSlotVal_edge P base hptr_lo hptr_hi).symm
  have hmul : (ptrSlot - 21 + 1) * P.maxEdges ≤ 14 * P.maxEdges :=
    Nat.mul_le_mul_right _ (by omega)
  have hr : (ptrSlot - 21 + 1) * P.maxEdges = (ptrSlot - 21) * P.maxEdges + P.maxEdges := by ring
  have hh_lt : h.val < P.maxEdges := h.isLt
  obtain ⟨y, e, by_, rry, my, fmy⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := ptrSlot) (idxVal := h.val) (val := val) (idx := rH) (src := src)
    (by decide) hsrc hb hh hv (hfit_sp.of_le (by edcs_addr))
    (by
      rw [hptr_eq, haddr_eq]
      exact hfit_sp.of_le (by edcs_addr))
  rw [hptr_eq] at my fmy
  have hhdr' : HdrInv P base y.mem := hhdr.of_eq fun a ha =>
    fmy a (by
      rw [haddr_eq]
      rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  exact ⟨y, e, by_, rry, hhdr', my, fmy⟩

/-- Instantiate `DLMemSpec` from `HdrInv` and layout ordering. -/
theorem edcs_dl_addrs_ok {P : Params}
    {w base headPtr prevPtr nextPtr cap hBase pBase nBase : ℕ} {mem : ℕ → ℕ}
    (hhdr : HdrInv P base mem) (hw : Fits w (P.wordBound base))
    (h1_lo : 21 ≤ headPtr) (h1_hi : headPtr ≤ 57) (h1_val : ptrSlotVal P base headPtr = hBase)
    (h2_lo : 21 ≤ prevPtr) (h2_hi : prevPtr ≤ 57) (h2_val : ptrSlotVal P base prevPtr = pBase)
    (h3_lo : 21 ≤ nextPtr) (h3_hi : nextPtr ≤ 57) (h3_val : ptrSlotVal P base nextPtr = nBase)
    (hp_lo : base + 64 ≤ pBase) (hpn_le : pBase + P.maxEdges ≤ nBase)
    (hnh_le : nBase + P.maxEdges ≤ hBase) (hh_hi : hBase + cap ≤ base + P.space) :
    DLMemSpec w base headPtr prevPtr nextPtr cap P.maxEdges hBase pBase nBase mem := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  refine ⟨hhdr.ptr_eq h1_lo h1_hi h1_val, hhdr.ptr_eq h2_lo h2_hi h2_val,
    hhdr.ptr_eq h3_lo h3_hi h3_val, fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
    fun _ _ _ _ => by omega, ?_, hfit_sp.of_le (by edcs_addr), hfit_sp.of_le (by edcs_addr),
    hfit_sp.of_le (by edcs_addr), by fits, by fits, by fits⟩
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;>
    exact ⟨fun _ _ => by omega, fun _ _ => ⟨by omega, by omega⟩⟩

/-! ## Handle-Allocation and `allocAndLinkGCode` Subroutines -/

private def allocHandleCode : Code .standard 48 :=
  .seq (loadHdr rVal sFreeTop)
    (.branch (.eq rVal rZero)
      (.seq (loadHdr rH sBump)
        (.seq (ram[ rVal ← rH + rOne ]) (storeHdr sBump rVal)))
      (.seq (ram[ rVal ← rVal - rOne ])
        (.seq (storeHdr sFreeTop rVal) (loadArr rH pFreeStack rVal))))

private def linkGCode : Code .standard 48 :=
  .seq (storeArr pUEnd rH rU)
    (.seq (storeArr pVEnd rH rV)
      (.seq (storeArr pAlive rH rOne)
        (.seq (storeArr pInH rH rZero)
          (.seq (storeArr pInM rH rZero)
            (.seq (dlInsertCode pHeadL pPrevL pNextL rU)
              (.seq (dlInsertCode pHeadR pPrevR pNextR rV)
                (.seq (loadHdr rVal sNumG)
                  (.seq (ram[ rVal ← rVal + rOne ]) (storeHdr sNumG rVal)))))))))

/-- Allocate a free handle into `rH` and link edge `(rU, rV)` into `G` (`≤ 125` steps), preserving
`HdrInv`, `PoolInv`, `SubgraphInv`, `MatchInv`, and updating `memHandleEdge`, `memGraph`, and
`numG` (`+ 1`). -/
def allocAndLinkGCode : Code .standard 48 :=
  .seq allocHandleCode linkGCode

private structure AllocHandlePost (P : Params) (base : ℕ) (mem mem' : ℕ → ℕ)
    (h : Fin P.maxEdges) : Prop where
  alive_h0 : mem (aAlive P base + h.val) = 0
  bump_mono : mem (base + sBump) ≤ mem' (base + sBump)
  bump_le : mem' (base + sBump) ≤ P.maxEdges
  freeTop_le : mem' (base + sFreeTop) ≤ mem' (base + sBump)
  h_lt_bump : h.val < mem' (base + sBump)
  freeStack_lt : ∀ i < mem' (base + sFreeTop),
    mem' (aFreeStack P base + i) < mem' (base + sBump)
  freeStack_nodup : ∀ i j, i < mem' (base + sFreeTop) → j < mem' (base + sFreeTop) →
    mem' (aFreeStack P base + i) = mem' (aFreeStack P base + j) → i = j
  free_iff_ne : ∀ h' : Fin P.maxEdges, h'.val < mem' (base + sBump) → h' ≠ h →
    (mem (aAlive P base + h'.val) = 0 ↔
      ∃ i < mem' (base + sFreeTop), mem' (aFreeStack P base + i) = h'.val)
  freeStack_ne_h : ∀ i < mem' (base + sFreeTop), mem' (aFreeStack P base + i) ≠ h.val
  frame : ∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → mem' a = mem a

private theorem exec_allocHandleCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem)
    (hfree : ∃ h₀ : Fin P.maxEdges, x.mem (aAlive P base + h₀.val) = 0) :
    ∃ (y : Data 48) (h : Fin P.maxEdges), ExecWithin w allocHandleCode x y 20 ∧
      y.regs rBase = base ∧ y.regs rH = h.val ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rH → y.regs i = x.regs i) ∧
      AllocHandlePost P base x.mem y.mem h := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  obtain ⟨x1, e1, m1, b1, rv1, rr1⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sFreeTop) (dst := rVal) (by decide) hb (hfit_sp.of_le (by edcs_addr))
  have h0_1 : x1.regs rZero = 0 := (rr1 rZero (by decide) (by decide)).trans h0
  have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide)).trans h1
  by_cases hft0 : x.mem (base + sFreeTop) = 0
  · -- Branch 1 (`freeTop = 0`): bump-allocate a fresh handle `h = bump`.
    have hcond : (Cond.eq rVal rZero).Holds x1 := by rw [Cond.holds_eq, rv1, hft0, h0_1]
    have hbump_lt : x.mem (base + sBump) < P.maxEdges := by
      obtain ⟨h₀, hh₀⟩ := hfree
      by_contra hge
      have hlt : h₀.val < x.mem (base + sBump) := by
        have := h₀.isLt
        omega
      obtain ⟨i, hi, _⟩ := (hp.free_iff h₀ hlt).mp hh₀
      omega
    let h : Fin P.maxEdges := ⟨x.mem (base + sBump), hbump_lt⟩
    have hal_h : x.mem (aAlive P base + h.val) = 0 := by
      rcases hp.alive_bool h with h0' | h1'
      · exact h0'
      · have := hp.alive_lt_bump h h1'
        dsimp only [h] at this
        omega
    obtain ⟨x2, e2, m2, b2, rh2, rr2⟩ := exec_loadHdr_step (w := w) (base := base)
      (slot := sBump) (dst := rH) (by decide) b1 (hfit_sp.of_le (by edcs_addr))
    rw [m1] at rh2
    have h1_2 : x2.regs rOne = 1 := (rr2 rOne (by decide) (by decide)).trans h1_1
    obtain ⟨_, y, e3, e4, by_, _, rry, mby, fmy⟩ := exec_addOne_storeHdr_step (w := w)
      (base := base) (slot := sBump) (v := x.mem (base + sBump)) (dst := rVal) (src := rH)
      (by decide) (by decide) b2 rh2 h1_2 (hfit_sp.of_le (by
        dsimp only [Params.space]
        omega))
      (hfit_sp.of_le (by edcs_addr))
    have hframe : ∀ a, a ≠ base + sBump → y.mem a = x.mem a :=
      fun a ha => (fmy a ha).trans ((congrFun m2 a).trans (congrFun m1 a))
    have hft_y : y.mem (base + sFreeTop) = 0 := (hframe _ (by edcs_addr)).trans hft0
    refine ⟨y, h, (e1.seq ((e2.seq (e3.seq e4)).branch_pos hcond)).mono (by omega), by_,
      (rry rH (by decide) (by decide)).trans rh2,
      fun i hi1 hi2 hi3 => (rry i hi1 hi2).trans ((rr2 i hi1 hi3).trans (rr1 i hi1 hi2)),
      ⟨hal_h, by omega, by omega, by omega, by
        dsimp only [h]
        omega,
       fun i hi => by omega, fun i _ hi => by omega, ?_, fun i hi => by omega,
       fun a ha _ => hframe a ha⟩⟩
    intro h' hlt' hne
    have hlt_old : h'.val < x.mem (base + sBump) := by
      have : h'.val ≠ x.mem (base + sBump) := fun heq => hne (Fin.ext heq)
      omega
    rw [hft_y]
    constructor
    · intro h0'
      obtain ⟨i, hi, _⟩ := (hp.free_iff h' hlt_old).mp h0'
      omega
    · rintro ⟨i, hi, _⟩
      omega
  · -- Branch 2 (`freeTop > 0`): pop a recycled handle from `freeStack`.
    have hnc : ¬(Cond.eq rVal rZero).Holds x1 := by
      rw [Cond.holds_eq, rv1, h0_1]
      omega
    have hft_pos : 1 ≤ x.mem (base + sFreeTop) := by omega
    set topIdx := x.mem (base + sFreeTop) - 1 with htop_def
    have htop_lt : topIdx < x.mem (base + sFreeTop) := by omega
    have hh_lt_bump : x.mem (aFreeStack P base + topIdx) < x.mem (base + sBump) :=
      hp.freeStack_lt topIdx htop_lt
    have hh_lt : x.mem (aFreeStack P base + topIdx) < P.maxEdges :=
      lt_of_lt_of_le hh_lt_bump hp.bump_le
    let h : Fin P.maxEdges := ⟨x.mem (aFreeStack P base + topIdx), hh_lt⟩
    have hal_h : x.mem (aAlive P base + h.val) = 0 :=
      (hp.free_iff h hh_lt_bump).mpr ⟨topIdx, htop_lt, rfl⟩
    have htop_lt_me : topIdx < P.maxEdges := by
      have hft := hp.freeTop_le
      have hbm := hp.bump_le
      omega
    obtain ⟨_, x3, e2, e3, b3, hrv3, rr3, mft3, fm3⟩ := exec_subOne_storeHdr_step (w := w)
      (base := base) (slot := sFreeTop) (v := x.mem (base + sFreeTop)) (dst := rVal) (src := rVal)
      (by decide) (by decide) b1 rv1 h1_1 (hfit_sp.of_le (by
        dsimp only [Params.space]
        omega))
      (hfit_sp.of_le (by edcs_addr))
    have hfs_ptr : x3.mem (base + pFreeStack) = aFreeStack P base := by
      rw [fm3 _ (by edcs_addr), m1]
      exact hhdr.hPtr pFreeStack (by decide) (by decide)
    obtain ⟨y, e4, my, by_, rhy, rry⟩ := exec_loadArr_step (w := w) (base := base)
      (ptrSlot := pFreeStack) (idxVal := topIdx) (dst := rH) (idx := rVal)
      (by decide) (by decide) b3 hrv3 (hfit_sp.of_le (by edcs_addr))
      (by
        rw [hfs_ptr]
        exact hfit_sp.of_le (by edcs_addr))
    have hframe : ∀ a, a ≠ base + sFreeTop → y.mem a = x.mem a :=
      fun a ha => (congrFun my a).trans ((fm3 a ha).trans (congrFun m1 a))
    have hfs_eq : ∀ i < P.maxEdges, y.mem (aFreeStack P base + i) = x.mem (aFreeStack P base + i) :=
      fun i _ => hframe _ (by edcs_addr)
    have hft_y : y.mem (base + sFreeTop) = topIdx := (congrFun my _).trans mft3
    have hbm_y : y.mem (base + sBump) = x.mem (base + sBump) := hframe _ (by edcs_addr)
    have rhy' : y.regs rH = h.val := by
      rw [rhy, hfs_ptr, fm3 _ (by edcs_addr), m1]
    refine ⟨y, h, (e1.seq ((e2.seq (e3.seq e4)).branch_neg hnc)).mono (by omega), by_, rhy',
      fun i hi1 hi2 hi3 => (rry i hi1 hi3).trans ((rr3 i hi1 hi2).trans (rr1 i hi1 hi2)),
      ⟨hal_h, hbm_y.ge, hbm_y.symm ▸ hp.bump_le,
       by
         have := hp.freeTop_le
         omega,
       hbm_y.symm ▸ hh_lt_bump, ?_, ?_, ?_, ?_, fun a _ ha => hframe a ha⟩⟩
    · intro i hi
      rw [hft_y] at hi
      rw [hbm_y, hfs_eq i (by omega)]
      exact hp.freeStack_lt i (by omega)
    · intro i j hi hj heq
      rw [hft_y] at hi hj
      rw [hfs_eq i (by omega), hfs_eq j (by omega)] at heq
      exact hp.freeStack_nodup i j (by omega) (by omega) heq
    · intro h' hlt' hne
      rw [hbm_y] at hlt'
      rw [hp.free_iff h' hlt']
      constructor
      · rintro ⟨i, hi, heq⟩
        have hine : i ≠ topIdx := by
          intro hEq
          subst hEq
          exact hne (Fin.ext heq.symm)
        exact ⟨i, by omega, (hfs_eq i (by omega)).trans heq⟩
      · rintro ⟨i, hi, heq⟩
        rw [hft_y] at hi
        exact ⟨i, by omega, (hfs_eq i (by omega)).symm.trans heq⟩
    · intro i hi heq
      rw [hft_y] at hi
      rw [hfs_eq i (by omega)] at heq
      have := hp.freeStack_nodup i topIdx (by omega) htop_lt heq
      omega

private theorem edcs_inactive_flag_eq {P : Params} {base aFlag : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges}
    (hal_h0 : mem (aAlive P base + h.val) = 0)
    (hflag_bool : ∀ h' : Fin P.maxEdges, mem (aFlag + h'.val) = 0 ∨ mem (aFlag + h'.val) = 1)
    (hflag_alive : ∀ h' : Fin P.maxEdges, mem (aFlag + h'.val) = 1 →
      mem (aAlive P base + h'.val) = 1)
    (hflag_h0 : mem' (aFlag + h.val) = 0)
    (hflag_ne : ∀ h' : Fin P.maxEdges, h' ≠ h → mem' (aFlag + h'.val) = mem (aFlag + h'.val)) :
    ∀ h' : Fin P.maxEdges, mem' (aFlag + h'.val) = mem (aFlag + h'.val) := by
  intro h'
  by_cases hne : h' = h
  · subst hne
    rw [hflag_h0]
    rcases hflag_bool h' with h0 | h1
    · exact h0.symm
    · exfalso
      have := hflag_alive h' h1
      omega
  · exact hflag_ne h' hne

private theorem exec_dlInsert_edcs {P : Params}
    {w base headPtr prevPtr nextPtr cap hBase pBase nBase v : ℕ}
    {vReg : Fin 48} {h : Fin P.maxEdges} {xs : List ℕ} {x : Data 48}
    (hv_ne : vReg ∉ [rPtr, rVal, rVal2])
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h.val) (hv_lt : v < cap)
    (hhdr : HdrInv P base x.mem) (hw : Fits w (P.wordBound base))
    (hp1_lo : 21 ≤ headPtr) (hp1_hi : headPtr ≤ 57) (hp1_val : ptrSlotVal P base headPtr = hBase)
    (hp2_lo : 21 ≤ prevPtr) (hp2_hi : prevPtr ≤ 57) (hp2_val : ptrSlotVal P base prevPtr = pBase)
    (hp3_lo : 21 ≤ nextPtr) (hp3_hi : nextPtr ≤ 57) (hp3_val : ptrSlotVal P base nextPtr = nBase)
    (hp_lo : base + 64 ≤ pBase) (hpn_le : pBase + P.maxEdges ≤ nBase)
    (hnh_le : nBase + P.maxEdges ≤ hBase) (hh_hi : hBase + cap ≤ base + P.space)
    (hxs_lt : ∀ k ∈ xs, k < P.maxEdges) (hnot : h.val ∉ xs)
    (hdl : DLChain (x.mem (hBase + v)) (fun k => x.mem (pBase + k))
      (fun k => x.mem (nBase + k)) xs) :
    ∃ y, ExecWithin w (dlInsertCode headPtr prevPtr nextPtr vReg) x y 32 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → y.regs i = x.regs i) ∧
      DLChain (y.mem (hBase + v)) (fun k => y.mem (pBase + k)) (fun k => y.mem (nBase + k))
        (h.val :: xs) ∧
      HdrInv P base y.mem ∧
      (∀ a, a ≠ hBase + v → a ≠ pBase + h.val → a ≠ nBase + h.val →
        (∀ y₀ ys, xs = y₀ :: ys → a ≠ pBase + y₀) → y.mem a = x.mem a) ∧
      (∀ a, a ≠ hBase + v → ¬(pBase ≤ a ∧ a < nBase + P.maxEdges) → y.mem a = x.mem a) := by
  have hmem := edcs_dl_addrs_ok hhdr hw hp1_lo hp1_hi hp1_val hp2_lo hp2_hi hp2_val
    hp3_lo hp3_hi hp3_val hp_lo hpn_le hnh_le hh_hi
  obtain ⟨y, e, by_, rry, hdl', fm⟩ := exec_dlInsertCode hv_ne hb h0 h1 hv_reg
    hh_reg hv_lt h.isLt hmem hxs_lt hnot hdl
  have hfm_out : ∀ a, a ≠ hBase + v → ¬(pBase ≤ a ∧ a < nBase + P.maxEdges) →
      y.mem a = x.mem a := fun a ha1 ha2 => by
    have := h.isLt
    exact fm a ha1 (by omega) (by omega) fun y₀ ys heq => by
      have := hxs_lt y₀ (heq ▸ List.mem_cons_self)
      omega
  exact ⟨y, e, by_, rry, hdl', hhdr.of_eq fun a ha =>
    hfm_out a (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), fm, hfm_out⟩

private theorem pool_list_free_handle {P : Params} {base aEnd aHead aPrev aNext w₀ : ℕ}
    {mem mem' : ℕ → ℕ} {h : Fin P.maxEdges}
    (hlist : ∃ xs, DLChain (mem (aHead + w₀)) (fun k => mem (aPrev + k))
        (fun k => mem (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w₀)
    (hal_h0 : mem (aAlive P base + h.val) = 0)
    (hhead : mem' (aHead + w₀) = mem (aHead + w₀))
    (hprev : ∀ k < P.maxEdges, mem' (aPrev + k) = mem (aPrev + k))
    (hnext : ∀ k < P.maxEdges, mem' (aNext + k) = mem (aNext + k)) :
    ∃ xs, DLChain (mem' (aHead + w₀)) (fun k => mem' (aPrev + k))
        (fun k => mem' (aNext + k)) xs ∧
      (∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w₀) ∧
      (∀ k ∈ xs, k < P.maxEdges) ∧ h.val ∉ xs := by
  obtain ⟨xs, hdl, hmem⟩ := hlist
  have hlt : ∀ k ∈ xs, k < P.maxEdges := fun k hk => by
    obtain ⟨h', rfl, _⟩ := (hmem k).mp hk
    exact h'.isLt
  have hnot : h.val ∉ xs := fun hm => by
    obtain ⟨h', heq, hal', _⟩ := (hmem h.val).mp hm
    have : h' = h := Fin.ext heq
    subst this
    omega
  exact ⟨xs, hdl.of_mem_eq hhead (fun k hk => hprev k (hlt k hk)) (fun k hk => hnext k (hlt k hk)),
    hmem, hlt, hnot⟩

private theorem pool_list_cons_preserve {P : Params} {base cap aEnd aHead aPrev aNext : ℕ}
    {mem mem' : ℕ → ℕ} {h : Fin P.maxEdges} {w₀ : Fin cap} {xs₀ : List ℕ}
    (hlist : ∀ w : Fin cap, ∃ xs,
      DLChain (mem (aHead + w.val)) (fun k => mem (aPrev + k)) (fun k => mem (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w.val)
    (hmem₀ : ∀ k, k ∈ xs₀ ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
      mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w₀.val)
    (hdl_y : DLChain (mem' (aHead + w₀.val))
      (fun k => mem' (aPrev + k)) (fun k => mem' (aNext + k)) (h.val :: xs₀))
    (hal_h0 : mem (aAlive P base + h.val) = 0)
    (hy_al : mem' (aAlive P base + h.val) = 1)
    (hy_end : mem' (aEnd + h.val) = w₀.val)
    (hy_al_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aAlive P base + h'.val) = mem (aAlive P base + h'.val))
    (hy_end_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aEnd + h'.val) = mem (aEnd + h'.val))
    (hhead_ne : ∀ w' : Fin cap, w' ≠ w₀ → mem' (aHead + w'.val) = mem (aHead + w'.val))
    (hprev_ne : ∀ k < P.maxEdges, k ≠ h.val → k ∉ xs₀ →
      mem' (aPrev + k) = mem (aPrev + k))
    (hnext_ne : ∀ k < P.maxEdges, k ≠ h.val →
      mem' (aNext + k) = mem (aNext + k)) :
    ∀ w' : Fin cap, ∃ xs,
      DLChain (mem' (aHead + w'.val)) (fun k => mem' (aPrev + k)) (fun k => mem' (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem' (aAlive P base + h'.val) = 1 ∧ mem' (aEnd + h'.val) = w'.val := by
  intro w'
  rcases eq_or_ne w' w₀ with rfl | hne
  · refine ⟨h.val :: xs₀, hdl_y, fun k => ?_⟩
    rw [List.mem_cons, hmem₀ k]
    constructor
    · rintro (rfl | ⟨h', rfl, hal', hw'⟩)
      · exact ⟨h, rfl, hy_al, hy_end⟩
      · have hne_h : h' ≠ h := fun heq => by
          subst heq
          omega
        exact ⟨h', rfl, (hy_al_ne h' hne_h).trans hal', (hy_end_ne h' hne_h).trans hw'⟩
    · rintro ⟨h', rfl, hal', hw'⟩
      rcases eq_or_ne h' h with rfl | hne_h
      · exact Or.inl rfl
      · rw [hy_al_ne h' hne_h] at hal'
        rw [hy_end_ne h' hne_h] at hw'
        exact Or.inr ⟨h', rfl, hal', hw'⟩
  · obtain ⟨xs, hdl, hmem⟩ := hlist w'
    have hxs_disj : ∀ k ∈ xs, k < P.maxEdges ∧ k ≠ h.val ∧ k ∉ xs₀ := fun k hk => by
      obtain ⟨h', rfl, hal', hw'⟩ := (hmem k).mp hk
      refine ⟨h'.isLt, fun heq => ?_, fun hm => ?_⟩
      · have : h' = h := Fin.ext heq
        subst this
        omega
      · obtain ⟨h'', heq, _, hw''⟩ := (hmem₀ h'.val).mp hm
        have : h'' = h' := Fin.ext heq
        subst this
        exact hne (Fin.ext (hw'.symm.trans hw''))
    refine ⟨xs, hdl.of_mem_eq (hhead_ne w' hne)
      (fun k hk => hprev_ne k (hxs_disj k hk).1 (hxs_disj k hk).2.1 (hxs_disj k hk).2.2)
      (fun k hk => hnext_ne k (hxs_disj k hk).1 (hxs_disj k hk).2.1), fun k => ?_⟩
    rw [hmem k]
    constructor
    · rintro ⟨h', rfl, hal', hw'⟩
      have hne_h : h' ≠ h := fun heq => by
        subst heq
        omega
      exact ⟨h', rfl, (hy_al_ne h' hne_h).trans hal', (hy_end_ne h' hne_h).trans hw'⟩
    · rintro ⟨h', rfl, hal', hw'⟩
      rcases eq_or_ne h' h with rfl | hne_h
      · rw [hy_end] at hw'
        exact absurd (Fin.ext hw'.symm) hne
      · rw [hy_al_ne h' hne_h] at hal'
        rw [hy_end_ne h' hne_h] at hw'
        exact ⟨h', rfl, hal', hw'⟩

private structure AllocAndLinkPost (P : Params) (base : ℕ) (mem mem' : ℕ → ℕ)
    (h : Fin P.maxEdges) (u : Fin P.nL) (v : Fin P.nR) : Prop where
  sub : SubgraphInv P base mem'
  matchInv : MatchInv P base mem'
  handle_none : memHandleEdge P base mem h = none
  handle_upd : memHandleEdge P base mem' =
    Function.update (memHandleEdge P base mem) h (some (u, v))
  graph_upd : memGraph P base mem' = Function.update (memGraph P base mem) (u, v) true
  matching_eq : memMatching P base mem' = memMatching P base mem
  potMaint_eq : memPotMaint P base mem' =
    memPotMaint P base mem + P.kFlip * (P.beta + P.betaScan)
  potEpoch_eq : memPotEpoch P base mem' = memPotEpoch P base mem

private theorem allocAndLinkG_post_invs {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    (hp : PoolInv P base mem) (hsub : SubgraphInv P base mem) (hm : MatchInv P base mem)
    (hal_h0 : mem (aAlive P base + h.val) = 0)
    (hy_u : mem' (aUEnd P base + h.val) = u.val)
    (hy_v : mem' (aVEnd P base + h.val) = v.val)
    (hy_al : mem' (aAlive P base + h.val) = 1)
    (hy_inH : mem' (aInH P base + h.val) = 0)
    (hy_inM : mem' (aInM P base + h.val) = 0)
    (mngy : mem' (base + sNumG) = mem (base + sNumG) + 1)
    (hframe_all : ∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → a ≠ base + sNumG →
      a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
      a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
      ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
      a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val →
      mem' a = mem a) :
    AllocAndLinkPost P base mem mem' h u v := by
  have hreg := edcs_edge_frame_regions (P := P) (base := base) (ft := 0) (h := h) (u := u) (v := v)
    (Nat.zero_lt_of_lt h.isLt)
    (fun a h1 h2 h3 h4 h5 h6 h7 h8 _ h10 h11 h12 =>
      hframe_all a h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 h12)
  have hy_inH_eq := edcs_inactive_flag_eq (P := P) (base := base) (aFlag := aInH P base)
    hal_h0 hsub.inH_bool hsub.inH_alive hy_inH hreg.inH_ne
  have hy_inM_eq := edcs_inactive_flag_eq (P := P) (base := base) (aFlag := aInM P base)
    hal_h0 hm.inM_bool hm.inM_alive hy_inM hreg.inM_ne
  have hinH_h0 : mem (aInH P base + h.val) = 0 := (hy_inH_eq h).symm.trans hy_inH
  have hinM_h0 : mem (aInM P base + h.val) = 0 := (hy_inM_eq h).symm.trans hy_inM
  have hpres := edcs_edge_op_sub_match_pot hp hsub hm hinH_h0 hinM_h0 hreg.scalars
    hy_inH_eq hy_inM_eq hreg.alive_ne hreg.uEnd_ne hreg.vEnd_ne
    hreg.posH hreg.posM hreg.left hreg.right
  have hhe_none : memHandleEdge P base mem h = none := by simp [memHandleEdge, hal_h0]
  have hhe_upd : memHandleEdge P base mem' =
      Function.update (memHandleEdge P base mem) h (some (u, v)) :=
    funext fun h' => by
      rcases eq_or_ne h' h with rfl | hne
      · simp only [Function.update_self]
        exact (memHandleEdge_eq_some_iff h' u v).mpr ⟨hy_al, hy_u, hy_v⟩
      · simp only [Function.update_of_ne hne, memHandleEdge, hreg.alive_ne h' hne,
          hreg.uEnd_ne h' hne, hreg.vEnd_ne h' hne]
  have hgr_upd : memGraph P base mem' = Function.update (memGraph P base mem) (u, v) true :=
    memGraph_update_of_memHandleEdge_update hhe_upd (fun _ heq => (Option.some.inj heq).symm)
      (fun _ heq => nomatch hhe_none.symm.trans heq)
      ⟨fun _ => rfl, fun _ => ⟨h, hhe_upd ▸ Function.update_self h _ _⟩⟩
  have hnh_le_ng : mem (base + sNumH) ≤ mem (base + sNumG) := by
    rw [hsub.numH_eq, hp.numG_eq]
    exact Finset.card_le_card fun h' hh' =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub.inH_alive h' (Finset.mem_filter.mp hh').2⟩
  have hpotM : memPotMaint P base mem' =
      memPotMaint P base mem + P.kFlip * (P.beta + P.betaScan) := by
    have hdiff := edcs_edge_op_potMaint_eq hreg.scalars hpres
    rw [mngy, show mem (base + sNumG) + 1 - mem (base + sNumH) =
        (mem (base + sNumG) - mem (base + sNumH)) + 1 by omega] at hdiff
    have hr : P.kFlip * (P.beta + P.betaScan) * ((mem (base + sNumG) - mem (base + sNumH)) + 1) =
        P.kFlip * (P.beta + P.betaScan) * (mem (base + sNumG) - mem (base + sNumH)) +
          P.kFlip * (P.beta + P.betaScan) := by ring
    omega
  exact ⟨hpres.sub, hpres.matchInv, hhe_none, hhe_upd, hgr_upd, hpres.matching_eq, hpotM,
    hpres.potEpoch_eq⟩

private theorem exec_linkG_raw {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x1 : Data 48} {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    {xsL xsR : List ℕ}
    (b1 : x1.regs rBase = base) (h0_1 : x1.regs rZero = 0) (h1_1 : x1.regs rOne = 1)
    (rh1 : x1.regs rH = h.val) (hu1 : x1.regs rU = u.val) (hv1 : x1.regs rV = v.val)
    (hhdr1 : HdrInv P base x1.mem)
    (hxsL_lt : ∀ k ∈ xsL, k < P.maxEdges) (hnotL : h.val ∉ xsL)
    (hdlL1 : DLChain (x1.mem (aHeadL P base + u.val))
      (fun k => x1.mem (aPrevL P base + k)) (fun k => x1.mem (aNextL P base + k)) xsL)
    (hxsR_lt : ∀ k ∈ xsR, k < P.maxEdges) (hnotR : h.val ∉ xsR)
    (hdlR1 : DLChain (x1.mem (aHeadR P base + v.val))
      (fun k => x1.mem (aPrevR P base + k)) (fun k => x1.mem (aNextR P base + k)) xsR)
    (hng_lt : x1.mem (base + sNumG) < P.maxEdges) :
    ∃ y : Data 48, ExecWithin w linkGCode x1 y 105 ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → y.regs i = x1.regs i) ∧
      y.mem (aUEnd P base + h.val) = u.val ∧
      y.mem (aVEnd P base + h.val) = v.val ∧
      y.mem (aAlive P base + h.val) = 1 ∧
      y.mem (aInH P base + h.val) = 0 ∧
      y.mem (aInM P base + h.val) = 0 ∧
      y.mem (base + sNumG) = x1.mem (base + sNumG) + 1 ∧
      DLChain (y.mem (aHeadL P base + u.val))
        (fun k => y.mem (aPrevL P base + k)) (fun k => y.mem (aNextL P base + k)) (h.val :: xsL) ∧
      DLChain (y.mem (aHeadR P base + v.val))
        (fun k => y.mem (aPrevR P base + k)) (fun k => y.mem (aNextR P base + k)) (h.val :: xsR) ∧
      (∀ a, a ≠ base + sNumG → a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
        a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
        a ≠ aHeadL P base + u.val → a ≠ aPrevL P base + h.val → a ≠ aNextL P base + h.val →
        (∀ y₀ ys, xsL = y₀ :: ys → a ≠ aPrevL P base + y₀) →
        a ≠ aHeadR P base + v.val → a ≠ aPrevR P base + h.val → a ≠ aNextR P base + h.val →
        (∀ y₀ ys, xsR = y₀ :: ys → a ≠ aPrevR P base + y₀) →
        y.mem a = x1.mem a) := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  have hh_lt : h.val < P.maxEdges := h.isLt
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  -- Phase 1: Write edge-record fields `(uEnd, vEnd, alive, inH, inM)` at handle `h`.
  obtain ⟨x2, e2, b2, rr2, hhdr2, mu2, fm2⟩ := exec_storeEdgeArr_step (ptrSlot := pUEnd)
    (aBase := aUEnd P base) (by decide) (by decide) rfl (by decide) b1 rh1 hu1 hhdr1 hw
  obtain ⟨x3, e3, b3, rr3, hhdr3, mv3, fm3⟩ := exec_storeEdgeArr_step (ptrSlot := pVEnd)
    (aBase := aVEnd P base) (by decide) (by decide) rfl (by decide) b2
    ((rr2 rH (by decide)).trans rh1) ((rr2 rV (by decide)).trans hv1) hhdr2 hw
  obtain ⟨x4, e4, b4, rr4, hhdr4, mal4, fm4⟩ := exec_storeEdgeArr_step (ptrSlot := pAlive)
    (aBase := aAlive P base) (by decide) (by decide) rfl (by decide) b3
    ((rr3 rH (by decide)).trans ((rr2 rH (by decide)).trans rh1))
    ((rr3 rOne (by decide)).trans ((rr2 rOne (by decide)).trans h1_1)) hhdr3 hw
  obtain ⟨x5, e5, b5, rr5, hhdr5, mih5, fm5⟩ := exec_storeEdgeArr_step (ptrSlot := pInH)
    (aBase := aInH P base) (by decide) (by decide) rfl (by decide) b4
    ((rr4 rH (by decide)).trans ((rr3 rH (by decide)).trans ((rr2 rH (by decide)).trans rh1)))
    ((rr4 rZero (by decide)).trans ((rr3 rZero (by decide)).trans
      ((rr2 rZero (by decide)).trans h0_1))) hhdr4 hw
  obtain ⟨x6, e6, b6, rr6, hhdr6, mim6, fm6⟩ := exec_storeEdgeArr_step (ptrSlot := pInM)
    (aBase := aInM P base) (by decide) (by decide) rfl (by decide) b5
    ((rr5 rH (by decide)).trans ((rr4 rH (by decide)).trans
      ((rr3 rH (by decide)).trans ((rr2 rH (by decide)).trans rh1))))
    ((rr5 rZero (by decide)).trans ((rr4 rZero (by decide)).trans
      ((rr3 rZero (by decide)).trans ((rr2 rZero (by decide)).trans h0_1)))) hhdr5 hw
  have hrr6 : ∀ i : Fin 48, i ≠ rPtr → x6.regs i = x1.regs i := fun i hi =>
    (rr6 i hi).trans ((rr5 i hi).trans ((rr4 i hi).trans ((rr3 i hi).trans (rr2 i hi))))
  have hfm6 : ∀ a, a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
      a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
      x6.mem a = x1.mem a := fun a h1 h2 h3 h4 h5 =>
    (fm6 a h5).trans ((fm5 a h4).trans ((fm4 a h3).trans ((fm3 a h2).trans (fm2 a h1))))
  -- Phase 2: Prepend `h` onto both `G`-adjacency lists and increment `numG`.
  have hdlL6 := hdlL1.of_mem_eq
    (hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun k hk => by
      have := hxsL_lt k hk
      exact hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
    (fun k hk => by
      have := hxsL_lt k hk
      exact hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr))
  obtain ⟨x7, e7, b7, rr7, hdlL7, hhdr7, fm7, hfm7_out⟩ := exec_dlInsert_edcs (P := P)
    (headPtr := pHeadL) (prevPtr := pPrevL) (nextPtr := pNextL) (cap := P.nL)
    (hBase := aHeadL P base) (pBase := aPrevL P base) (nBase := aNextL P base) (vReg := rU)
    (by decide) b6 ((hrr6 rZero (by decide)).trans h0_1)
    ((hrr6 rOne (by decide)).trans h1_1) ((hrr6 rU (by decide)).trans hu1)
    ((hrr6 rH (by decide)).trans rh1) u.isLt hhdr6 hw
    (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) hxsL_lt hnotL hdlL6
  have hdlR7 := hdlR1.of_mem_eq
    ((hfm7_out _ (by edcs_addr) (by edcs_addr)).trans
      (hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)))
    (fun k hk => by
      have := hxsR_lt k hk
      exact (hfm7_out _ (by edcs_addr) (by edcs_addr)).trans
        (hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)))
    (fun k hk => by
      have := hxsR_lt k hk
      exact (hfm7_out _ (by edcs_addr) (by edcs_addr)).trans
        (hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)))
  obtain ⟨x8, e8, b8, rr8, hdlR8, _, fm8, hfm8_out⟩ := exec_dlInsert_edcs (P := P)
    (headPtr := pHeadR) (prevPtr := pPrevR) (nextPtr := pNextR) (cap := P.nR)
    (hBase := aHeadR P base) (pBase := aPrevR P base) (nBase := aNextR P base) (vReg := rV)
    (by decide) b7
    ((rr7 rZero (by decide) (by decide) (by decide)).trans ((hrr6 rZero (by decide)).trans h0_1))
    ((rr7 rOne (by decide) (by decide) (by decide)).trans ((hrr6 rOne (by decide)).trans h1_1))
    ((rr7 rV (by decide) (by decide) (by decide)).trans ((hrr6 rV (by decide)).trans hv1))
    ((rr7 rH (by decide) (by decide) (by decide)).trans ((hrr6 rH (by decide)).trans rh1))
    v.isLt hhdr7 hw
    (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) hxsR_lt hnotR hdlR7
  have hng_x8 : x8.mem (base + sNumG) = x1.mem (base + sNumG) :=
    (hfm8_out _ (by edcs_addr) (by edcs_addr)).trans
      ((hfm7_out _ (by edcs_addr) (by edcs_addr)).trans
        (hfm6 _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)))
  have h1_8 : x8.regs rOne = 1 :=
    (rr8 rOne (by decide) (by decide) (by decide)).trans
      ((rr7 rOne (by decide) (by decide) (by decide)).trans ((hrr6 rOne (by decide)).trans h1_1))
  obtain ⟨y, e9, _, _, rry, mngy, fmy⟩ := exec_load_modify_storeHdr_step (w := w) (base := base)
    (slot := sNumG) (v := x1.mem (base + sNumG)) (v' := x1.mem (base + sNumG) + 1)
    (c := ram[ rVal ← rVal + rOne ]) (dst := rVal) (by decide) (by decide) b8 hng_x8
    (hfit_sp.of_le (by edcs_addr)) fun _ hv rr =>
      exec_addOne_step hv ((rr rOne (by decide) (by decide)).trans h1_8)
        (hfit_sp.of_le (by
          dsimp only [sNumG] at hng_lt
          edcs_addr))
  -- Phase 3: Re-check stored edge fields and doubly-linked chains against the final frame.
  have he_exec : ExecWithin w linkGCode x1 y 105 :=
    (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq e9))))))).mono (by omega)
  clear e2 e3 e4 e5 e6 e7 e8 e9
  have htail : ∀ a, a ≠ base + sNumG → a ≠ aHeadR P base + v.val →
      ¬(aPrevR P base ≤ a ∧ a < aNextR P base + P.maxEdges) →
      a ≠ aHeadL P base + u.val → ¬(aPrevL P base ≤ a ∧ a < aNextL P base + P.maxEdges) →
      y.mem a = x6.mem a := fun a h1 h2 h3 h4 h5 =>
    (fmy a h1).trans ((hfm8_out a h2 h3).trans (hfm7_out a h4 h5))
  have hdlL_y := hdlL7.of_mem_eq
    ((fmy _ (by edcs_addr)).trans (hfm8_out _ (by edcs_addr) (by edcs_addr)))
    (fun k hk => by
      have hk_lt : k < P.maxEdges := by
        rcases List.mem_cons.mp hk with rfl | hm
        · exact hh_lt
        · exact hxsL_lt _ hm
      exact (fmy _ (by edcs_addr)).trans (hfm8_out _ (by edcs_addr) (by edcs_addr)))
    (fun k hk => by
      have hk_lt : k < P.maxEdges := by
        rcases List.mem_cons.mp hk with rfl | hm
        · exact hh_lt
        · exact hxsL_lt _ hm
      exact (fmy _ (by edcs_addr)).trans (hfm8_out _ (by edcs_addr) (by edcs_addr)))
  have hdlR_y := hdlR8.of_mem_eq (fmy _ (by edcs_addr))
    (fun _ _ => fmy _ (by edcs_addr)) (fun _ _ => fmy _ (by edcs_addr))
  refine ⟨y, he_exec, fun i hi1 hi2 hi3 =>
      (rry i hi1 hi2).trans ((rr8 i hi1 hi2 hi3).trans ((rr7 i hi1 hi2 hi3).trans (hrr6 i hi1))),
    (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
      ((fm6 _ (by edcs_addr)).trans ((fm5 _ (by edcs_addr)).trans
        ((fm4 _ (by edcs_addr)).trans ((fm3 _ (by edcs_addr)).trans mu2)))),
    (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
      ((fm6 _ (by edcs_addr)).trans ((fm5 _ (by edcs_addr)).trans
        ((fm4 _ (by edcs_addr)).trans mv3))),
    (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
      ((fm6 _ (by edcs_addr)).trans ((fm5 _ (by edcs_addr)).trans mal4)),
    (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
      ((fm6 _ (by edcs_addr)).trans mih5),
    (htail _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)).trans
      mim6,
    mngy, hdlL_y, hdlR_y,
    fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
      (fmy a h1).trans ((fm8 a h11 h12 h13 h14).trans ((fm7 a h7 h8 h9 h10).trans
        (hfm6 a h2 h3 h4 h5 h6)))⟩

/-- Execution certificate for `allocAndLinkGCode`: allocates a free handle `h` and links non-present
edge `(u, v)` into `G` in `≤ 125` `Basis.standard` steps while preserving `HdrInv`, `PoolInv`,
`SubgraphInv`, and `MatchInv`. -/
theorem exec_allocAndLinkGCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} {u : Fin P.nL} {v : Fin P.nR}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hu : x.regs rU = u.val) (hv : x.regs rV = v.val)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem)
    (hsub : SubgraphInv P base x.mem) (hm : MatchInv P base x.mem)
    (hnotG : memGraph P base x.mem (u, v) = false)
    (hfree : ∃ h₀ : Fin P.maxEdges, x.mem (aAlive P base + h₀.val) = 0) :
    ∃ (y : Data 48) (h : Fin P.maxEdges), ExecWithin w allocAndLinkGCode x y 125 ∧
      y.regs rBase = base ∧ y.regs rH = h.val ∧ y.regs rU = u.val ∧ y.regs rV = v.val ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      memHandleEdge P base x.mem h = none ∧
      HdrInv P base y.mem ∧ PoolInv P base y.mem ∧ SubgraphInv P base y.mem ∧
      MatchInv P base y.mem ∧
      memHandleEdge P base y.mem = Function.update (memHandleEdge P base x.mem) h (some (u, v)) ∧
      memGraph P base y.mem = Function.update (memGraph P base x.mem) (u, v) true ∧
      memMatching P base y.mem = memMatching P base x.mem ∧
      y.mem (aInH P base + h.val) = 0 ∧
      y.mem (base + sNumG) = x.mem (base + sNumG) + 1 ∧
      memPotMaint P base y.mem = memPotMaint P base x.mem + P.kFlip * (P.beta + P.betaScan) ∧
      memPotEpoch P base y.mem = memPotEpoch P base x.mem ∧
      (∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → a ≠ base + sNumG →
        a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
        a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
        ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
        a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val →
        y.mem a = x.mem a) := by
  -- Phase 1: Allocate handle `h` from `freeStack` or `bump`.
  obtain ⟨x1, h, e1, b1, rh1, rr1, halloc⟩ := exec_allocHandleCode hw hb h0 h1 hhdr hp hfree
  have hu1 : x1.regs rU = u.val := (rr1 rU (by decide) (by decide) (by decide)).trans hu
  have hv1 : x1.regs rV = v.val := (rr1 rV (by decide) (by decide) (by decide)).trans hv
  have h0_1 : x1.regs rZero = 0 := (rr1 rZero (by decide) (by decide) (by decide)).trans h0
  have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide) (by decide)).trans h1
  have hhdr1 : HdrInv P base x1.mem := hhdr.of_eq fun a ha =>
    halloc.frame a (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> edcs_addr)
      (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> edcs_addr)
  have hh_lt : h.val < P.maxEdges := h.isLt
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  have hbm_le := halloc.bump_le
  have hft_le := halloc.freeTop_le
  obtain ⟨xsL, hdlL1, hmemL, hxsL_lt, hnotL⟩ := pool_list_free_handle (hp.listL u) halloc.alive_h0
    (halloc.frame _ (by edcs_addr) (by edcs_addr))
    (fun _ _ => halloc.frame _ (by edcs_addr) (by edcs_addr))
    (fun _ _ => halloc.frame _ (by edcs_addr) (by edcs_addr))
  obtain ⟨xsR, hdlR1, hmemR, hxsR_lt, hnotR⟩ := pool_list_free_handle (hp.listR v) halloc.alive_h0
    (halloc.frame _ (by edcs_addr) (by edcs_addr))
    (fun _ _ => halloc.frame _ (by edcs_addr) (by edcs_addr))
    (fun _ _ => halloc.frame _ (by edcs_addr) (by edcs_addr))
  have hng1 : x1.mem (base + sNumG) = x.mem (base + sNumG) :=
    halloc.frame _ (by edcs_addr) (by edcs_addr)
  have hng_lt : x1.mem (base + sNumG) < P.maxEdges := by
    rw [hng1, hp.numG_eq]
    have hnot : h ∉ Finset.univ.filter (fun h' : Fin P.maxEdges =>
      x.mem (aAlive P base + h'.val) = 1) := by simp [halloc.alive_h0]
    have hss : Finset.univ.filter (fun h' : Fin P.maxEdges => x.mem (aAlive P base + h'.val) = 1) ⊂
        Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq => hnot (heq.symm ▸ Finset.mem_univ h)⟩
    simpa using Finset.card_lt_card hss
  -- Phase 2: Link `(u, v)` into `G` and establish the combined memory frame.
  obtain ⟨y, e2, hreg_keep, hy_u, hy_v, hy_al, hy_inH, hy_inM, mngy, hdlL_y, hdlR_y, fmy⟩ :=
    exec_linkG_raw hw b1 h0_1 h1_1 rh1 hu1 hv1 hhdr1 hxsL_lt hnotL hdlL1 hxsR_lt hnotR hdlR1 hng_lt
  rw [hng1] at mngy
  have he_exec : ExecWithin w allocAndLinkGCode x y 125 := (e1.seq e2).mono (by omega)
  clear e1 e2
  have hnot_hd {arr : ℕ} {ls : List ℕ} (hlt : ∀ k ∈ ls, k < P.maxEdges) {a : ℕ}
      (hout : a < arr ∨ arr + P.maxEdges ≤ a) : ∀ y₀ ys, ls = y₀ :: ys → a ≠ arr + y₀ :=
    fun y₀ _ heq => by
      have := hlt y₀ (heq ▸ List.mem_cons_self)
      omega
  have hup_a : ∀ a, a ≠ base + sNumG → a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
      a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
      ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) → a ≠ aHeadL P base + u.val →
      a ≠ aHeadR P base + v.val → y.mem a = x1.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
    dsimp only [aPrevL, aPosHL] at h7
    exact fmy a h1 h2 h3 h4 h5 h6 h8 (by edcs_addr) (by edcs_addr)
      (hnot_hd hxsL_lt (by edcs_addr)) h9 (by edcs_addr) (by edcs_addr)
      (hnot_hd hxsR_lt (by edcs_addr))
  have hframe_all : ∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → a ≠ base + sNumG →
      a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
      a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
      ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
      a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val →
      y.mem a = x.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    (hup_a a h3 h4 h5 h6 h7 h8 h9 h10 h11).trans (halloc.frame a h1 h2)
  -- Phase 3: Re-establish `HdrInv` and `PoolInv`.
  have hreg := edcs_edge_frame_regions (P := P) (base := base) (ft := 0) (h := h) (u := u) (v := v)
    (Nat.zero_lt_of_lt h.isLt)
    (fun a h1 h2 h3 h4 h5 h6 h7 h8 _ h10 h11 h12 =>
      hframe_all a h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 h12)
  have hhdr_y : HdrInv P base y.mem := hhdr.of_eq hreg.hdr
  have hbm_y : y.mem (base + sBump) = x1.mem (base + sBump) :=
    hup_a _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
  have hft_y : y.mem (base + sFreeTop) = x1.mem (base + sFreeTop) :=
    hup_a _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
  have hfs_y : ∀ i < P.maxEdges, y.mem (aFreeStack P base + i) = x1.mem (aFreeStack P base + i) :=
    fun i hi => hup_a _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
      (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
  have hpool_y : PoolInv P base y.mem := by
    refine ⟨hbm_y.symm ▸ hbm_le, hbm_y.symm ▸ hft_y.symm ▸ hft_le,
      fun i hi => hbm_y.symm ▸ (hfs_y i (by omega)).symm ▸ halloc.freeStack_lt i (hft_y ▸ hi),
      fun i j hi hj heq => halloc.freeStack_nodup i j (hft_y ▸ hi) (hft_y ▸ hj)
        ((hfs_y i (by omega)).symm.trans (heq.trans (hfs_y j (by omega)))),
      fun h' => by
        rcases eq_or_ne h' h with rfl | hne
        · exact Or.inr hy_al
        · exact (hreg.alive_ne h' hne).symm ▸ hp.alive_bool h',
      fun h' ha' => by
        rw [hbm_y]
        rcases eq_or_ne h' h with rfl | hne
        · exact halloc.h_lt_bump
        · exact lt_of_lt_of_le (hp.alive_lt_bump h' (hreg.alive_ne h' hne ▸ ha')) halloc.bump_mono,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h' hlt'
      rw [hbm_y] at hlt'
      rcases eq_or_ne h' h with rfl | hne
      · rw [hy_al]
        exact ⟨fun hc => by omega, fun ⟨i, hi, heq⟩ =>
          absurd ((hfs_y i (by omega)).symm.trans heq) (halloc.freeStack_ne_h i (hft_y ▸ hi))⟩
      · rw [hreg.alive_ne h' hne, halloc.free_iff_ne h' hlt' hne, hft_y]
        exact ⟨fun ⟨i, hi, heq⟩ => ⟨i, hi, (hfs_y i (by omega)).trans heq⟩,
          fun ⟨i, hi, heq⟩ => ⟨i, hi, (hfs_y i (by omega)).symm.trans heq⟩⟩
    · intro h' ha'
      rcases eq_or_ne h' h with rfl | hne
      · exact ⟨hy_u.symm ▸ u.isLt, hy_v.symm ▸ v.isLt⟩
      · rw [hreg.uEnd_ne h' hne, hreg.vEnd_ne h' hne]
        exact hp.ends_lt h' (hreg.alive_ne h' hne ▸ ha')
    · intro h₁ h₂ ha₁ ha₂ hu12 hv12
      have hdup : ∀ h' : Fin P.maxEdges, h' ≠ h → y.mem (aAlive P base + h'.val) = 1 →
          y.mem (aUEnd P base + h'.val) = u.val → y.mem (aVEnd P base + h'.val) = v.val → False :=
        fun h' hne ha' hu' hv' => by
          have hG : memGraph P base x.mem (u, v) = true := (memGraph_eq_true_iff u v).mpr
            ⟨h', hreg.alive_ne h' hne ▸ ha', hreg.uEnd_ne h' hne ▸ hu', hreg.vEnd_ne h' hne ▸ hv'⟩
          exact Bool.false_ne_true (hnotG.symm.trans hG)
      by_cases hn1 : h₁ = h <;> by_cases hn2 : h₂ = h
      · exact hn1.trans hn2.symm
      · subst hn1
        exact absurd (hdup h₂ hn2 ha₂ (hu12.symm.trans hy_u) (hv12.symm.trans hy_v)) id
      · subst hn2
        exact absurd (hdup h₁ hn1 ha₁ (hu12.trans hy_u) (hv12.trans hy_v)) id
      · exact hp.simple h₁ h₂ (hreg.alive_ne h₁ hn1 ▸ ha₁) (hreg.alive_ne h₂ hn2 ▸ ha₂)
          (((hreg.uEnd_ne h₁ hn1).symm.trans hu12).trans (hreg.uEnd_ne h₂ hn2))
          (((hreg.vEnd_ne h₁ hn1).symm.trans hv12).trans (hreg.vEnd_ne h₂ hn2))
    · rw [mngy, hp.numG_eq]
      have hset : (Finset.univ.filter fun h' : Fin P.maxEdges =>
        y.mem (aAlive P base + h'.val) = 1) =
          insert h (Finset.univ.filter fun h' : Fin P.maxEdges =>
            x.mem (aAlive P base + h'.val) = 1) := by
        ext h'
        rcases eq_or_ne h' h with rfl | hne
        · simp [hy_al]
        · simp [hne, hreg.alive_ne h' hne]
      rw [hset, Finset.card_insert_of_notMem (by simp [halloc.alive_h0])]
    · exact pool_list_cons_preserve hp.listL hmemL hdlL_y halloc.alive_h0 hy_al hy_u
        hreg.alive_ne hreg.uEnd_ne
        (fun u' hne => by
          have := u'.isLt
          exact hframe_all _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
            (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
            (fun heq => hne (Fin.ext (by omega))) (by edcs_addr))
        (fun k hk hk_h hk_xs => (fmy _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by edcs_addr) (by omega) (by edcs_addr)
          (fun y₀ _ heq heq' => hk_xs (heq ▸ (Nat.add_left_cancel heq') ▸ List.mem_cons_self))
          (by edcs_addr) (by edcs_addr) (by edcs_addr) (hnot_hd hxsR_lt (by edcs_addr))).trans
          (halloc.frame _ (by edcs_addr) (by edcs_addr)))
        (fun k hk hk_h => (fmy _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by omega)
          (hnot_hd hxsL_lt (by edcs_addr)) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (hnot_hd hxsR_lt (by edcs_addr))).trans (halloc.frame _ (by edcs_addr) (by edcs_addr)))
    · exact pool_list_cons_preserve hp.listR hmemR hdlR_y halloc.alive_h0 hy_al hy_v
        hreg.alive_ne hreg.vEnd_ne
        (fun v' hne => by
          have := v'.isLt
          exact hframe_all _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
            (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
            (by edcs_addr) (fun heq => hne (Fin.ext (by omega))))
        (fun k hk hk_h hk_xs => (fmy _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (hnot_hd hxsL_lt (by edcs_addr)) (by edcs_addr) (by omega) (by edcs_addr)
          (fun y₀ _ heq heq' =>
            hk_xs (heq ▸ (Nat.add_left_cancel heq') ▸ List.mem_cons_self))).trans
          (halloc.frame _ (by edcs_addr) (by edcs_addr)))
        (fun k hk hk_h => (fmy _ (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (hnot_hd hxsL_lt (by edcs_addr)) (by edcs_addr) (by edcs_addr) (by omega)
          (hnot_hd hxsR_lt (by edcs_addr))).trans
          (halloc.frame _ (by edcs_addr) (by edcs_addr)))
  -- Phase 4: Re-establish `SubgraphInv`, `MatchInv`, semantic updates, and potentials.
  have hpost := allocAndLinkG_post_invs hp hsub hm halloc.alive_h0 hy_u hy_v hy_al hy_inH
    hy_inM mngy hframe_all
  refine ⟨y, h, he_exec,
    (hreg_keep rBase (by decide) (by decide) (by decide)).trans b1,
    (hreg_keep rH (by decide) (by decide) (by decide)).trans rh1,
    (hreg_keep rU (by decide) (by decide) (by decide)).trans hu1,
    (hreg_keep rV (by decide) (by decide) (by decide)).trans hv1,
    (hreg_keep rZero (by decide) (by decide) (by decide)).trans h0_1,
    (hreg_keep rOne (by decide) (by decide) (by decide)).trans h1_1,
    hpost.handle_none, hhdr_y, hpool_y, hpost.sub, hpost.matchInv, hpost.handle_upd,
    hpost.graph_upd, hpost.matching_eq, hy_inH, mngy, hpost.potMaint_eq, hpost.potEpoch_eq,
    hframe_all⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
