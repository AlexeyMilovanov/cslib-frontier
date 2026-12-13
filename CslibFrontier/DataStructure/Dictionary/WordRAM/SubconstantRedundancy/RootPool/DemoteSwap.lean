/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Promote
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Shared Root Value Pool: Conditional Top-Slab Swap (`demoteSwapIfLtGenProg`)

Implements the conditional slab-swap stage of collision-free root-pool slab demotion
([LiLiangYuZhou2024], Sections 5.2, 5.3, and 5.6, `arXiv:2310.20536v1`, built atop
`RootPool.Promote`), leaving the `(K - 1)`-step feed loop and amortized pop-back to follow-up
slices:
* Swaps the `K` physical value slots between `sRem = dirRootSlab[u₁, qPrev]` and `sTop = sUsed - 1`
  via `forRangeProg` when `sRem < sTop`.
* Rewires the three slab-directory owner fields via private `swapSlabHdrGenProg` (`cost = 16`),
  preserving the `[0, sTop)` slab bijection and `PoolRawTailRep` above `(sTop + 1) * K` (via
  `PoolRawTailRep.congr`).
* Exposes `demoteSwapIfLtGenProg` (`cost ≤ 12 * e.slabSize + 20`, `¬ReadsWidth`) certified by
  `demoteSwapIfLt_framedTriple` (`Memory.FramedTriple`) and `realizes_demoteSwapIfLtGen`
  (`Realizes .exact`).

## Main definitions

* `demoteSwapIfLtGenProg`, `DemoteSwapIfLtPre`: parameter-free (`¬ReadsWidth`) conditional slab-swap
  program and admissibility domain.

## Main results

* `demoteSwapIfLt_framedTriple`, `realizes_demoteSwapIfLtGen`: `Memory.FramedTriple`
  (`cost ≤ 12 * e.slabSize + 20`) and `Realizes .exact` certificates for `demoteSwapIfLtGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Finset

/-! ## Section 1: Bounds and `RootPoolRep` Preservation for Slab Swap -/

private structure DemoteDirBounds (e : RootPoolEnv) (u j s : ℕ) : Prop where
  j_lt_mrs : j < maxRootSlabs e
  s_lt_mps : s < maxPoolSlabs e
  su_lt : dirSUsedIdx < poolDirFields e
  tu_lt : dirTUsedIdx < poolDirFields e
  cnt_lt : dirSlabCntIdx u < poolDirFields e
  rs_lt : dirRootSlabIdx e u j < poolDirFields e
  sor_lt : dirSlabOwnerRootIdx e s < poolDirFields e
  soo_lt : dirSlabOwnerOrdIdx e s < poolDirFields e
  rs_lt_rt : dirRootSlabIdx e u j < dirRootTailPosOff e
  sor_lt_rt : dirSlabOwnerRootIdx e s < dirRootTailPosOff e
  soo_lt_rt : dirSlabOwnerOrdIdx e s < dirRootTailPosOff e
  su_ne_rs : dirSUsedIdx ≠ dirRootSlabIdx e u j
  su_ne_sor : dirSUsedIdx ≠ dirSlabOwnerRootIdx e s
  su_ne_soo : dirSUsedIdx ≠ dirSlabOwnerOrdIdx e s
  tu_ne_rs : dirTUsedIdx ≠ dirRootSlabIdx e u j
  tu_ne_sor : dirTUsedIdx ≠ dirSlabOwnerRootIdx e s
  tu_ne_soo : dirTUsedIdx ≠ dirSlabOwnerOrdIdx e s
  rs_ne_sor : dirRootSlabIdx e u j ≠ dirSlabOwnerRootIdx e s
  rs_ne_soo : dirRootSlabIdx e u j ≠ dirSlabOwnerOrdIdx e s
  sor_ne_soo : dirSlabOwnerRootIdx e s ≠ dirSlabOwnerOrdIdx e s
  rs_ge : dirRootSlabOff e ≤ dirRootSlabIdx e u j
  sor_ge : dirSlabOwnerRootOff e ≤ dirSlabOwnerRootIdx e s
  soo_ge : dirSlabOwnerOrdOff e ≤ dirSlabOwnerOrdIdx e s
  cnt_lt_rs : dirSlabCntIdx u < dirRootSlabOff e
  rs_lt_sor : dirRootSlabIdx e u j < dirSlabOwnerRootOff e
  sor_lt_soo : dirSlabOwnerRootIdx e s < dirSlabOwnerOrdOff e
  mrs_lt : maxRootSlabs e < poolDirFields e
  mps_lt : maxPoolSlabs e < poolDirFields e

private theorem demote_dir_bounds {e : RootPoolEnv} (hs : 1 ≤ e.slabSize) {u : ℕ}
    (hu : u < e.numRoots) (j s : ℕ) (hj : (j + 1) * e.slabSize ≤ e.tableCap1)
    (hs_le : (s + 1) * e.slabSize ≤ e.poolCap) : DemoteDirBounds e u j s := by
  have hjm : j < maxRootSlabs e := by
    dsimp only [maxRootSlabs]
    rw [max_eq_left hs]
    stride_omega
  have hsm : s < maxPoolSlabs e := by
    dsimp only [maxPoolSlabs]
    rw [max_eq_left hs]
    stride_omega
  have hm_uj : u * maxRootSlabs e + j < e.numRoots * maxRootSlabs e := by stride_omega
  have hm_mrs : 1 ≤ maxRootSlabs e := Nat.le_add_left 1 _
  have hm_nr : maxRootSlabs e ≤ e.numRoots * maxRootSlabs e :=
    Nat.le_mul_of_pos_left _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hu)
  refine ⟨hjm, hsm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
      dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, dirSUsedIdx, dirTUsedIdx,
      dirSlabCntIdx, dirSlabCntOff, dirRootSlabIdx, dirSlabOwnerRootIdx, dirSlabOwnerOrdIdx]
    omega

private theorem demote_swap_rs_old {V u₁ qPrev sRem sTop u j : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem' : ℕ → ℕ} (hs : 1 ≤ e.slabSize)
    (hrep : RootPoolRep V e counts vals mem₀) (hu : u₁ < e.numRoots)
    (hq_lt : qPrev < readDirField e mem₀ (dirSlabCntIdx u₁))
    (hsTop_def : sTop + 1 = readDirField e mem₀ dirSUsedIdx)
    (hsRem_def : sRem = readDirField e mem₀ (dirRootSlabIdx e u₁ qPrev)) (hlt : sRem < sTop)
    (hu' : u < e.numRoots) (hj : j < readDirField e mem₀ (dirSlabCntIdx u))
    (hne : ¬(u = u₁ ∧ j = qPrev))
    (htop : ¬(u = readDirField e mem₀ (dirSlabOwnerRootIdx e sTop) ∧
      j = readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)))
    (hd_oth : ∀ fidx, fidx ≠ dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)) →
      fidx ≠ dirSlabOwnerRootIdx e sRem → fidx ≠ dirSlabOwnerOrdIdx e sRem →
      fidx < poolDirFields e → readDirField e mem' fidx = readDirField e mem₀ fidx) :
    readDirField e mem' (dirRootSlabIdx e u j) = readDirField e mem₀ (dirRootSlabIdx e u j) ∧
    readDirField e mem₀ (dirRootSlabIdx e u j) < sTop ∧
    readDirField e mem₀ (dirRootSlabIdx e u j) ≠ sRem := by
  obtain ⟨hsb_lt, hsr, hso, _⟩ := hrep.slab_fwd u hu' j hj
  obtain ⟨hcap_u, hqK_u, _, _⟩ := hrep.root_bounds u hu'
  have hsu_le : readDirField e mem₀ dirSUsedIdx * e.slabSize ≤ e.poolCap :=
    (Nat.le_add_right _ _).trans (hrep.st_eq.le.trans hrep.sum_le)
  rw [← hsTop_def] at hsu_le hsb_lt
  have hbd := demote_dir_bounds hs hu' j sRem (by stride_omega) (by stride_omega)
  have hsb_ne_R : readDirField e mem₀ (dirRootSlabIdx e u j) ≠ sRem := fun he => by
    obtain ⟨_, hsrR, hsoR, _⟩ := hrep.slab_fwd u₁ hu qPrev hq_lt
    rw [← hsRem_def, ← he] at hsrR hsoR
    exact hne ⟨hsr.symm.trans hsrR, hso.symm.trans hsoR⟩
  have hrs_old : readDirField e mem' (dirRootSlabIdx e u j) =
      readDirField e mem₀ (dirRootSlabIdx e u j) := by
    refine hd_oth _ (fun he => htop ?_) hbd.rs_ne_sor hbd.rs_ne_soo hbd.rs_lt
    obtain ⟨_, _, hsr_b⟩ := hrep.slab_bwd sTop (hsTop_def ▸ Nat.lt_succ_self sTop)
    have h1 := congrArg (readDirField e mem₀) he
    rw [hsr_b] at h1
    rw [h1] at hsr hso
    exact ⟨hsr.symm, hso.symm⟩
  refine ⟨hrs_old, Nat.lt_of_le_of_ne (Nat.lt_add_one_iff.mp hsb_lt) fun he => ?_, hsb_ne_R⟩
  rw [← he, hsr, hso] at htop
  exact htop ⟨rfl, rfl⟩

private theorem demote_swap_owners_eq {e : RootPoolEnv} {mem₀ mem' : ℕ → ℕ} {sb sRem sTop : ℕ}
    (hs : 1 ≤ e.slabSize) (hsb : sb < sTop) (hlt : sRem < sTop)
    (hsbR : sb ≠ sRem) (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (huT : readDirField e mem₀ (dirSlabOwnerRootIdx e sTop) < e.numRoots)
    (hjT : (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop) + 1) * e.slabSize ≤ e.tableCap1)
    (hd_oth : ∀ fidx, fidx ≠ dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)) →
      fidx ≠ dirSlabOwnerRootIdx e sRem → fidx ≠ dirSlabOwnerOrdIdx e sRem →
      fidx < poolDirFields e → readDirField e mem' fidx = readDirField e mem₀ fidx) :
    readDirField e mem' (dirSlabOwnerRootIdx e sb) =
      readDirField e mem₀ (dirSlabOwnerRootIdx e sb) ∧
    readDirField e mem' (dirSlabOwnerOrdIdx e sb) =
      readDirField e mem₀ (dirSlabOwnerOrdIdx e sb) := by
  have hbd_sb :=
    demote_dir_bounds hs huT (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)) sb hjT
      (by stride_omega)
  have hbd_top :=
    demote_dir_bounds hs huT (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)) sTop hjT hsK
  have hbd_rem := demote_dir_bounds hs huT (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)) sRem
    hjT (by stride_omega)
  exact ⟨hd_oth _ (Nat.ne_of_lt (hbd_top.rs_lt_sor.trans_le hbd_sb.sor_ge)).symm
      (mt Nat.add_left_cancel hsbR) (Nat.ne_of_lt (hbd_sb.sor_lt_soo.trans_le hbd_rem.soo_ge))
      hbd_sb.sor_lt,
    hd_oth _ (Nat.ne_of_lt (hbd_top.rs_lt_sor.trans_le
      (hbd_top.sor_ge.trans (hbd_top.sor_lt_soo.le.trans hbd_sb.soo_ge)))).symm
      (Nat.ne_of_lt (hbd_rem.sor_lt_soo.trans_le hbd_sb.soo_ge)).symm
      (mt Nat.add_left_cancel hsbR) hbd_sb.soo_lt⟩

private theorem demote_swap_bwd {V u₁ qPrev sRem sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem' : ℕ → ℕ} (hs : 1 ≤ e.slabSize)
    (hrep : RootPoolRep V e counts vals mem₀)
    (hsTop_def : sTop + 1 = readDirField e mem₀ dirSUsedIdx)
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (hsRem_def : sRem = readDirField e mem₀ (dirRootSlabIdx e u₁ qPrev)) (hlt : sRem < sTop)
    (hrs_new : readDirField e mem'
      (dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop))) = sRem)
    (hsr_new : readDirField e mem' (dirSlabOwnerRootIdx e sRem) =
      readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
    (hso_new : readDirField e mem' (dirSlabOwnerOrdIdx e sRem) =
      readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop))
    (hd_oth : ∀ fidx, fidx ≠ dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)) →
      fidx ≠ dirSlabOwnerRootIdx e sRem → fidx ≠ dirSlabOwnerOrdIdx e sRem →
      fidx < poolDirFields e → readDirField e mem' fidx = readDirField e mem₀ fidx) :
    ∀ sb < sTop,
      let u := readDirField e mem' (dirSlabOwnerRootIdx e sb)
      let j := readDirField e mem' (dirSlabOwnerOrdIdx e sb)
      u < e.numRoots ∧ j < readDirField e mem₀ (dirSlabCntIdx u) ∧
      ¬(u = u₁ ∧ j = qPrev) ∧ readDirField e mem' (dirRootSlabIdx e u j) = sb := by
  intro sb hsb
  obtain ⟨huT, hjT, hrsT⟩ := hrep.slab_bwd sTop (hsTop_def ▸ Nat.lt_succ_self sTop)
  by_cases hsbR : sb = sRem
  · subst sb
    dsimp only
    rw [hsr_new, hso_new, hrs_new]
    exact ⟨huT, hjT, fun ⟨hr, ho⟩ => by
      rw [hr, ho, ← hsRem_def] at hrsT
      exact Nat.ne_of_lt hlt hrsT, rfl⟩
  · obtain ⟨hu_b, hj_b, hrs_b⟩ := hrep.slab_bwd sb (hsb.trans (hsTop_def ▸ Nat.lt_succ_self sTop))
    obtain ⟨hc_b, hqK_b, _, _⟩ := hrep.root_bounds _ hu_b
    obtain ⟨hc_T, hqK_T, _, _⟩ := hrep.root_bounds _ huT
    have hbd_sb :=
      demote_dir_bounds hs hu_b (readDirField e mem₀ (dirSlabOwnerOrdIdx e sb)) sb
        (by stride_omega) (by stride_omega)
    have how :=
      demote_swap_owners_eq hs hsb hlt hsbR hsK huT (by stride_omega) hd_oth
    have hrs_eq := hd_oth (dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sb))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sb)))
      (fun he => absurd (hrs_b.symm.trans ((congrArg (readDirField e mem₀) he).trans hrsT))
        (Nat.ne_of_lt hsb))
      (Nat.ne_of_lt (hbd_sb.rs_lt_sor.trans_le (Nat.le_add_right _ _)))
      (Nat.ne_of_lt ((hbd_sb.rs_lt_sor.trans_le (Nat.le_add_right _ _)).trans_le
        (Nat.le_add_right _ _)))
      hbd_sb.rs_lt
    dsimp only
    rw [how.1, how.2, hrs_eq]
    exact ⟨hu_b, hj_b, fun ⟨hr, ho⟩ =>
      hsbR (hrs_b.symm.trans (hr ▸ ho ▸ hsRem_def.symm)), hrs_b⟩

private theorem demote_swap_slabs {V u₁ qPrev sRem sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem' : ℕ → ℕ} (hs : 1 ≤ e.slabSize)
    (hrep : RootPoolRep V e counts vals mem₀) (hu : u₁ < e.numRoots)
    (hq_lt : qPrev < readDirField e mem₀ (dirSlabCntIdx u₁))
    (hsTop_def : sTop + 1 = readDirField e mem₀ dirSUsedIdx)
    (hsRem_def : sRem = readDirField e mem₀ (dirRootSlabIdx e u₁ qPrev)) (hlt : sRem < sTop)
    (hrs_new : readDirField e mem'
      (dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop))) = sRem)
    (hsr_new : readDirField e mem' (dirSlabOwnerRootIdx e sRem) =
      readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
    (hso_new : readDirField e mem' (dirSlabOwnerOrdIdx e sRem) =
      readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop))
    (hd_oth : ∀ fidx, fidx ≠ dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)) →
      fidx ≠ dirSlabOwnerRootIdx e sRem → fidx ≠ dirSlabOwnerOrdIdx e sRem →
      fidx < poolDirFields e → readDirField e mem' fidx = readDirField e mem₀ fidx)
    (hp_rem : ∀ off < e.slabSize,
      readPoolSlot e mem' (sRem * e.slabSize + off) =
        readPoolSlot e mem₀ (sTop * e.slabSize + off))
    (hp_oth : ∀ p < e.poolCap,
      (∀ off < e.slabSize, p ≠ sRem * e.slabSize + off ∧ p ≠ sTop * e.slabSize + off) →
      readPoolSlot e mem' p = readPoolSlot e mem₀ p) :
    (∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      ¬(u = u₁ ∧ j = qPrev) →
      let sb := readDirField e mem' (dirRootSlabIdx e u j)
      sb < sTop ∧
      readDirField e mem' (dirSlabOwnerRootIdx e sb) = u ∧
      readDirField e mem' (dirSlabOwnerOrdIdx e sb) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem' (sb * e.slabSize + off) = vals u (j * e.slabSize + off)) ∧
    (∀ sb < sTop,
      let u := readDirField e mem' (dirSlabOwnerRootIdx e sb)
      let j := readDirField e mem' (dirSlabOwnerOrdIdx e sb)
      u < e.numRoots ∧ j < readDirField e mem₀ (dirSlabCntIdx u) ∧
      ¬(u = u₁ ∧ j = qPrev) ∧ readDirField e mem' (dirRootSlabIdx e u j) = sb) := by
  have hsK : (sTop + 1) * e.slabSize ≤ e.poolCap :=
    hsTop_def ▸ (Nat.le_add_right _ _).trans (hrep.st_eq.le.trans hrep.sum_le)
  refine ⟨fun u hu' j hj hne => ?_,
    demote_swap_bwd hs hrep hsTop_def hsK hsRem_def hlt hrs_new hsr_new hso_new hd_oth⟩
  obtain ⟨huT, hjT, hrsT⟩ := hrep.slab_bwd sTop (hsTop_def ▸ Nat.lt_succ_self sTop)
  obtain ⟨_, _, _, hpT_eq⟩ := hrep.slab_fwd _ huT _ hjT
  by_cases htop : u = readDirField e mem₀ (dirSlabOwnerRootIdx e sTop) ∧
      j = readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)
  · rcases htop with ⟨rfl, rfl⟩
    dsimp only
    rw [hrs_new, hsr_new, hso_new]
    exact ⟨hlt, rfl, rfl, fun off hoff => (hp_rem off hoff).trans
      ((congrArg (fun x => readPoolSlot e mem₀ (x * e.slabSize + off)) hrsT.symm).trans
        (hpT_eq off hoff))⟩
  · obtain ⟨_, hsr, hso, hps⟩ := hrep.slab_fwd u hu' j hj
    obtain ⟨hrs_old, hsb_ltT, hsb_neR⟩ :=
      demote_swap_rs_old hs hrep hu hq_lt hsTop_def hsRem_def hlt hu' hj hne htop hd_oth
    obtain ⟨hc_T, hqK_T, _, _⟩ := hrep.root_bounds _ huT
    have how := demote_swap_owners_eq hs hsb_ltT hlt hsb_neR hsK huT (by stride_omega) hd_oth
    dsimp only
    rw [hrs_old]
    refine ⟨hsb_ltT, how.1 ▸ hsr, how.2 ▸ hso, fun off hoff => ?_⟩
    have hp_lt : readDirField e mem₀ (dirRootSlabIdx e u j) * e.slabSize + off < e.poolCap := by
      stride_omega
    exact (hp_oth _ hp_lt fun off' hoff' =>
      ⟨fun he => hsb_neR (Nat.mul_add_inj_right hoff hoff' he).1,
       fun he => by stride_omega⟩).trans
      (hps off hoff)

/-! ## Section 2: Slab-Slot Swap Loop, Header Swap, and `demoteSwapIfLtGenProg` -/

private def swapSlabSlotStepGenProg : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((e, (sRem, sTop)), off) => do
    let vRem ← readPoolSlotGenProg (e, sRem * e.slabSize + off)
    let vTop ← readPoolSlotGenProg (e, sTop * e.slabSize + off)
    writePoolSlotGenProg (e, (sRem * e.slabSize + off, vTop))
    writePoolSlotGenProg (e, (sTop * e.slabSize + off, vRem))

private def SwapSlabSlotStepPre (w : ℕ) : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((e, (sRem, sTop)), off), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      sRem < sTop ∧
      (sTop + 1) * e.slabSize ≤ e.poolCap ∧
      off < e.slabSize ∧
      readPoolSlot e s.mem (sRem * e.slabSize + off) < V ∧
      readPoolSlot e s.mem (sTop * e.slabSize + off) < V

private theorem swapSlabSlotStep_cost (x : (RootPoolEnv × (ℕ × ℕ)) × ℕ) (t : Memory.State) :
    1 ≤ memoryCost (swapSlabSlotStepGenProg x) t := by
  rcases x with ⟨⟨e, ⟨sRem, sTop⟩⟩, off⟩
  dsimp only [swapSlabSlotStepGenProg]
  rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_writePoolSlotGenProg]
  omega

private theorem realizes_swapSlabSlotStepGen :
    Realizes .exact swapSlabSlotStepGenProg WordEncoding.encode WordEncoding.encode
      SwapSlabSlotStepPre (fun _ _ => 0) := by
  realize [realizes_readPoolSlotGen, realizes_writePoolSlotGen]
  all_goals
    rcases d with ⟨⟨e, ⟨sRem, sTop⟩⟩, off⟩
    obtain ⟨totalBits, V, hv, hfr, hlt, hsK, hoff, hvR, hvT⟩ := h
    have hk6 := hwords (Fin.castAdd (WordEncoding.width ℕ)
      (Fin.castAdd (WordEncoding.width (ℕ × ℕ)) (6 : Fin 10)))
    have hpc_w : e.poolCap < 2 ^ w := by
      change Fits w (appendWords (WordEncoding.encode (α := RootPoolEnv × (ℕ × ℕ)))
        (WordEncoding.encode (α := ℕ)) ((e, (sRem, sTop)), off) _) at hk6
      rw [appendWords_castAdd] at hk6
      change Fits w (appendWords encRootPoolEnv (WordEncoding.encode (α := ℕ × ℕ))
        (e, (sRem, sTop)) _) at hk6
      rwa [appendWords_castAdd, encRootPoolEnv_coord_6] at hk6
    have hV_w : V ≤ 2 ^ w := hv.hV_vb.trans (Nat.pow_le_pow_right Nat.two_pos hv.hval_w)
    have hK_w : e.slabSize < 2 ^ w := by stride_omega
    have ht_pc : sTop * e.slabSize + off < e.poolCap := by stride_omega
    have hr_pc : sRem * e.slabSize + off < e.poolCap := by stride_omega
    have hfr1 := (readPoolSlot_framedTriple hv hfr hr_pc).post
    have hfr2 := (readPoolSlot_framedTriple hv hfr ht_pc).post
    obtain ⟨hfr_w1, _, _, _, _⟩ :=
      (writePoolSlot_framedTriple hv hmem hfr hr_pc hvT).post
    dsimp only [ReadPoolSlotPre, WritePoolSlotPre, Fits] at *
    repeat rw [← clientState_width w]
    repeat rw [← clientResult_width w]
    try rw [hfr1.2]
    try rw [hfr2.2]
    try rw [hfr1.1]
    try rw [hfr2.1]
    first
    | exact ⟨totalBits, V, hv, hfr, hr_pc⟩
    | exact ⟨totalBits, V, hv, hfr, ht_pc⟩
    | exact ⟨totalBits, V, hv, hfr, hr_pc, hvT⟩
    | exact ⟨totalBits, V, hv, hfr_w1 ▸ hfr, ht_pc, hvR⟩
    | omega

private theorem swapSlabSlotStep_framed {w totalBits V sRem sTop k : ℕ} {e : RootPoolEnv}
    {s₀ t : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s₀.frontier)
    (hlt : sRem < sTop) (hk : k < e.slabSize)
    (ht_fr : t.frontier = s₀.frontier) (hwf_t : Memory.WellFormed w t)
    (hd_t : ∀ fidx < poolDirFields e, readDirField e t.mem fidx = readDirField e s₀.mem fidx)
    (hsw_t : ∀ off < k,
      readPoolSlot e t.mem (sRem * e.slabSize + off) =
        readPoolSlot e s₀.mem (sTop * e.slabSize + off) ∧
      readPoolSlot e t.mem (sTop * e.slabSize + off) =
        readPoolSlot e s₀.mem (sRem * e.slabSize + off))
    (hp_oth_t : ∀ p < e.poolCap,
      (∀ off < k, p ≠ sRem * e.slabSize + off ∧ p ≠ sTop * e.slabSize + off) →
      readPoolSlot e t.mem p = readPoolSlot e s₀.mem p)
    (hdis_t : ∀ off width,
      (off + width ≤ e.valPoolBitOff ∨ e.valPoolBitOff + poolValBits e ≤ off) →
      readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₀.mem)
    (hvR : readPoolSlot e s₀.mem (sRem * e.slabSize + k) < V)
    (hvT : readPoolSlot e s₀.mem (sTop * e.slabSize + k) < V)
    (hr_pc : sRem * e.slabSize + k < e.poolCap) (ht_pc : sTop * e.slabSize + k < e.poolCap)
    (hr_eq : readPoolSlot e t.mem (sRem * e.slabSize + k) =
      readPoolSlot e s₀.mem (sRem * e.slabSize + k))
    (ht_eq : readPoolSlot e t.mem (sTop * e.slabSize + k) =
      readPoolSlot e s₀.mem (sTop * e.slabSize + k)) :
    Memory.FramedTriple w t (swapSlabSlotStepGenProg ((e, (sRem, sTop)), k)) 12
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t' =>
      t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
      (∀ fidx < poolDirFields e, readDirField e t'.mem fidx = readDirField e s₀.mem fidx) ∧
      (∀ off < k + 1,
        readPoolSlot e t'.mem (sRem * e.slabSize + off) =
          readPoolSlot e s₀.mem (sTop * e.slabSize + off) ∧
        readPoolSlot e t'.mem (sTop * e.slabSize + off) =
          readPoolSlot e s₀.mem (sRem * e.slabSize + off)) ∧
      (∀ p < e.poolCap,
        (∀ off < k + 1, p ≠ sRem * e.slabSize + off ∧ p ≠ sTop * e.slabSize + off) →
        readPoolSlot e t'.mem p = readPoolSlot e s₀.mem p) ∧
      (∀ off width,
        (off + width ≤ e.valPoolBitOff ∨ e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  dsimp only [swapSlabSlotStepGenProg]
  rw [show (12 : ℕ) = 2 + (2 + (4 + 4)) from rfl]
  refine ((readPoolSlot_framedTriple hv (ht_fr ▸ hfr) hr_pc).mono le_rfl
    fun vR t0 ⟨hvR0, ht0⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [ht0, hvR0, hr_eq]
  refine ((readPoolSlot_framedTriple hv (ht_fr ▸ hfr) ht_pc).mono le_rfl
    fun vT t1 ⟨hvT1, ht1⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [ht1, hvT1, ht_eq]
  refine (((writePoolSlot_framedTriple hv hwf_t (ht_fr ▸ hfr) hr_pc hvT).wellFormed
    hwf_t).mono le_rfl fun _ t₁ ⟨⟨hfr₁, hR₁, hp₁, hd₁, hdis₁⟩, hwf₁⟩ => ?_).bind_same
  refine ((writePoolSlot_framedTriple hv hwf₁ (hfr₁ ▸ ht_fr ▸ hfr) ht_pc hvR).wellFormed
    hwf₁).mono le_rfl fun _ t₂ ⟨⟨hfr₂, hT₂, hp₂, hd₂, hdis₂⟩, hwf₂⟩ => ?_
  refine ⟨hfr₂.trans (hfr₁.trans ht_fr), hwf₂,
    fun fidx hf => (hd₂ fidx hf).trans ((hd₁ fidx hf).trans (hd_t fidx hf)), fun off hoff => ?_,
    fun p hp hne => ?_,
    fun off width hd => (hdis₂ off width hd).trans ((hdis₁ off width hd).trans
      (hdis_t off width hd))⟩
  · rcases Nat.lt_add_one_iff.mp hoff |>.eq_or_lt with rfl | hoff_lt
    · exact ⟨(hp₂ _ (by stride_omega)).trans hR₁, hT₂⟩
    · exact ⟨(hp₂ _ (by stride_omega)).trans ((hp₁ _ (by stride_omega)).trans (hsw_t _ hoff_lt).1),
        (hp₂ _ (by stride_omega)).trans ((hp₁ _ (by stride_omega)).trans (hsw_t _ hoff_lt).2)⟩
  · have hk' := hne k (Nat.lt_succ_self k)
    exact (hp₂ p hk'.2).trans ((hp₁ p hk'.1).trans
      (hp_oth_t p hp fun off hoff => hne off (Nat.lt_succ_of_lt hoff)))

private def swapSlabSlotLoopProg : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.Prog Unit :=
  fun (env, n) => forRangeProg swapSlabSlotStepGenProg env n

private theorem realizes_swapSlabSlotLoop :
    Realizes .exact swapSlabSlotLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (env, n) s => forRangeSafe swapSlabSlotStepGenProg SwapSlabSlotStepPre w env n s)
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_swapSlabSlotStepGen swapSlabSlotStep_cost

private theorem swapSlabSlotLoop_framed {w totalBits V sRem sTop : ℕ} {e : RootPoolEnv}
    {s₀ : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hwf₀ : Memory.WellFormed w s₀) (hfr : e.streamBase + packedWords totalBits 1 w ≤ s₀.frontier)
    (hlt : sRem < sTop)
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (hvR₀ : ∀ off < e.slabSize, readPoolSlot e s₀.mem (sRem * e.slabSize + off) < V)
    (hvT₀ : ∀ off < e.slabSize, readPoolSlot e s₀.mem (sTop * e.slabSize + off) < V) :
    forRangeSafe swapSlabSlotStepGenProg SwapSlabSlotStepPre w (e, (sRem, sTop)) e.slabSize s₀ ∧
      Memory.FramedTriple w s₀ (swapSlabSlotLoopProg ((e, (sRem, sTop)), e.slabSize))
        (12 * e.slabSize) (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
        fun () t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        (∀ fidx < poolDirFields e, readDirField e t.mem fidx = readDirField e s₀.mem fidx) ∧
        (∀ off < e.slabSize,
          readPoolSlot e t.mem (sRem * e.slabSize + off) =
            readPoolSlot e s₀.mem (sTop * e.slabSize + off) ∧
          readPoolSlot e t.mem (sTop * e.slabSize + off) =
            readPoolSlot e s₀.mem (sRem * e.slabSize + off)) ∧
        (∀ p < e.poolCap,
          (∀ off < e.slabSize, p ≠ sRem * e.slabSize + off ∧ p ≠ sTop * e.slabSize + off) →
          readPoolSlot e t.mem p = readPoolSlot e s₀.mem p) ∧
        (∀ off width,
          (off + width ≤ e.valPoolBitOff ∨ e.valPoolBitOff + poolValBits e ≤ off) →
          readBitsAt e.streamBase off width w t.mem =
            readBitsAt e.streamBase off width w s₀.mem) :=
  forRangeProg_framed (body := swapSlabSlotStepGenProg) (bodySafe := SwapSlabSlotStepPre)
    (env := (e, (sRem, sTop))) (n := e.slabSize) (c := 12)
    (fun k t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      (∀ fidx < poolDirFields e, readDirField e t.mem fidx = readDirField e s₀.mem fidx) ∧
      (∀ off < k,
        readPoolSlot e t.mem (sRem * e.slabSize + off) =
          readPoolSlot e s₀.mem (sTop * e.slabSize + off) ∧
        readPoolSlot e t.mem (sTop * e.slabSize + off) =
          readPoolSlot e s₀.mem (sRem * e.slabSize + off)) ∧
      (∀ p < e.poolCap,
        (∀ off < k, p ≠ sRem * e.slabSize + off ∧ p ≠ sTop * e.slabSize + off) →
        readPoolSlot e t.mem p = readPoolSlot e s₀.mem p) ∧
      (∀ off width,
        (off + width ≤ e.valPoolBitOff ∨ e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₀.mem))
    ⟨rfl, hwf₀, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩
    (fun k hk t ⟨ht_fr, hwf_t, hd_t, hsw_t, hp_t, hdis_t⟩ _ => by
      have hr_pc : sRem * e.slabSize + k < e.poolCap := by stride_omega
      have ht_pc : sTop * e.slabSize + k < e.poolCap := by stride_omega
      have hr_eq : readPoolSlot e t.mem (sRem * e.slabSize + k) =
          readPoolSlot e s₀.mem (sRem * e.slabSize + k) :=
        hp_t _ hr_pc fun off hoff => ⟨fun h => Nat.ne_of_gt hk (by stride_omega), by stride_omega⟩
      have ht_eq : readPoolSlot e t.mem (sTop * e.slabSize + k) =
          readPoolSlot e s₀.mem (sTop * e.slabSize + k) :=
        hp_t _ ht_pc fun off hoff => ⟨by stride_omega, fun h => Nat.ne_of_gt hk (by stride_omega)⟩
      exact ⟨⟨totalBits, V, hv, ht_fr ▸ hfr, hlt, hsK, hk, hr_eq ▸ hvR₀ k hk,
          ht_eq ▸ hvT₀ k hk⟩,
        swapSlabSlotStep_framed hv hfr hlt hk ht_fr hwf_t hd_t hsw_t hp_t hdis_t
          (hvR₀ k hk) (hvT₀ k hk) hr_pc ht_pc hr_eq ht_eq⟩)
    fun _ h _ => h

private def swapSlabHdrGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (e, (sRem, sTop)) => do
    let mrs ← pure (e.tableCap1 / e.slabSize + 1)
    let mps ← pure (e.poolCap / e.slabSize + 1)
    let offSR ← pure (2 + e.numRoots + e.numRoots * mrs)
    let uTop ← readDirFieldGenProg (e, offSR + sTop)
    let jTop ← readDirFieldGenProg (e, offSR + mps + sTop)
    writeDirFieldGenProg (e, (2 + e.numRoots + uTop * mrs + jTop, sRem))
    writeDirFieldGenProg (e, (offSR + sRem, uTop))
    writeDirFieldGenProg (e, (offSR + mps + sRem, jTop))

private def SwapSlabHdrPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (sRem, sTop)), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      sRem < sTop ∧
      (sTop + 1) * e.slabSize ≤ e.poolCap ∧
      readDirField e s.mem (dirSlabOwnerRootIdx e sTop) < e.numRoots ∧
      (readDirField e s.mem (dirSlabOwnerOrdIdx e sTop) + 1) * e.slabSize ≤ e.tableCap1

private theorem demote_dir_eq {e : RootPoolEnv} (hs : 1 ≤ e.slabSize) :
    (∀ u j, dirRootSlabIdx e u j = 2 + e.numRoots + u * (e.tableCap1 / e.slabSize + 1) + j) ∧
    (∀ s, dirSlabOwnerRootIdx e s =
      2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1) + s) ∧
    (∀ s, dirSlabOwnerOrdIdx e s =
      2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1) +
        (e.poolCap / e.slabSize + 1) + s) := by
  refine ⟨fun u j => ?_, fun s => ?_, fun s => ?_⟩
  all_goals
    dsimp only [dirRootSlabIdx, dirSlabOwnerRootIdx, dirSlabOwnerOrdIdx, dirSlabOwnerOrdOff,
      dirSlabOwnerRootOff, dirRootSlabOff, maxRootSlabs, maxPoolSlabs]
    rw [max_eq_left hs]

private theorem swapSlabHdr_ptr_bounds {e : RootPoolEnv} {sRem sTop uTop jTop : ℕ}
    (hslab : 1 ≤ e.slabSize) (hptr : RootPoolPtrBounds e) (hlt : sRem < sTop)
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap) (hu_top : uTop < e.numRoots)
    (hjK_top : (jTop + 1) * e.slabSize ≤ e.tableCap1) :
    DemoteDirBounds e uTop jTop sTop ∧ DemoteDirBounds e uTop jTop sRem ∧
      sRem < 2 ^ e.ptrBits ∧ uTop < 2 ^ e.ptrBits ∧ jTop < 2 ^ e.ptrBits := by
  have hbd_top := demote_dir_bounds hslab hu_top jTop sTop hjK_top hsK
  have hbd_rem := demote_dir_bounds hslab hu_top jTop sRem hjK_top (by stride_omega)
  have h2nr : e.numRoots ≤ tailDirCap e := by
    dsimp only [tailDirCap]
    stride_omega
  exact ⟨hbd_top, hbd_rem, hbd_rem.s_lt_mps.trans_le hptr.maxPoolSlabs_le,
    hu_top.trans_le (h2nr.trans hptr.tailDir_le),
    hbd_top.j_lt_mrs.trans_le hptr.maxRootSlabs_le⟩

private theorem realizes_swapSlabHdrGen :
    Realizes .exact swapSlabHdrGenProg WordEncoding.encode WordEncoding.encode
      SwapSlabHdrPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_writeDirFieldGen]
  all_goals
    rcases d with ⟨e, ⟨sRem, sTop⟩⟩
    obtain ⟨totalBits, V, hv, hfr, hptr, hlt, hsK, hu_top, hjK_top⟩ := h
    have hpow := rootPool_dirFields_lt_pow hv
    obtain ⟨hbd_top, hbd_rem, hsR_ptr, hu_ptr, hj_ptr⟩ :=
      swapSlabHdr_ptr_bounds hv.hslab hptr hlt hsK hu_top hjK_top
    have hb_sor := hbd_top.sor_lt
    have hb_soo := hbd_top.soo_lt
    have hb_rs := hbd_top.rs_lt
    have hr_sor := hbd_rem.sor_lt
    have hr_soo := hbd_rem.soo_lt
    obtain ⟨h_rs, h_sor, h_soo⟩ := demote_dir_eq hv.hslab
    have hmrs_w := hbd_top.mrs_lt.trans hpow
    have hmps_w := hbd_top.mps_lt.trans hpow
    dsimp only [maxRootSlabs, maxPoolSlabs] at hmrs_w hmps_w
    rw [max_eq_left hv.hslab] at hmrs_w hmps_w
    have h1 := hb_sor.trans hpow
    have h2 := hb_soo.trans hpow
    have h3 := hb_rs.trans hpow
    have h4 := hr_sor.trans hpow
    have h5 := hr_soo.trans hpow
    dsimp only [ReadDirFieldPre, WriteDirFieldPre, Fits] at *
    repeat (rw [clientState_readDirFieldGenProg] at *)
    simp only [clientResult_readDirFieldGenProg, h_rs, h_sor, h_soo] at *
    first
    | exact hmrs_w | exact hmps_w
    | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
    | exact ⟨totalBits, V, hv, hfr, hb_sor⟩
    | exact ⟨totalBits, V, hv, hfr, hb_soo⟩
    | exact ⟨totalBits, V, hv, hfr, hb_rs, hsR_ptr⟩
    | exact ⟨totalBits, V, hv, by repeat (first | exact hfr |
        refine Nat.le_trans ?_ (frontier_le_clientState (w := 0) _ _)), hr_sor, hu_ptr⟩
    | exact ⟨totalBits, V, hv, by repeat (first | exact hfr |
        refine Nat.le_trans ?_ (frontier_le_clientState (w := 0) _ _)), hr_soo, hj_ptr⟩
    | exact Nat.ne_of_gt hv.hslab
    | omega

private theorem swapSlabHdr_framedTriple {w totalBits V sRem sTop : ℕ} {e : RootPoolEnv}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hlt : sRem < sTop) (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (hu_top : readDirField e s.mem (dirSlabOwnerRootIdx e sTop) < e.numRoots)
    (hjK_top : (readDirField e s.mem (dirSlabOwnerOrdIdx e sTop) + 1) * e.slabSize ≤ e.tableCap1) :
    let uTop := readDirField e s.mem (dirSlabOwnerRootIdx e sTop)
    let jTop := readDirField e s.mem (dirSlabOwnerOrdIdx e sTop)
    Memory.FramedTriple w s (swapSlabHdrGenProg (e, (sRem, sTop))) 16
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      readDirField e t.mem (dirRootSlabIdx e uTop jTop) = sRem ∧
      readDirField e t.mem (dirSlabOwnerRootIdx e sRem) = uTop ∧
      readDirField e t.mem (dirSlabOwnerOrdIdx e sRem) = jTop ∧
      (∀ fidx, fidx ≠ dirRootSlabIdx e uTop jTop → fidx ≠ dirSlabOwnerRootIdx e sRem →
        fidx ≠ dirSlabOwnerOrdIdx e sRem → readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < e.poolCap, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  intro uTop jTop
  obtain ⟨hbd_top, hbd_rem, hsR_ptr, hu_ptr, hj_ptr⟩ :=
    swapSlabHdr_ptr_bounds hv.hslab hptr hlt hsK hu_top hjK_top
  have hmrs : e.tableCap1 / e.slabSize + 1 = maxRootSlabs e := by
    dsimp only [maxRootSlabs]
    rw [max_eq_left hv.hslab]
  have hmps : e.poolCap / e.slabSize + 1 = maxPoolSlabs e := by
    dsimp only [maxPoolSlabs]
    rw [max_eq_left hv.hslab]
  dsimp only [swapSlabHdrGenProg]
  rw [hmrs, hmps, show (16 : ℕ) = 2 + (2 + (4 + (4 + 4))) from rfl]
  repeat rw [pure_bind]
  refine ((readDirField_framedTriple hv hfr hbd_top.sor_lt).mono le_rfl
    fun rU t0 ⟨hrU, ht0⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [ht0, hrU]
  refine ((readDirField_framedTriple hv hfr hbd_top.soo_lt).mono le_rfl
    fun rJ t1 ⟨hrJ, ht1⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [ht1, hrJ]
  refine (((writeDirField_framedTriple hv hwf hfr hbd_top.rs_lt hsR_ptr).wellFormed hwf).mono
    le_rfl fun _ t₁ ⟨⟨hfr₁, hrd₁, hd₁, hp₁, hdis₁⟩, hwf₁⟩ => ?_).bind_same
  refine (((writeDirField_framedTriple hv hwf₁ (hfr₁ ▸ hfr) hbd_rem.sor_lt
    hu_ptr).wellFormed hwf₁).mono le_rfl
    fun _ t₂ ⟨⟨hfr₂, hrd₂, hd₂, hp₂, hdis₂⟩, hwf₂⟩ => ?_).bind_same
  refine ((writeDirField_framedTriple hv hwf₂ (hfr₂ ▸ hfr₁ ▸ hfr) hbd_rem.soo_lt
    hj_ptr).wellFormed hwf₂).mono le_rfl fun _ t₃ ⟨⟨hfr₃, hrd₃, hd₃, hp₃, hdis₃⟩, hwf₃⟩ => ?_
  refine ⟨hfr₃.trans (hfr₂.trans hfr₁), hwf₃,
    (hd₃ _ (Nat.ne_of_lt (hbd_top.rs_lt_sor.trans_le
      ((hbd_rem.sor_ge.trans hbd_rem.sor_lt_soo.le).trans hbd_rem.soo_ge)))).trans
      ((hd₂ _ (Nat.ne_of_lt (hbd_top.rs_lt_sor.trans_le hbd_rem.sor_ge))).trans hrd₁),
    (hd₃ _ hbd_rem.sor_ne_soo).trans hrd₂, hrd₃,
    fun f h1 h2 h3 => (hd₃ f h3).trans ((hd₂ f h2).trans (hd₁ f h1)),
    fun p hp => (hp₃ p hp).trans ((hp₂ p hp).trans (hp₁ p hp)),
    fun o wd hd => (hdis₃ o wd hd).trans ((hdis₂ o wd hd).trans (hdis₁ o wd hd))⟩

/-- Parameter-free `Memory.Prog` conditionally swapping physical slab
`sRem = dirRootSlab[u₁, qPrev]` with `sTop = sUsed - 1` when `sRem < sTop`, returning `sTop`. -/
def demoteSwapIfLtGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (e, (u₁, qPrev)) => do
    let sUsed ← readDirFieldGenProg (e, 0)
    let sTop ← pure (sUsed - 1)
    let mrs ← pure (e.tableCap1 / e.slabSize + 1)
    let sRem ← readDirFieldGenProg (e, 2 + e.numRoots + u₁ * mrs + qPrev)
    if sRem < sTop then
      swapSlabSlotLoopProg ((e, (sRem, sTop)), e.slabSize)
      swapSlabHdrGenProg (e, (sRem, sTop))
      pure sTop
    else
      pure sTop

/-- Admissibility domain for `demoteSwapIfLtGenProg`. -/
@[expose] def DemoteSwapIfLtPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (u₁, qPrev)), s =>
    ∃ totalBits V counts vals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      RootPoolRep V e counts vals s.mem ∧
      u₁ < e.numRoots ∧
      qPrev < readDirField e s.mem (dirSlabCntIdx u₁)

private theorem demoteSwapIfLt_stages {w totalBits V u₁ qPrev : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hq_lt : qPrev < readDirField e s.mem (dirSlabCntIdx u₁)) :
    let sUsed := readDirField e s.mem dirSUsedIdx
    let sTop := sUsed - 1
    let sRem := readDirField e s.mem (dirRootSlabIdx e u₁ qPrev)
    (sTop + 1) * e.slabSize ≤ e.poolCap ∧
    (sRem < sTop →
      let s1 := (Memory.spec 0).clientState s (swapSlabSlotLoopProg ((e, (sRem, sTop)), e.slabSize))
      forRangeSafe swapSlabSlotStepGenProg SwapSlabSlotStepPre w (e, (sRem, sTop)) e.slabSize s ∧
      SwapSlabHdrPre w (e, (sRem, sTop)) s1) := by
  intro sUsed sTop sRem
  obtain ⟨hsR_lt, _, _, hvR_sl⟩ := hrep.slab_fwd u₁ hu qPrev hq_lt
  have hsu_eq : sTop + 1 = sUsed :=
    Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hsR_lt)
  have hsK : (sTop + 1) * e.slabSize ≤ e.poolCap := by
    rw [hsu_eq]
    exact (Nat.le_add_right _ _).trans (hrep.st_eq.le.trans hrep.sum_le)
  refine ⟨hsK, fun hlt => ?_⟩
  intro s1
  obtain ⟨huT, hjT, hrsT⟩ := hrep.slab_bwd sTop (Nat.lt_of_lt_of_eq (Nat.lt_succ_self sTop) hsu_eq)
  obtain ⟨_, _, _, hvT_sl⟩ := hrep.slab_fwd _ huT _ hjT
  obtain ⟨_, hqK_u, _, hv_u⟩ := hrep.root_bounds u₁ hu
  obtain ⟨hcT, hqK_T, _, hv_T⟩ := hrep.root_bounds _ huT
  have hsw := swapSlabSlotLoop_framed hv hwf hfr hlt hsK
    (fun off hoff => hvR_sl off hoff ▸ hv_u _ (by stride_omega))
    (fun off hoff => (hrsT ▸ hvT_sl) off hoff ▸ hv_T _ (by stride_omega))
  obtain ⟨hfr1, _, hd1, _, _, _⟩ := hsw.2.post
  have hjK_T :
      (readDirField e s.mem (dirSlabOwnerOrdIdx e sTop) + 1) * e.slabSize ≤ e.tableCap1 := by
    stride_omega
  have hbd_top :=
    demote_dir_bounds hv.hslab huT (readDirField e s.mem (dirSlabOwnerOrdIdx e sTop)) sTop hjK_T hsK
  have hcw := clientState_width w (swapSlabSlotLoopProg ((e, (sRem, sTop)), e.slabSize)) s
  have hfr1' : s1.frontier = s.frontier := (congrArg Memory.State.frontier hcw).symm.trans hfr1
  have hd1' : ∀ f < poolDirFields e, readDirField e s1.mem f = readDirField e s.mem f :=
    fun f hf => (congrArg (fun st => readDirField e st.mem f) hcw).symm.trans (hd1 f hf)
  exact ⟨hsw.1, totalBits, V, hv, hfr1' ▸ hfr, hptr, hlt, hsK,
    hd1' (dirSlabOwnerRootIdx e sTop) hbd_top.sor_lt ▸ huT,
    hd1' (dirSlabOwnerOrdIdx e sTop) hbd_top.soo_lt ▸ hjK_T⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `demoteSwapIfLtGenProg`. -/
theorem realizes_demoteSwapIfLtGen :
    Realizes .exact demoteSwapIfLtGenProg WordEncoding.encode WordEncoding.encode
      DemoteSwapIfLtPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_swapSlabSlotLoop, realizes_swapSlabHdrGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, qPrev⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hptr, hrep, hu, hq_lt⟩ := h
    obtain ⟨hst1, hst2⟩ := demoteSwapIfLt_stages hv hmem hfr hptr hrep hu hq_lt
    obtain ⟨hc_u, hqK_u, _, _⟩ := hrep.root_bounds u₁ hu
    have hbd := demote_dir_bounds hv.hslab hu qPrev 0 (by stride_omega) (by stride_omega)
    have h_su := hbd.su_lt
    have h_rs_lt := hbd.rs_lt
    obtain ⟨h_rs, _, _⟩ := demote_dir_eq hv.hslab
    have hpow := rootPool_dirFields_lt_pow hv
    have hmrs_w := hbd.mrs_lt.trans hpow
    dsimp only [maxRootSlabs] at hmrs_w
    rw [max_eq_left hv.hslab] at hmrs_w
    have hsu_pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (hrep.slab_fwd u₁ hu qPrev hq_lt).1
    dsimp only [ReadDirFieldPre, Fits] at *
    repeat (rw [clientState_readDirFieldGenProg] at *)
    simp only [clientResult_readDirFieldGenProg, h_rs, dirSUsedIdx] at *
    first
    | exact ⟨totalBits, V, hv, hfr, h_su⟩ | exact ⟨totalBits, V, hv, hfr, h_rs_lt⟩
    | exact hmrs_w | exact h_rs_lt.trans hpow
    | exact (hst2 (by assumption)).1 | exact (hst2 (by assumption)).2
    | exact Nat.ne_of_gt hv.hslab | exact hsu_pos

private theorem demoteSwap_lt_framed {w totalBits V u₁ qPrev sTop sRem : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hq_lt : qPrev < readDirField e s.mem (dirSlabCntIdx u₁))
    (hsu_eq : sTop + 1 = readDirField e s.mem dirSUsedIdx)
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (hsRem_def : sRem = readDirField e s.mem (dirRootSlabIdx e u₁ qPrev)) (hlt : sRem < sTop)
    (hvR_sl : ∀ off < e.slabSize,
      readPoolSlot e s.mem (sRem * e.slabSize + off) = vals u₁ (qPrev * e.slabSize + off))
    (hraw0 : PoolRawTailRep V e ((sTop + 1) * e.slabSize)
      (fun u o => u < e.numRoots ∧ o < counts u - readDirField e s.mem (dirSlabCntIdx u) *
        e.slabSize)
      (fun u o => vals u (readDirField e s.mem (dirSlabCntIdx u) * e.slabSize + o)) s.mem)
    (hbd : DemoteDirBounds e u₁ qPrev sRem) :
    Memory.FramedTriple w s
      (do
        swapSlabSlotLoopProg ((e, (sRem, sTop)), e.slabSize)
        swapSlabHdrGenProg (e, (sRem, sTop))
        pure sTop)
      (12 * e.slabSize + 16)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = sTop ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (sTop + 1) * e.slabSize ≤ e.poolCap ∧
      readDirField e t.mem dirSUsedIdx = sTop + 1 ∧
      readDirField e t.mem dirTUsedIdx = readDirField e s.mem dirTUsedIdx ∧
      (∀ u < e.numRoots,
        readDirField e t.mem (dirSlabCntIdx u) = readDirField e s.mem (dirSlabCntIdx u)) ∧
      (∀ off < e.slabSize,
        readPoolSlot e t.mem (sTop * e.slabSize + off) = vals u₁ (qPrev * e.slabSize + off)) ∧
      (∀ u < e.numRoots, ∀ j < readDirField e s.mem (dirSlabCntIdx u), ¬(u = u₁ ∧ j = qPrev) →
        let sb := readDirField e t.mem (dirRootSlabIdx e u j)
        sb < sTop ∧ readDirField e t.mem (dirSlabOwnerRootIdx e sb) = u ∧
        readDirField e t.mem (dirSlabOwnerOrdIdx e sb) = j ∧
        ∀ off < e.slabSize,
          readPoolSlot e t.mem (sb * e.slabSize + off) = vals u (j * e.slabSize + off)) ∧
      (∀ sb < sTop,
        let u := readDirField e t.mem (dirSlabOwnerRootIdx e sb)
        let j := readDirField e t.mem (dirSlabOwnerOrdIdx e sb)
        u < e.numRoots ∧ j < readDirField e s.mem (dirSlabCntIdx u) ∧
        ¬(u = u₁ ∧ j = qPrev) ∧ readDirField e t.mem (dirRootSlabIdx e u j) = sb) ∧
      PoolRawTailRep V e ((sTop + 1) * e.slabSize)
        (fun u o => u < e.numRoots ∧ o < counts u - readDirField e s.mem (dirSlabCntIdx u) *
          e.slabSize)
        (fun u o => vals u (readDirField e s.mem (dirSlabCntIdx u) * e.slabSize + o)) t.mem ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  have hslab := hv.hslab
  obtain ⟨huT, hjT, hrsT⟩ := hrep.slab_bwd sTop (hsu_eq ▸ Nat.lt_succ_self sTop)
  obtain ⟨_, _, _, hvT_sl⟩ := hrep.slab_fwd _ huT _ hjT
  obtain ⟨hc_u, hqK_u, _, hv_u⟩ := hrep.root_bounds u₁ hu
  obtain ⟨hc_T, hqK_T, _, hv_T⟩ := hrep.root_bounds _ huT
  have h1_tc : 1 * e.slabSize ≤ e.tableCap1 := by stride_omega
  have hsw := (swapSlabSlotLoop_framed hv hwf hfr hlt hsK
    (fun off hoff => (hvR_sl off hoff).symm ▸ hv_u _ (by stride_omega))
    (fun off hoff => (hrsT ▸ hvT_sl) off hoff ▸ hv_T _ (by stride_omega))).2
  refine (hsw.mono le_rfl fun _ t₁ ⟨hfr₁, hwf₁, hd₁, hsw₁, hp_oth₁, hdis₁⟩ => ?_).bind_same
  have hbd_top :=
    demote_dir_bounds hslab huT (readDirField e s.mem (dirSlabOwnerOrdIdx e sTop)) sTop
      (by stride_omega) hsK
  have hsr_eq1 := hd₁ (dirSlabOwnerRootIdx e sTop) hbd_top.sor_lt
  have hso_eq1 := hd₁ (dirSlabOwnerOrdIdx e sTop) hbd_top.soo_lt
  rw [← Nat.add_zero 16]
  refine ((swapSlabHdr_framedTriple hv hwf₁ (hfr₁ ▸ hfr) hptr hlt hsK (hsr_eq1 ▸ huT)
    (hso_eq1 ▸ by stride_omega)).mono le_rfl
    fun _ t₂ ⟨hfr₂, hwf₂, hrs₂, hsr₂, hso₂, hd₂, hp₂, hdis₂⟩ =>
      Memory.FramedTriple.pure ?_).bind_same
  have hd20 : ∀ fidx, fidx ≠ dirRootSlabIdx e (readDirField e s.mem (dirSlabOwnerRootIdx e sTop))
        (readDirField e s.mem (dirSlabOwnerOrdIdx e sTop)) →
      fidx ≠ dirSlabOwnerRootIdx e sRem → fidx ≠ dirSlabOwnerOrdIdx e sRem →
      fidx < poolDirFields e → readDirField e t₂.mem fidx = readDirField e s.mem fidx :=
    fun f h1 h2 h3 hf => (hd₂ f (hsr_eq1 ▸ hso_eq1 ▸ h1) h2 h3).trans (hd₁ f hf)
  have h_slabs := demote_swap_slabs hslab hrep hu hq_lt hsu_eq hsRem_def hlt
    (hsr_eq1 ▸ hso_eq1 ▸ hrs₂) (hsr_eq1 ▸ hsr₂) (hso_eq1 ▸ hso₂) hd20
    (fun off hoff => (hp₂ _ (by stride_omega)).trans (hsw₁ off hoff).1)
    (fun p hp hne => (hp₂ p hp).trans (hp_oth₁ p hp hne))
  have htu2 := hd20 _ hbd_top.tu_ne_rs hbd.tu_ne_sor hbd.tu_ne_soo hbd.tu_lt
  refine ⟨rfl, hfr₂.trans hfr₁, hwf₂, hsK,
    (hd20 _ hbd_top.su_ne_rs hbd.su_ne_sor hbd.su_ne_soo hbd.su_lt).trans hsu_eq.symm, htu2,
    fun u hu' =>
      let hbdu := demote_dir_bounds hslab hu' 0 sTop h1_tc hsK
      hd20 _ (Nat.ne_of_lt (hbdu.cnt_lt_rs.trans_le hbd_top.rs_ge))
        (Nat.ne_of_lt (hbdu.cnt_lt_rs.trans_le
          (hbd_top.rs_ge.trans (hbd_top.rs_lt_sor.le.trans hbd.sor_ge))))
        (Nat.ne_of_lt (hbdu.cnt_lt_rs.trans_le (hbd_top.rs_ge.trans
          (hbd_top.rs_lt_sor.le.trans (hbd.sor_ge.trans (hbd.sor_lt_soo.le.trans hbd.soo_ge))))))
        hbdu.cnt_lt,
    fun off hoff => (hp₂ _ (by stride_omega)).trans ((hsw₁ off hoff).2.trans
      (hsRem_def ▸ hvR_sl off hoff)), h_slabs.1, h_slabs.2,
    hraw0.congr htu2 (fun f hge hf => hd20 f
      (Nat.ne_of_lt (hbd_top.rs_lt_rt.trans_le hge)).symm
      (Nat.ne_of_lt (hbd.sor_lt_rt.trans_le hge)).symm
      (Nat.ne_of_lt (hbd.soo_lt_rt.trans_le hge)).symm hf)
      (fun p hp_ge hp => (hp₂ p hp).trans (hp_oth₁ p hp fun off hoff =>
        ⟨fun he => by stride_omega, fun he => by stride_omega⟩)),
    fun off width hd => hd.elim
      (fun hd1 => (hdis₂ _ _ (Or.inl hd1)).trans
        (hdis₁ _ _ (Or.inl (hd1.trans ((Nat.le_add_right _ _).trans hv.hdir_val)))))
      (fun hd => hd.elim
        (fun ⟨hd1, hd2⟩ => (hdis₂ _ _ (Or.inr hd1)).trans (hdis₁ _ _ (Or.inl hd2)))
        (fun hd2 => (hdis₂ _ _ (Or.inr <| hv.hdir_val.trans <|
          (Nat.le_add_right _ _).trans hd2)).trans (hdis₁ _ _ (Or.inr hd2))))⟩

/-- `Memory.FramedTriple` specification for `demoteSwapIfLtGenProg`
(`cost ≤ 12 * e.slabSize + 20`). -/
theorem demoteSwapIfLt_framedTriple {w totalBits V u₁ qPrev : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hq_lt : qPrev < readDirField e s.mem (dirSlabCntIdx u₁)) :
    let sTop := readDirField e s.mem dirSUsedIdx - 1
    Memory.FramedTriple w s (demoteSwapIfLtGenProg (e, (u₁, qPrev))) (12 * e.slabSize + 20)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = sTop ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (sTop + 1) * e.slabSize ≤ e.poolCap ∧
      readDirField e t.mem dirSUsedIdx = sTop + 1 ∧
      readDirField e t.mem dirTUsedIdx = readDirField e s.mem dirTUsedIdx ∧
      (∀ u < e.numRoots,
        readDirField e t.mem (dirSlabCntIdx u) = readDirField e s.mem (dirSlabCntIdx u)) ∧
      (∀ off < e.slabSize,
        readPoolSlot e t.mem (sTop * e.slabSize + off) = vals u₁ (qPrev * e.slabSize + off)) ∧
      (∀ u < e.numRoots, ∀ j < readDirField e s.mem (dirSlabCntIdx u), ¬(u = u₁ ∧ j = qPrev) →
        let sb := readDirField e t.mem (dirRootSlabIdx e u j)
        sb < sTop ∧ readDirField e t.mem (dirSlabOwnerRootIdx e sb) = u ∧
        readDirField e t.mem (dirSlabOwnerOrdIdx e sb) = j ∧
        ∀ off < e.slabSize,
          readPoolSlot e t.mem (sb * e.slabSize + off) = vals u (j * e.slabSize + off)) ∧
      (∀ sb < sTop,
        let u := readDirField e t.mem (dirSlabOwnerRootIdx e sb)
        let j := readDirField e t.mem (dirSlabOwnerOrdIdx e sb)
        u < e.numRoots ∧ j < readDirField e s.mem (dirSlabCntIdx u) ∧
        ¬(u = u₁ ∧ j = qPrev) ∧ readDirField e t.mem (dirRootSlabIdx e u j) = sb) ∧
      PoolRawTailRep V e ((sTop + 1) * e.slabSize)
        (fun u o => u < e.numRoots ∧ o < counts u - readDirField e s.mem (dirSlabCntIdx u) *
          e.slabSize)
        (fun u o => vals u (readDirField e s.mem (dirSlabCntIdx u) * e.slabSize + o)) t.mem ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  intro sTop
  obtain ⟨hsR_lt, hsrR, hsoR, hvR_sl⟩ := hrep.slab_fwd u₁ hu qPrev hq_lt
  have hsu_eq : sTop + 1 = readDirField e s.mem dirSUsedIdx :=
    Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hsR_lt)
  have hsK : (sTop + 1) * e.slabSize ≤ e.poolCap := by
    rw [hsu_eq]
    exact (Nat.le_add_right _ _).trans (hrep.st_eq.le.trans hrep.sum_le)
  have hraw0 := hrep.toPoolRawTailRep (extraSlack := 0) (Nat.add_zero _ ▸ hrep.sum_le)
  rw [Nat.add_zero, ← hsu_eq] at hraw0
  obtain ⟨hc_u, hqK_u, _, _⟩ := hrep.root_bounds u₁ hu
  have hbd := demote_dir_bounds hv.hslab hu qPrev (readDirField e s.mem (dirRootSlabIdx e u₁ qPrev))
    (by stride_omega) (by stride_omega)
  have hmrs : e.tableCap1 / e.slabSize + 1 = maxRootSlabs e :=
    (congrArg (fun x => e.tableCap1 / x + 1) (max_eq_left hv.hslab)).symm
  dsimp only [demoteSwapIfLtGenProg]
  rw [hmrs, show 12 * e.slabSize + 20 = 2 + (2 + (12 * e.slabSize + 16)) from by omega]
  refine ((readDirField_framedTriple hv hfr hbd.su_lt).mono le_rfl
    fun rSU t0 ⟨hrSU, ht0⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [ht0, hrSU]
  refine ((readDirField_framedTriple hv hfr hbd.rs_lt).mono le_rfl
    fun rSR t1 ⟨hrSR, ht1⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [ht1, hrSR]
  set sRem := readDirField e s.mem (dirRootSlabIdx e u₁ qPrev)
  by_cases hlt : sRem < sTop
  · rw [ite_eq_left hlt]
    exact demoteSwap_lt_framed hv hwf hfr hptr hrep hu hq_lt hsu_eq hsK rfl hlt hvR_sl hraw0 hbd
  · rw [ite_eq_right hlt]
    have hsRem_eq : sRem = sTop :=
      Nat.le_antisymm (Nat.lt_add_one_iff.mp (hsu_eq ▸ hsR_lt)) (Nat.not_lt.mp hlt)
    refine Memory.FramedTriple.pure ⟨rfl, rfl, hwf, hsK, hsu_eq.symm, rfl, fun _ _ => rfl,
      fun off hoff => hsRem_eq ▸ hvR_sl off hoff, fun u hu' j hj hne => ?_,
      fun sb hsb => ?_, hraw0, fun _ _ _ => rfl⟩
    · obtain ⟨hsb_lt, hsr, hso, hps⟩ := hrep.slab_fwd u hu' j hj
      refine ⟨Nat.lt_of_le_of_ne (Nat.lt_add_one_iff.mp (hsu_eq ▸ hsb_lt)) fun he => ?_,
        hsr, hso, hps⟩
      rw [he, ← hsRem_eq] at hsr hso
      exact hne ⟨hsr.symm.trans hsrR, hso.symm.trans hsoR⟩
    · obtain ⟨hu_b, hj_b, hrs_b⟩ := hrep.slab_bwd sb (hsu_eq ▸ Nat.lt_succ_of_lt hsb)
      exact ⟨hu_b, hj_b, fun ⟨hr, ho⟩ => by
        rw [hr, ho] at hrs_b
        exact absurd (hrs_b.symm.trans hsRem_eq) (Nat.ne_of_lt hsb), hrs_b⟩

/-! ## Section 3: Inline Non-Vacuity Witness -/

private def sampleDemoteEnv : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 140,
    numRoots := 1, tableCap1 := 4, poolCap := 4, slabSize := 2, ptrBits := 5, valBits := 4 }

private def sampleDemoteVals : ℕ → ℕ → ℕ
  | 0, 0 => 5
  | 0, 1 => 6
  | 0, 2 => 11
  | 0, 3 => 12
  | _, _ => 0

private def sampleDemoteMem (a : ℕ) : ℕ :=
  if a = 0 then 2 + (2 <<< 10) + (1 <<< 20) + (1 <<< 50)
  else if a = 2 then (5 <<< 12) + (6 <<< 16) + (11 <<< 20) + (12 <<< 24)
  else if a = 12 then 77
  else 0

private theorem sampleDemote_rep :
    RootPoolRep 16 sampleDemoteEnv (fun _ => 4) sampleDemoteVals sampleDemoteMem := by
  have hsu : readDirField sampleDemoteEnv sampleDemoteMem dirSUsedIdx = 2 := by decide
  have htu : readDirField sampleDemoteEnv sampleDemoteMem dirTUsedIdx = 0 := by decide
  have hq0 : readDirField sampleDemoteEnv sampleDemoteMem (dirSlabCntIdx 0) = 2 := by decide
  refine RootPoolRep.of_rawTail (lowBound := 4) (by decide) ?_ (fun u hu => ?_)
    (fun u hu j hj => ?_) (fun sb hsb => ?_) ⟨by
      rw [htu]
      decide,
      fun u o hao => absurd hao.2 (by
        rw [Nat.lt_one_iff.mp hao.1, hq0]
        exact Nat.not_lt_zero _),
      fun u o hao => absurd hao.2 (by
        rw [Nat.lt_one_iff.mp hao.1, hq0]
        exact Nat.not_lt_zero _),
      fun t ht => absurd ht (by
        rw [htu]
        exact Nat.not_lt_zero _)⟩
  · rw [hsu, htu]
    decide
  · rw [Nat.lt_one_iff.mp hu, hq0]
    exact ⟨by decide, by decide, by decide, fun idx hidx => by
      rcases idx with _ | _ | _ | _ | _ <;> first | decide | omega⟩
  · rw [Nat.lt_one_iff.mp hu, hq0] at hj
    rw [Nat.lt_one_iff.mp hu]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h0
    · refine ⟨by decide, by decide, by decide, fun off hoff => ?_⟩
      dsimp only [sampleDemoteEnv] at hoff
      rcases off with _ | _ | _ <;> first | decide | omega
    · rw [Nat.lt_one_iff.mp h0]
      refine ⟨by decide, by decide, by decide, fun off hoff => ?_⟩
      dsimp only [sampleDemoteEnv] at hoff
      rcases off with _ | _ | _ <;> first | decide | omega
  · rw [hsu] at hsb
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hsb) with rfl | h0
    · exact ⟨by decide, by decide, by decide⟩
    · rw [Nat.lt_one_iff.mp h0]
      exact ⟨by decide, by decide, by decide⟩

private example :
    ∃ (e : RootPoolEnv) (s1 : Memory.State),
      DemoteSwapIfLtPre 64 (e, (0, 0)) s1 ∧
      Memory.WellFormed 64 s1 ∧
      let r := (Memory.spec 64).clientResult s1 (demoteSwapIfLtGenProg (e, (0, 0)))
      let s2 := (Memory.spec 64).clientState s1 (demoteSwapIfLtGenProg (e, (0, 0)))
      r = 1 ∧ s2.mem ≠ s1.mem ∧ s2.mem 12 = 77 ∧
      readDirField e s2.mem dirSUsedIdx = 2 ∧
      readDirField e s2.mem (dirRootSlabIdx e 0 1) = 0 ∧
      readDirField e s2.mem (dirSlabOwnerRootIdx e 0) = 0 ∧
      readDirField e s2.mem (dirSlabOwnerOrdIdx e 0) = 1 ∧
      readPoolSlot e s2.mem 0 = 11 ∧ readPoolSlot e s2.mem 1 = 12 ∧
      readPoolSlot e s2.mem 2 = 5 ∧ readPoolSlot e s2.mem 3 = 6 := by
  let s1 : Memory.State := { mem := sampleDemoteMem, frontier := 10 }
  have hwf1 : Memory.WellFormed 64 s1 := ⟨by decide, fun a => by
    dsimp only [s1, sampleDemoteMem]
    split_ifs <;> decide⟩
  have hv0 : RootPoolEnvValid 64 156 16 sampleDemoteEnv :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  have hfr0 : sampleDemoteEnv.streamBase + packedWords 156 1 64 ≤ s1.frontier := by decide
  have hptr0 : RootPoolPtrBounds sampleDemoteEnv := ⟨by decide, by decide, by decide⟩
  have fSwap := demoteSwapIfLt_framedTriple hv0 hwf1 hfr0 hptr0 sampleDemote_rep (u₁ := 0)
    (qPrev := 0) (by decide) (by decide)
  obtain ⟨hr2, hfr2, _, _, hsu2, _, _, htop2, hfwd2, _, _, _⟩ := fSwap.post
  obtain ⟨hlt1, hsr01, hso01, hp01⟩ := hfwd2 0 (by decide) 1 (by decide)
    (by intro ⟨_, h⟩
        exact absurd h (by decide))
  have hsu1 : readDirField sampleDemoteEnv s1.mem dirSUsedIdx = 2 := by decide
  have hrs01 : readDirField sampleDemoteEnv _ (dirRootSlabIdx sampleDemoteEnv 0 1) = 0 :=
    Nat.lt_one_iff.mp (hsu1 ▸ hlt1)
  rw [hrs01] at hsr01 hso01 hp01
  refine ⟨sampleDemoteEnv, s1, ⟨156, 16, (fun _ => 4), sampleDemoteVals, hv0, hfr0,
      hptr0, sampleDemote_rep, by decide, by decide⟩, hwf1,
    hr2.trans (by rw [hsu1]), ?_,
    (Memory.FramedTriple.mem_eq_of_frontier_eq fSwap hfr2 12 (by decide)).trans rfl,
    hsu2.trans (by rw [hsu1]), hrs01, hsr01, hso01, hp01 0 (by decide), hp01 1 (by decide),
    ?_, ?_⟩
  · intro hm
    have h0 := (congrArg (fun m => readPoolSlot sampleDemoteEnv m 0) hm).symm.trans
      (hp01 0 (by decide))
    rw [show readPoolSlot sampleDemoteEnv s1.mem 0 = 5 from by decide] at h0
    exact absurd h0 (by decide)
  · have h := htop2 0 (by decide)
    rw [hsu1] at h
    exact h
  · have h := htop2 1 (by decide)
    rw [hsu1] at h
    exact h

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end
