/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Tail
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Shared Root Value Pool: `2 * K` Slab Promotion (`promoteRootSlabGenProg`)

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.2, 5.3,
and 5.6, `arXiv:2310.20536v1`, building on `RootPool.Base` and `RootPool.Tail`). Introduces
directory-pointer width bounds (`RootPoolPtrBounds`) and compiles `2 * K` slab promotion
(`promoteRootSlabGenProg`, `cost ≤ 46 * e.slabSize + 22`) using `forRangeProg` over
`Memory.FramedTriple` and `Realizes .exact`: moving the `K` lower tail entries `(u₁, 0 .. K - 1)`
into slab `sUsed`, shifting `(u₁, K .. 2 * K - 1)` down to `(u₁, 0 .. K - 1)`, and updating the
5 slab-directory header fields.

Amortized `O(1)` push-back (`rootSlabPot`, `rootPoolPot`, `poolPushBackGenProg`) and `O(N_1)`
directory initialization (`poolInitDirGenProg`) are deferred to `RootPool.Push`.

## Main definitions

* `RootPoolPtrBounds`: directory-entry width bounds ensuring `maxRootSlabs e`,
  `maxPoolSlabs e`, and `tailDirCap e` fit in `ptrBits`.
* `promoteRootSlabGenProg`, `PromoteRootSlabPre`: parameter-free (`¬ReadsWidth`) slab-promotion
  program and admissibility domain.

## Main results

* `promoteRootSlab_framedTriple`, `realizes_promoteRootSlabGen`: `Memory.FramedTriple`
  (`cost ≤ 46 * e.slabSize + 22`) and `Realizes .exact` certificates for `promoteRootSlabGenProg`.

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

/-! ## Section 1: Directory Pointer Bounds, Tail Headroom, and Layout Helpers -/

/-- Capacity preconditions ensuring all root-pool directory entries fit in `ptrBits`. -/
structure RootPoolPtrBounds (e : RootPoolEnv) : Prop where
  /-- Maximum slabs per root fits in `ptrBits`. -/
  maxRootSlabs_le : maxRootSlabs e ≤ 2 ^ e.ptrBits
  /-- Maximum slabs in the shared pool fits in `ptrBits`. -/
  maxPoolSlabs_le : maxPoolSlabs e ≤ 2 ^ e.ptrBits
  /-- Global tail-directory capacity fits in `ptrBits`. -/
  tailDir_le : tailDirCap e ≤ 2 ^ e.ptrBits

private structure DirGeomLt (w : ℕ) (e : RootPoolEnv) : Prop where
  mrs_w : e.tableCap1 / e.slabSize + 1 < 2 ^ w
  mps_w : e.poolCap / e.slabSize + 1 < 2 ^ w
  rslab_w : dirRootSlabOff e < 2 ^ w
  sor_w : dirSlabOwnerRootOff e < 2 ^ w
  soo_w : dirSlabOwnerOrdOff e < 2 ^ w
  rtail_w : dirRootTailPosOff e < 2 ^ w
  tor_w : dirTailOwnerRootOff e < 2 ^ w
  too_w : dirTailOwnerOrdOff e < 2 ^ w
  mul2K_w : e.numRoots * (2 * e.slabSize) < 2 ^ w
  td_w : tailDirCap e < 2 ^ w
  nr_w : e.numRoots < 2 ^ w
  twoK_w : 2 * e.slabSize < 2 ^ w
  mrs_mul_w : e.numRoots * (e.tableCap1 / e.slabSize + 1) < 2 ^ w

private theorem rootPool_dir_geom_lt {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) (hnr : 0 < e.numRoots) : DirGeomLt w e := by
  have hpow := rootPool_dirFields_lt_pow hv
  have hmax : max e.slabSize 1 = e.slabSize := max_eq_left hv.hslab
  have h1 : 1 ≤ maxRootSlabs e := Nat.le_add_left 1 _
  have h2 : maxRootSlabs e ≤ e.numRoots * maxRootSlabs e := Nat.le_mul_of_pos_left _ hnr
  have hbd : maxRootSlabs e < poolDirFields e ∧ maxPoolSlabs e < poolDirFields e ∧
      dirRootSlabOff e < poolDirFields e ∧ dirSlabOwnerRootOff e < poolDirFields e ∧
      dirSlabOwnerOrdOff e < poolDirFields e ∧ dirRootTailPosOff e < poolDirFields e ∧
      dirTailOwnerRootOff e < poolDirFields e ∧ dirTailOwnerOrdOff e < poolDirFields e ∧
      e.numRoots * (2 * e.slabSize) < poolDirFields e ∧ tailDirCap e < poolDirFields e ∧
      e.numRoots * maxRootSlabs e < poolDirFields e := by
    dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
      dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap] at h2 ⊢
    omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hbd
  dsimp only [maxRootSlabs, maxPoolSlabs] at a1 a2 a11
  rw [hmax] at a1 a2 a11
  have ha9 := a9.trans hpow
  exact ⟨a1.trans hpow, a2.trans hpow, a3.trans hpow, a4.trans hpow, a5.trans hpow,
    a6.trans hpow, a7.trans hpow, a8.trans hpow, ha9, a10.trans hpow,
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos zero_lt_two hv.hslab)).trans_lt ha9,
    (Nat.le_mul_of_pos_left _ hnr).trans_lt ha9, a11.trans hpow⟩

private structure DirIdxBounds (e : RootPoolEnv) (u₁ q s ord t : ℕ) : Prop where
  su : dirSUsedIdx < poolDirFields e
  tu : dirTUsedIdx < poolDirFields e
  cnt : dirSlabCntIdx u₁ < poolDirFields e
  rslab : dirRootSlabIdx e u₁ q < poolDirFields e
  sor : dirSlabOwnerRootIdx e s < poolDirFields e
  soo : dirSlabOwnerOrdIdx e s < poolDirFields e
  rtail : dirRootTailPosIdx e u₁ ord < poolDirFields e
  tor : dirTailOwnerRootIdx e t < poolDirFields e
  too : dirTailOwnerOrdIdx e t < poolDirFields e
  cnt_ge : 2 ≤ dirSlabCntIdx u₁
  cnt_lt : dirSlabCntIdx u₁ < dirRootSlabOff e
  rslab_ge : dirRootSlabOff e ≤ dirRootSlabIdx e u₁ q
  rslab_lt : dirRootSlabIdx e u₁ q < dirSlabOwnerRootOff e
  sor_ge : dirSlabOwnerRootOff e ≤ dirSlabOwnerRootIdx e s
  sor_lt : dirSlabOwnerRootIdx e s < dirSlabOwnerOrdOff e
  soo_ge : dirSlabOwnerOrdOff e ≤ dirSlabOwnerOrdIdx e s
  soo_lt : dirSlabOwnerOrdIdx e s < dirRootTailPosOff e
  rtail_ge : dirRootTailPosOff e ≤ dirRootTailPosIdx e u₁ ord
  rtail_lt : dirRootTailPosIdx e u₁ ord < dirTailOwnerRootOff e
  tor_ge : dirTailOwnerRootOff e ≤ dirTailOwnerRootIdx e t
  tor_lt : dirTailOwnerRootIdx e t < dirTailOwnerOrdOff e
  too_ge : dirTailOwnerOrdOff e ≤ dirTailOwnerOrdIdx e t

private theorem rootPool_dirIdx_bounds {e : RootPoolEnv}
    {u₁ q s ord t : ℕ} (hu : u₁ < e.numRoots) (hq : q < maxRootSlabs e)
    (hs_lt : s < maxPoolSlabs e) (hord : ord < 2 * e.slabSize) (ht : t < tailDirCap e) :
    DirIdxBounds e u₁ q s ord t := by
  have hm1 : u₁ * maxRootSlabs e + q < e.numRoots * maxRootSlabs e := by stride_omega
  have hm2 : u₁ * (2 * e.slabSize) + ord < e.numRoots * (2 * e.slabSize) := by stride_omega
  have hs1 : 1 ≤ maxRootSlabs e := Nat.le_add_left 1 _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    (dsimp only [dirSUsedIdx, dirTUsedIdx, dirSlabCntIdx, dirSlabCntOff, dirRootSlabIdx,
      dirSlabOwnerRootIdx, dirSlabOwnerOrdIdx, dirRootTailPosIdx, dirTailOwnerRootIdx,
      dirTailOwnerOrdIdx, poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
      dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap] at *
     omega)

private theorem rootPool_dirIdx_bounds_tail {e : RootPoolEnv}
    {u₁ ord t : ℕ} (hu : u₁ < e.numRoots) (hord : ord < 2 * e.slabSize)
    (ht : t < tailDirCap e) : DirIdxBounds e u₁ 0 0 ord t :=
  rootPool_dirIdx_bounds hu (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hord ht

private theorem DirIdxBounds.hdr_lt {e : RootPoolEnv} {u₁ q s ord t : ℕ}
    (b : DirIdxBounds e u₁ q s ord t) :
    dirSUsedIdx < dirSlabCntIdx u₁ ∧ dirSlabCntIdx u₁ < dirRootSlabIdx e u₁ q ∧
      dirRootSlabIdx e u₁ q < dirSlabOwnerRootIdx e s ∧
      dirSlabOwnerRootIdx e s < dirSlabOwnerOrdIdx e s ∧
      dirSlabOwnerOrdIdx e s < dirRootTailPosOff e :=
  ⟨Nat.lt_of_lt_of_le (by decide : dirSUsedIdx < 2) b.cnt_ge,
    b.cnt_lt.trans_le b.rslab_ge, b.rslab_lt.trans_le b.sor_ge,
    b.sor_lt.trans_le b.soo_ge, b.soo_lt⟩

private theorem DirIdxBounds.tor_ge_rtOff {e : RootPoolEnv} {u₁ q s ord t : ℕ}
    (b : DirIdxBounds e u₁ q s ord t) : dirRootTailPosOff e ≤ dirTailOwnerRootIdx e t :=
  b.rtail_ge.trans (b.rtail_lt.le.trans b.tor_ge)

private theorem DirIdxBounds.too_ge_rtOff {e : RootPoolEnv} {u₁ q s ord t : ℕ}
    (b : DirIdxBounds e u₁ q s ord t) : dirRootTailPosOff e ≤ dirTailOwnerOrdIdx e t :=
  b.tor_ge_rtOff.trans (b.tor_lt.le.trans b.too_ge)

private theorem DirIdxBounds.rtail_ne_tu {e : RootPoolEnv} {u₁ q s ord t : ℕ}
    (b : DirIdxBounds e u₁ q s ord t) : dirRootTailPosIdx e u₁ ord ≠ dirTUsedIdx := by
  have ⟨_, h1, h2, h3, h4⟩ := b.hdr_lt
  exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : dirTUsedIdx < 2) b.cnt_ge)
    ((h1.trans (h2.trans (h3.trans h4))).le.trans b.rtail_ge))

private theorem DirIdxBounds.too_ne_tu {e : RootPoolEnv} {u₁ q s ord t : ℕ}
    (b : DirIdxBounds e u₁ q s ord t) : dirTailOwnerOrdIdx e t ≠ dirTUsedIdx := by
  have ⟨_, h1, h2, h3, h4⟩ := b.hdr_lt
  exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide : dirTUsedIdx < 2) b.cnt_ge)
    ((h1.trans (h2.trans (h3.trans h4))).le.trans b.too_ge_rtOff))

private theorem DirIdxBounds.rtail_lt_tor_of {e : RootPoolEnv}
    {u₁ q₁ s₁ ord₁ t₁ u₂ q₂ s₂ ord₂ t₂ : ℕ}
    (b₁ : DirIdxBounds e u₁ q₁ s₁ ord₁ t₁) (b₂ : DirIdxBounds e u₂ q₂ s₂ ord₂ t₂) :
    dirRootTailPosIdx e u₁ ord₁ < dirTailOwnerRootIdx e t₂ :=
  b₁.rtail_lt.trans_le b₂.tor_ge

private theorem DirIdxBounds.rtail_lt_too_of {e : RootPoolEnv}
    {u₁ q₁ s₁ ord₁ t₁ u₂ q₂ s₂ ord₂ t₂ : ℕ}
    (b₁ : DirIdxBounds e u₁ q₁ s₁ ord₁ t₁) (b₂ : DirIdxBounds e u₂ q₂ s₂ ord₂ t₂) :
    dirRootTailPosIdx e u₁ ord₁ < dirTailOwnerOrdIdx e t₂ :=
  (b₁.rtail_lt_tor_of b₂).trans (b₂.tor_lt.trans_le b₂.too_ge)

private theorem DirIdxBounds.tor_lt_too_of {e : RootPoolEnv}
    {u₁ q₁ s₁ ord₁ t₁ u₂ q₂ s₂ ord₂ t₂ : ℕ}
    (b₁ : DirIdxBounds e u₁ q₁ s₁ ord₁ t₁) (b₂ : DirIdxBounds e u₂ q₂ s₂ ord₂ t₂) :
    dirTailOwnerRootIdx e t₁ < dirTailOwnerOrdIdx e t₂ :=
  b₁.tor_lt.trans_le b₂.too_ge

private theorem dirTailOwnerOrdIdx_ne {e : RootPoolEnv} {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    dirTailOwnerOrdIdx e t₁ ≠ dirTailOwnerOrdIdx e t₂ := fun heq => by
  dsimp only [dirTailOwnerOrdIdx] at heq
  omega

private theorem shiftAct_k_mem {e : RootPoolEnv} {u₁ k : ℕ} {activeBase : ℕ → ℕ → Prop}
    (hk : k < e.slabSize) :
    (if u₁ = u₁ then e.slabSize + k < k ∨ (e.slabSize + k ≤ e.slabSize + k ∧
      e.slabSize + k < 2 * e.slabSize) else activeBase u₁ (e.slabSize + k)) := by
  rw [ite_eq_left rfl]
  exact Or.inr ⟨le_rfl, by omega⟩

private theorem shiftAct_prev {e : RootPoolEnv} {u₁ k : ℕ} {activeBase : ℕ → ℕ → Prop}
    {u o : ℕ} (hne : ¬(u = u₁ ∧ o = k))
    (hao : if u = u₁ then o < k + 1 ∨ (e.slabSize + (k + 1) ≤ o ∧ o < 2 * e.slabSize)
      else activeBase u o) :
    if u = u₁ then o < k ∨ (e.slabSize + k ≤ o ∧ o < 2 * e.slabSize) else activeBase u o := by
  by_cases hu : u = u₁
  · subst u
    rw [ite_eq_left rfl] at hao ⊢
    rcases hao with h1 | ⟨h1, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, h2⟩
  · rw [ite_eq_right hu] at hao ⊢
    exact hao

private theorem shiftAct_step {e : RootPoolEnv} {u₁ k : ℕ} {activeBase : ℕ → ℕ → Prop}
    {u o : ℕ} (hne : ¬(u = u₁ ∧ o = e.slabSize + k))
    (hao : if u = u₁ then o < k ∨ (e.slabSize + k ≤ o ∧ o < 2 * e.slabSize)
      else activeBase u o) :
    if u = u₁ then o < k + 1 ∨ (e.slabSize + (k + 1) ≤ o ∧ o < 2 * e.slabSize)
      else activeBase u o := by
  by_cases hu : u = u₁
  · subst u
    rw [ite_eq_left rfl] at hao ⊢
    rcases hao with h1 | ⟨h1, h2⟩
    · exact Or.inl (h1.trans (Nat.lt_succ_self k))
    · exact Or.inr ⟨by omega, h2⟩
  · rw [ite_eq_right hu] at hao ⊢
    exact hao

private structure DirOffsets (e : RootPoolEnv) : Prop where
  rslab : 2 + e.numRoots = dirRootSlabOff e
  sor : dirRootSlabOff e + e.numRoots * (e.tableCap1 / e.slabSize + 1) = dirSlabOwnerRootOff e
  soo : dirSlabOwnerRootOff e + (e.poolCap / e.slabSize + 1) = dirSlabOwnerOrdOff e
  rtail : dirSlabOwnerOrdOff e + (e.poolCap / e.slabSize + 1) = dirRootTailPosOff e
  two_mps : 2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1) +
    2 * (e.poolCap / e.slabSize + 1) = dirRootTailPosOff e
  tor : dirRootTailPosOff e + e.numRoots * (2 * e.slabSize) = dirTailOwnerRootOff e
  too : dirTailOwnerRootOff e + (2 * e.numRoots * e.slabSize + 2) = dirTailOwnerOrdOff e

private theorem dir_offsets_eq (e : RootPoolEnv) (hs : 0 < e.slabSize) : DirOffsets e := by
  have hm : max e.slabSize 1 = e.slabSize := max_eq_left hs
  refine ⟨rfl, ?_, ?_, ?_, by
      dsimp only [dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff,
        maxRootSlabs, maxPoolSlabs]
      rw [hm]
      omega,
      rfl, rfl⟩ <;>
    (dsimp only [dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
      dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, maxRootSlabs, maxPoolSlabs,
      tailDirCap]
     rw [hm])

private theorem rootPool_coord_fit_left {w : ℕ} {β γ : Type} [WordEncoding β] [WordEncoding γ]
    {e : RootPoolEnv} {r1 : β} {r2 : γ}
    (hwords : ∀ i, Fits w (WordEncoding.encode ((e, r1), r2) i)) (k : Fin 10) :
    encRootPoolEnv e k < 2 ^ w := by
  have hk := hwords (Fin.castAdd (WordEncoding.width γ) (Fin.castAdd (WordEncoding.width β) k))
  change Fits w (appendWords (WordEncoding.encode (α := RootPoolEnv × β))
    (WordEncoding.encode (α := γ)) ((e, r1), r2) _) at hk
  rw [appendWords_castAdd] at hk
  change Fits w (appendWords encRootPoolEnv (WordEncoding.encode (α := β)) (e, r1) _) at hk
  rwa [appendWords_castAdd] at hk

private theorem rootPool_dims_fit_w {w : ℕ} {β : Type} [WordEncoding β] {e : RootPoolEnv}
    {rest : β} (hwords : ∀ i, Fits w (WordEncoding.encode (e, rest) i)) :
    e.tableCap1 < 2 ^ w ∧ e.poolCap < 2 ^ w ∧ e.slabSize < 2 ^ w := by
  have htc := rootPool_coord_fit hwords 5
  have hpc := rootPool_coord_fit hwords 6
  have hK := rootPool_coord_fit hwords 7
  rw [encRootPoolEnv_coord_5] at htc
  rw [encRootPoolEnv_coord_6] at hpc
  rw [encRootPoolEnv_coord_7] at hK
  exact ⟨htc, hpc, hK⟩

private theorem rootPool_tail_lt_ptr {e : RootPoolEnv} (hnr : 0 < e.numRoots)
    (hptr : RootPoolPtrBounds e) {j : ℕ} (hj : j < e.slabSize) : j < 2 ^ e.ptrBits := by
  have h1 := Nat.le_mul_of_pos_left e.slabSize (by omega : 0 < 2 * e.numRoots)
  have h2 := hptr.tailDir_le
  dsimp only [tailDirCap] at h2
  omega

/-! ## Section 2: `K`-Step Tail-to-Slab Move Loop (`forRangeProg`) -/

private def promoteMoveStepGenProg : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((e, (u₁, sNew)), i) => do
    let vi ← poolRawTailRemoveGenProg (e, (u₁, i))
    writePoolSlotGenProg (e, (sNew * e.slabSize + i, vi))

private def PromoteMoveStepPre (w : ℕ) : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((e, (u₁, sNew)), i), s =>
    ∃ totalBits V active tVals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      PoolRawTailRep V e (sNew * e.slabSize + i) active tVals s.mem ∧
      active u₁ i

private theorem promoteMoveStep_cost (x : (RootPoolEnv × (ℕ × ℕ)) × ℕ) (t : Memory.State) :
    1 ≤ memoryCost (promoteMoveStepGenProg x) t := by
  rcases x with ⟨⟨e, ⟨u₁, sNew⟩⟩, i⟩
  dsimp only [promoteMoveStepGenProg]
  rw [memoryCost_bind', memoryCost_writePoolSlotGenProg]
  omega

private theorem realizes_promoteMoveStepGen :
    Realizes .exact promoteMoveStepGenProg WordEncoding.encode WordEncoding.encode
      PromoteMoveStepPre (fun _ _ => 0) := by
  realize [realizes_poolRawTailRemoveGen, realizes_writePoolSlotGen]
  all_goals
    rcases d with ⟨⟨e, ⟨u₁, sNew⟩⟩, i⟩
    obtain ⟨totalBits, V, active, tVals, hv, hfr, hptr, hraw, hact⟩ := h
    have hft := poolRawTailRemove_framedTriple hv hmem hfr hptr.tailDir_le hraw hact
    obtain ⟨hft_r, hft_fr, hft_raw, _⟩ := hft.post
    have hfr_rm : ((Memory.spec 0).clientState s (poolRawTailRemoveGenProg (e, (u₁, i)))).frontier =
        s.frontier :=
      (congrArg Memory.State.frontier (clientState_width w _ _)).symm.trans hft_fr
    have hres_rm : (Memory.spec 0).clientResult s (poolRawTailRemoveGenProg (e, (u₁, i))) =
        tVals u₁ i :=
      (clientResult_width w _ _).symm.trans hft_r
    have hpc_w : e.poolCap < 2 ^ w := by
      have hk := rootPool_coord_fit_left hwords 6
      rwa [encRootPoolEnv_coord_6] at hk
    obtain ⟨_, _, hval_lt⟩ := hraw.active_bounds u₁ i hact
    have hlb := hft_raw.low_le
    dsimp only [PoolRawTailRemovePre, WritePoolSlotPre, Fits] at *
    first
    | exact ⟨totalBits, V, sNew * e.slabSize + i, active, tVals, hv, hfr, hptr.tailDir_le, hraw,
        hact⟩
    | exact ⟨totalBits, V, hv, hfr_rm ▸ hfr, by omega, hres_rm ▸ hval_lt⟩
    | omega

private theorem promoteMoveStep_framed {w totalBits V u₁ sNew k : ℕ} {e : RootPoolEnv}
    {active₀ : ℕ → ℕ → Prop} {tVals₀ : ℕ → ℕ → ℕ} {s₀ t : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf_t : Memory.WellFormed w t)
    (hfr₀ : e.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) (hptr : RootPoolPtrBounds e)
    (hfr_t : t.frontier = s₀.frontier)
    (hraw_k : PoolRawTailRep V e (sNew * e.slabSize + k)
      (fun u o => active₀ u o ∧ ¬(u = u₁ ∧ o < k)) tVals₀ t.mem)
    (hk_act : active₀ u₁ k)
    (htu_k : readDirField e t.mem dirTUsedIdx + k = readDirField e s₀.mem dirTUsedIdx)
    (hdir_k : ∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
      readDirField e t.mem fidx = readDirField e s₀.mem fidx)
    (hlow_k : ∀ p < sNew * e.slabSize, readPoolSlot e t.mem p = readPoolSlot e s₀.mem p)
    (hslab_k : ∀ j < k, readPoolSlot e t.mem (sNew * e.slabSize + j) = tVals₀ u₁ j)
    (hdis_k : ∀ off width,
      (off + width ≤ e.dirBitOff ∨
        (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
        e.valPoolBitOff + poolValBits e ≤ off) →
      readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₀.mem) :
    Memory.FramedTriple w t (promoteMoveStepGenProg ((e, (u₁, sNew)), k)) 36
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t' =>
      t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
      PoolRawTailRep V e (sNew * e.slabSize + (k + 1))
        (fun u o => active₀ u o ∧ ¬(u = u₁ ∧ o < k + 1)) tVals₀ t'.mem ∧
      readDirField e t'.mem dirTUsedIdx + (k + 1) = readDirField e s₀.mem dirTUsedIdx ∧
      (∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
        readDirField e t'.mem fidx = readDirField e s₀.mem fidx) ∧
      (∀ p < sNew * e.slabSize, readPoolSlot e t'.mem p = readPoolSlot e s₀.mem p) ∧
      (∀ j < k + 1, readPoolSlot e t'.mem (sNew * e.slabSize + j) = tVals₀ u₁ j) ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  have hk_a : active₀ u₁ k ∧ ¬(u₁ = u₁ ∧ k < k) := ⟨hk_act, fun ⟨_, h⟩ => by omega⟩
  have hrm := poolRawTailRemove_framedTriple hv hwf_t (hfr_t ▸ hfr₀) hptr.tailDir_le hraw_k hk_a
  obtain ⟨_, _, hval_lt⟩ := hraw_k.active_bounds u₁ k hk_a
  obtain ⟨_, _, hrm_raw, _⟩ := hrm.post
  have hlb_A := hrm_raw.low_le
  dsimp only [promoteMoveStepGenProg]
  rw [show (36 : ℕ) = 32 + 4 from rfl]
  refine ((hrm.wellFormed hwf_t).mono le_rfl
    fun v tA ⟨⟨hv_eq, hfrA, hrawA, htuA, hdirA, hlowA, hdisA⟩, hwfA⟩ => ?_).bind_same
  rw [hv_eq]
  have hft_wp := writePoolSlot_framedTriple hv hwfA (hfrA ▸ hfr_t ▸ hfr₀)
    (by omega : sNew * e.slabSize + k < e.poolCap) hval_lt
  refine (hft_wp.wellFormed hwfA).mono le_rfl
    fun _ t' ⟨⟨hfr', hp_new, hp_oth, hdir', hdis'⟩, hwf_t'⟩ => ?_
  have hact_eq : (fun u o => (active₀ u o ∧ ¬(u = u₁ ∧ o < k)) ∧ ¬(u = u₁ ∧ o = k)) =
      (fun u o => active₀ u o ∧ ¬(u = u₁ ∧ o < k + 1)) := by
    ext u o
    exact ⟨fun ⟨⟨ha, hn1⟩, hn2⟩ => ⟨ha, fun ⟨hu, hlt⟩ => by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
      · exact hn2 ⟨hu, rfl⟩
      · exact hn1 ⟨hu, hlt'⟩⟩, fun ⟨ha, hn⟩ =>
      ⟨⟨ha, fun ⟨hu, hlt⟩ => hn ⟨hu, hlt.trans (Nat.lt_succ_self k)⟩⟩,
        fun ⟨hu, heq⟩ => hn ⟨hu, heq ▸ Nat.lt_succ_self k⟩⟩⟩
  have htu_lt : dirTUsedIdx < poolDirFields e := by
    dsimp only [dirTUsedIdx, poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff,
      dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap]
    omega
  have hraw_next : PoolRawTailRep V e (sNew * e.slabSize + (k + 1))
      (fun u o => active₀ u o ∧ ¬(u = u₁ ∧ o < k + 1)) tVals₀ t'.mem := by
    rw [← hact_eq, ← Nat.add_assoc]
    exact hrawA.congr (hdir' _ htu_lt) (fun idx _ hidx => hdir' idx hidx)
      fun _ hlow _ => hp_oth _ (by omega)
  have hrt_le : dirRootTailPosOff e ≤ poolDirFields e := by
    dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff]
    omega
  refine ⟨hfr'.trans (hfrA.trans hfr_t), hwf_t', hraw_next, by
      rw [hdir' _ htu_lt]
      omega,
    fun fidx hf hne => by rw [hdir' fidx (by omega), hdirA fidx hf hne, hdir_k fidx hf hne],
    fun p hp => by rw [hp_oth p (by omega), hlowA p (by omega), hlow_k p hp],
    fun j hj => by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · exact hp_new
      · rw [hp_oth _ (by omega), hlowA _ (by omega), hslab_k j hj'],
    fun off width hd => by
      rw [hdis' off width (hd.elim (fun h1 => Or.inl (h1.trans (le_trans (Nat.le_add_right _ _)
          hv.hdir_val))) (fun h2 => h2.elim (fun ⟨_, h2b⟩ => Or.inl h2b) Or.inr)),
        hdisA off width hd, hdis_k off width hd]⟩

private def promoteMoveLoopProg : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.Prog Unit :=
  fun (env, n) => forRangeProg promoteMoveStepGenProg env n

private theorem realizes_promoteMoveLoop :
    Realizes .exact promoteMoveLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (env, n) s => forRangeSafe promoteMoveStepGenProg PromoteMoveStepPre w env n s)
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_promoteMoveStepGen promoteMoveStep_cost

private theorem promoteMoveLoop_framed {w totalBits V u₁ sNew fuel : ℕ} {e : RootPoolEnv}
    {active₀ : ℕ → ℕ → Prop} {tVals₀ : ℕ → ℕ → ℕ} {s₀ : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf₀ : Memory.WellFormed w s₀)
    (hfr₀ : e.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) (hptr : RootPoolPtrBounds e)
    (hraw₀ : PoolRawTailRep V e (sNew * e.slabSize) active₀ tVals₀ s₀.mem)
    (hact₀ : ∀ j < fuel, active₀ u₁ j) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    forRangeSafe promoteMoveStepGenProg PromoteMoveStepPre w (e, (u₁, sNew)) fuel s₀ ∧
    Memory.FramedTriple w s₀ (promoteMoveLoopProg ((e, (u₁, sNew)), fuel)) (36 * fuel) S
      fun () t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        PoolRawTailRep V e (sNew * e.slabSize + fuel)
          (fun u o => active₀ u o ∧ ¬(u = u₁ ∧ o < fuel)) tVals₀ t.mem ∧
        readDirField e t.mem dirTUsedIdx + fuel = readDirField e s₀.mem dirTUsedIdx ∧
        (∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
          readDirField e t.mem fidx = readDirField e s₀.mem fidx) ∧
        (∀ p < sNew * e.slabSize, readPoolSlot e t.mem p = readPoolSlot e s₀.mem p) ∧
        (∀ j < fuel, readPoolSlot e t.mem (sNew * e.slabSize + j) = tVals₀ u₁ j) ∧
        (∀ off width,
          (off + width ≤ e.dirBitOff ∨
            (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
            e.valPoolBitOff + poolValBits e ≤ off) →
          readBitsAt e.streamBase off width w t.mem =
            readBitsAt e.streamBase off width w s₀.mem) := by
  intro S
  let inv : ℕ → Memory.State → Prop := fun k t =>
    t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
    PoolRawTailRep V e (sNew * e.slabSize + k)
      (fun u o => active₀ u o ∧ ¬(u = u₁ ∧ o < k)) tVals₀ t.mem ∧
    readDirField e t.mem dirTUsedIdx + k = readDirField e s₀.mem dirTUsedIdx ∧
    (∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
      readDirField e t.mem fidx = readDirField e s₀.mem fidx) ∧
    (∀ p < sNew * e.slabSize, readPoolSlot e t.mem p = readPoolSlot e s₀.mem p) ∧
    (∀ j < k, readPoolSlot e t.mem (sNew * e.slabSize + j) = tVals₀ u₁ j) ∧
    (∀ off width,
      (off + width ≤ e.dirBitOff ∨
        (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
        e.valPoolBitOff + poolValBits e ≤ off) →
      readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₀.mem)
  refine forRangeProg_framed inv ⟨rfl, hwf₀, ?_, Nat.add_zero _, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ ?_
    (fun t hi _ => hi)
  · have hact_eq : (fun u o => active₀ u o ∧ ¬(u = u₁ ∧ o < 0)) = active₀ := by
      ext u o
      simp only [Nat.not_lt_zero, and_false, not_false_eq_true, and_true]
    rw [Nat.add_zero, hact_eq]
    exact hraw₀
  · intro k hk t ⟨hfr_t, hwf_t, hraw_k, htu_k, hdir_k, hlow_k, hslab_k, hdis_k⟩ _
    exact ⟨⟨totalBits, V, _, tVals₀, hv, hfr_t ▸ hfr₀, hptr, hraw_k,
        ⟨hact₀ k hk, fun ⟨_, h⟩ => by omega⟩⟩,
      promoteMoveStep_framed hv hwf_t hfr₀ hptr hfr_t hraw_k (hact₀ k hk) htu_k hdir_k hlow_k
        hslab_k hdis_k⟩

/-! ## Section 3: `K`-Step Tail-Ordinal Shift Loop (`forRangeProg`) -/

private def promoteShiftOrdStepGenProg : (RootPoolEnv × ℕ) × ℕ → Memory.Prog Unit
  | ((e, u₁), j) => do
    let mrs ← pure (e.tableCap1 / e.slabSize + 1)
    let mps ← pure (e.poolCap / e.slabSize + 1)
    let offTP ← pure (2 + e.numRoots + e.numRoots * mrs + 2 * mps)
    let offTR ← pure (offTP + e.numRoots * (2 * e.slabSize))
    let offTO ← pure (offTR + (2 * e.numRoots * e.slabSize + 2))
    let baseU ← pure (offTP + u₁ * (2 * e.slabSize))
    let tPos ← readDirFieldGenProg (e, baseU + (e.slabSize + j))
    writeDirFieldGenProg (e, (baseU + j, tPos))
    writeDirFieldGenProg (e, (offTO + tPos, j))

private def PromoteShiftOrdStepPre (w : ℕ) : (RootPoolEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, u₁), j), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      u₁ < e.numRoots ∧ j < e.slabSize ∧
      readDirField e s.mem (dirRootTailPosIdx e u₁ (e.slabSize + j)) < tailDirCap e

private theorem promoteShiftOrdStep_cost (x : (RootPoolEnv × ℕ) × ℕ) (t : Memory.State) :
    1 ≤ memoryCost (promoteShiftOrdStepGenProg x) t := by
  rcases x with ⟨⟨e, u₁⟩, j⟩
  dsimp only [promoteShiftOrdStepGenProg]
  repeat rw [pure_bind]
  rw [memoryCost_bind', memoryCost_readDirFieldGenProg]
  omega

private theorem realizes_promoteShiftOrdStepGen :
    Realizes .exact promoteShiftOrdStepGenProg WordEncoding.encode WordEncoding.encode
      PromoteShiftOrdStepPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_writeDirFieldGen]
  all_goals
    rcases d with ⟨⟨e, u₁⟩, j⟩
    obtain ⟨totalBits, V, hv, hfr, hptr, hu, hj, htp⟩ := h
    have hg := rootPool_dir_geom_lt hv (Nat.lt_of_le_of_lt (Nat.zero_le _) hu)
    have ho := dir_offsets_eq e hv.hslab
    have hm1 : u₁ * (2 * e.slabSize) + (e.slabSize + j) < e.numRoots * (2 * e.slabSize) :=
      by stride_omega
    have hm2 : u₁ * (2 * e.slabSize) + j < e.numRoots * (2 * e.slabSize) := by stride_omega
    have hbo := rootPool_dirIdx_bounds_tail hu (by omega : e.slabSize + j < 2 * e.slabSize) htp
    have hbn := rootPool_dirIdx_bounds_tail hu (by omega : j < 2 * e.slabSize) htp
    have hj_ptr := rootPool_tail_lt_ptr (by omega) hptr hj
    dsimp only [ReadDirFieldPre, WriteDirFieldPre, Fits] at *
    have h2mps_sub : dirSlabOwnerRootOff e + 2 * (e.poolCap / e.slabSize + 1) =
        dirRootTailPosOff e := by
      rw [← ho.sor, ← ho.rslab, ho.two_mps]
    simp only [ho.rslab, ho.sor, h2mps_sub] at *
    try simp only [clientResult_readDirFieldGenProg] at *
    have hpow := rootPool_dirFields_lt_pow hv
    have htc_w : e.tableCap1 < 2 ^ w := by
      have h := rootPool_coord_fit_left hwords 5
      rwa [encRootPoolEnv_coord_5] at h
    have hpc_w : e.poolCap < 2 ^ w := by
      have h := rootPool_coord_fit_left hwords 6
      rwa [encRootPoolEnv_coord_6] at h
    have hK_w : e.slabSize < 2 ^ w := by
      have h := rootPool_coord_fit_left hwords 7
      rwa [encRootPoolEnv_coord_7] at h
    have h2mps : 2 * (e.poolCap / e.slabSize + 1) < 2 ^ w := by
      have := ho.two_mps
      have := hg.rtail_w
      omega
    have h2nrK : 2 * e.numRoots * e.slabSize < 2 ^ w := by
      have := hg.td_w
      dsimp only [tailDirCap] at *
      omega
    have h2nr : 2 * e.numRoots < 2 ^ w := (Nat.le_mul_of_pos_right _ hv.hslab).trans_lt h2nrK
    have hu2K : u₁ * (2 * e.slabSize) < 2 ^ w := by
      have := hg.mul2K_w
      omega
    obtain ⟨h_rslab, h_sor, h_soo, h_rtail, h_two, h_tor, h_too⟩ := ho
    obtain ⟨hmrs, hmps, hrslab, hsor, hsoo, hrtail, htor, htoo, hmul2K, htd, hnr, htwoK,
      hmrs_mul⟩ := hg
    first
    | exact ⟨totalBits, V, hv, hfr, hbo.rtail⟩
    | exact ⟨totalBits, V, hv, hfr.trans (frontier_le_clientState _ _), hbn.rtail,
        htp.trans_le hptr.tailDir_le⟩
    | exact ⟨totalBits, V, hv,
        (hfr.trans (frontier_le_clientState _ _)).trans (frontier_le_clientState _ _),
        hbo.too, hj_ptr⟩
    | (have h1 := hbo.rtail.trans hpow
       have h2 := hbn.rtail.trans hpow
       have h3 := hbo.too.trans hpow
       dsimp only [dirRootTailPosIdx, dirTailOwnerOrdIdx] at h1 h2 h3 htp
       omega)

private theorem shiftOrd_hd_tor {e : RootPoolEnv} {mem mem' : ℕ → ℕ} {u₁ k tPos t'' : ℕ}
    (hu : u₁ < e.numRoots) (hk : k < e.slabSize) (htp_tc : tPos < tailDirCap e)
    (hbo : DirIdxBounds e u₁ 0 0 (e.slabSize + k) tPos) (ht'' : t'' < tailDirCap e)
    (hd_eq : ∀ fidx, fidx ≠ dirRootTailPosIdx e u₁ k → fidx ≠ dirTailOwnerOrdIdx e tPos →
      readDirField e mem' fidx = readDirField e mem fidx) :
    readDirField e mem' (dirTailOwnerRootIdx e t'') =
      readDirField e mem (dirTailOwnerRootIdx e t'') := by
  have hbn := rootPool_dirIdx_bounds_tail hu (by omega : k < 2 * e.slabSize) htp_tc
  have hbt := rootPool_dirIdx_bounds_tail hu (by omega : k < 2 * e.slabSize) ht''
  exact hd_eq _ (hbn.rtail_lt_tor_of hbt).ne' (hbt.tor_lt_too_of hbo).ne

private theorem shiftOrd_hd_too {e : RootPoolEnv} {mem mem' : ℕ → ℕ} {u₁ k tPos t'' : ℕ}
    (hu : u₁ < e.numRoots) (hk : k < e.slabSize) (htp_tc : tPos < tailDirCap e)
    (hne : t'' ≠ tPos) (ht'' : t'' < tailDirCap e)
    (hd_eq : ∀ fidx, fidx ≠ dirRootTailPosIdx e u₁ k → fidx ≠ dirTailOwnerOrdIdx e tPos →
      readDirField e mem' fidx = readDirField e mem fidx) :
    readDirField e mem' (dirTailOwnerOrdIdx e t'') =
      readDirField e mem (dirTailOwnerOrdIdx e t'') := by
  have hbn := rootPool_dirIdx_bounds_tail hu (by omega : k < 2 * e.slabSize) htp_tc
  have hbt := rootPool_dirIdx_bounds_tail hu (by omega : k < 2 * e.slabSize) ht''
  exact hd_eq _ (hbn.rtail_lt_too_of hbt).ne' (dirTailOwnerOrdIdx_ne hne)

private theorem shiftOrd_hd_rt {e : RootPoolEnv} {mem mem' : ℕ → ℕ} {u₁ k tPos u o : ℕ}
    (hk : k < e.slabSize) (htp_tc : tPos < tailDirCap e)
    (hbo : DirIdxBounds e u₁ 0 0 (e.slabSize + k) tPos)
    (hu' : u < e.numRoots) (ho' : o < 2 * e.slabSize) (hne : ¬(u = u₁ ∧ o = k))
    (hd_eq : ∀ fidx, fidx ≠ dirRootTailPosIdx e u₁ k → fidx ≠ dirTailOwnerOrdIdx e tPos →
      readDirField e mem' fidx = readDirField e mem fidx) :
    readDirField e mem' (dirRootTailPosIdx e u o) =
      readDirField e mem (dirRootTailPosIdx e u o) := by
  have hbu := rootPool_dirIdx_bounds_tail hu' ho' htp_tc
  exact hd_eq _ (fun heq => hne (dirRootTailPosIdx_inj ho' (by omega) heq))
    (hbu.rtail_lt_too_of hbo).ne

private theorem promoteShiftOrdStep_active_bounds {V lowBound : ℕ} {e : RootPoolEnv} {u₁ k : ℕ}
    {activeBase : ℕ → ℕ → Prop} {uValsNew : ℕ → ℕ} {tValsBase : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hraw_k : PoolRawTailRep V e lowBound
      (fun u o => if u = u₁ then o < k ∨ (e.slabSize + k ≤ o ∧ o < 2 * e.slabSize)
        else activeBase u o)
      (fun u o => if u = u₁ then (if o < e.slabSize then uValsNew o else uValsNew (o - e.slabSize))
        else tValsBase u o) mem)
    (hk : k < e.slabSize) {u o : ℕ}
    (hao : if u = u₁ then o < k + 1 ∨ (e.slabSize + (k + 1) ≤ o ∧ o < 2 * e.slabSize)
      else activeBase u o) :
    u < e.numRoots ∧ o < 2 * e.slabSize ∧
      (if u = u₁ then (if o < e.slabSize then uValsNew o else uValsNew (o - e.slabSize))
        else tValsBase u o) < V := by
  by_cases huo : u = u₁ ∧ o = k
  · rcases huo with ⟨hu_eq, ho_eq⟩
    rw [hu_eq, ho_eq]
    obtain ⟨hu', _, hbd⟩ := hraw_k.active_bounds u₁ (e.slabSize + k) (shiftAct_k_mem hk)
    simp only [↓reduceIte, Nat.not_lt.mpr (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] at hbd
    simp only [↓reduceIte, ite_eq_left hk]
    exact ⟨hu', by omega, hbd⟩
  · exact hraw_k.active_bounds u o (shiftAct_prev huo hao)

private theorem promoteShiftOrdStep_tail_fwd {V lowBound u₁ k : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {uValsNew : ℕ → ℕ} {tValsBase : ℕ → ℕ → ℕ}
    {mem mem' : ℕ → ℕ} (hk : k < e.slabSize)
    (hraw_k : PoolRawTailRep V e lowBound
      (fun u o => if u = u₁ then o < k ∨ (e.slabSize + k ≤ o ∧ o < 2 * e.slabSize)
        else activeBase u o)
      (fun u o => if u = u₁ then (if o < e.slabSize then uValsNew o else uValsNew (o - e.slabSize))
        else tValsBase u o) mem)
    (htp_lt : readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)) <
      readDirField e mem dirTUsedIdx)
    (htor_k : readDirField e mem
      (dirTailOwnerRootIdx e (readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)))) = u₁)
    (htoo_k : readDirField e mem
      (dirTailOwnerOrdIdx e (readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)))) =
      e.slabSize + k)
    (hpv_k : readPoolSlot e mem
      (e.poolCap - 1 - readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k))) = uValsNew k)
    (htp_new : readDirField e mem' (dirRootTailPosIdx e u₁ k) =
      readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)))
    (hrd' : readDirField e mem'
      (dirTailOwnerOrdIdx e (readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)))) = k)
    (hd_tu : readDirField e mem' dirTUsedIdx = readDirField e mem dirTUsedIdx)
    (hd_tor : ∀ {t'}, t' < tailDirCap e →
      readDirField e mem' (dirTailOwnerRootIdx e t') =
        readDirField e mem (dirTailOwnerRootIdx e t'))
    (hd_too : ∀ {t'}, t' ≠ readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)) →
      t' < tailDirCap e →
      readDirField e mem' (dirTailOwnerOrdIdx e t') =
        readDirField e mem (dirTailOwnerOrdIdx e t'))
    (hd_rt : ∀ {u o}, u < e.numRoots → o < 2 * e.slabSize → ¬(u = u₁ ∧ o = k) →
      readDirField e mem' (dirRootTailPosIdx e u o) =
        readDirField e mem (dirRootTailPosIdx e u o))
    (hp_oth : ∀ p < e.poolCap, readPoolSlot e mem' p = readPoolSlot e mem p)
    (htp_tc : readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)) < tailDirCap e)
    (hu_pc : readDirField e mem dirTUsedIdx ≤ e.poolCap)
    (u o : ℕ)
    (hao : if u = u₁ then o < k + 1 ∨ (e.slabSize + (k + 1) ≤ o ∧ o < 2 * e.slabSize)
      else activeBase u o) :
    let tPos := readDirField e mem' (dirRootTailPosIdx e u o)
    tPos < readDirField e mem' dirTUsedIdx ∧
      readDirField e mem' (dirTailOwnerRootIdx e tPos) = u ∧
      readDirField e mem' (dirTailOwnerOrdIdx e tPos) = o ∧
      readPoolSlot e mem' (e.poolCap - 1 - tPos) =
        (if u = u₁ then (if o < e.slabSize then uValsNew o else uValsNew (o - e.slabSize))
         else tValsBase u o) := by
  dsimp only
  let sub_lt : ∀ x < e.poolCap, e.poolCap - 1 - x < e.poolCap := fun x hx => by omega
  by_cases huo : u = u₁ ∧ o = k
  · rw [huo.1, huo.2, htp_new, hd_tor htp_tc, htor_k, hrd', hd_tu,
      hp_oth _ (sub_lt _ (htp_lt.trans_le hu_pc)), hpv_k]
    exact ⟨htp_lt, rfl, rfl, by simp only [↓reduceIte, ite_eq_left hk]⟩
  · obtain ⟨ht_old, htr_old, hto_old, hpv_old⟩ := hraw_k.tail_fwd u o (shiftAct_prev huo hao)
    obtain ⟨hu', ho', _⟩ := hraw_k.active_bounds u o (shiftAct_prev huo hao)
    have hne_tp : readDirField e mem (dirRootTailPosIdx e u o) ≠
        readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)) := fun heq => by
      rw [show u = u₁ by rw [← htr_old, heq, htor_k],
        show o = e.slabSize + k by rw [← hto_old, heq, htoo_k], ite_eq_left rfl] at hao
      omega
    rw [hd_rt hu' ho' huo, hd_tu, hd_tor (ht_old.trans (Nat.lt_of_succ_lt hraw_k.tUsed_lt)),
      hd_too hne_tp (ht_old.trans (Nat.lt_of_succ_lt hraw_k.tUsed_lt)),
      hp_oth _ (sub_lt _ (ht_old.trans_le hu_pc))]
    exact ⟨ht_old, htr_old, hto_old, hpv_old⟩

private theorem promoteShiftOrdStep_tail_bwd {V lowBound u₁ k : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {uValsNew : ℕ → ℕ} {tValsBase : ℕ → ℕ → ℕ}
    {mem mem' : ℕ → ℕ} (hraw_k : PoolRawTailRep V e lowBound
      (fun u o => if u = u₁ then o < k ∨ (e.slabSize + k ≤ o ∧ o < 2 * e.slabSize)
        else activeBase u o)
      (fun u o => if u = u₁ then (if o < e.slabSize then uValsNew o else uValsNew (o - e.slabSize))
        else tValsBase u o) mem)
    (htor_k : readDirField e mem
      (dirTailOwnerRootIdx e (readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)))) = u₁)
    (htp_new : readDirField e mem' (dirRootTailPosIdx e u₁ k) =
      readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)))
    (hrd' : readDirField e mem'
      (dirTailOwnerOrdIdx e (readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)))) = k)
    (hd_tu : readDirField e mem' dirTUsedIdx = readDirField e mem dirTUsedIdx)
    (hd_tor : ∀ {t'}, t' < tailDirCap e →
      readDirField e mem' (dirTailOwnerRootIdx e t') =
        readDirField e mem (dirTailOwnerRootIdx e t'))
    (hd_too : ∀ {t'}, t' ≠ readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)) →
      t' < tailDirCap e →
      readDirField e mem' (dirTailOwnerOrdIdx e t') =
        readDirField e mem (dirTailOwnerOrdIdx e t'))
    (hd_rt : ∀ {u o}, u < e.numRoots → o < 2 * e.slabSize → ¬(u = u₁ ∧ o = k) →
      readDirField e mem' (dirRootTailPosIdx e u o) =
        readDirField e mem (dirRootTailPosIdx e u o))
    (htp_tc : readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)) < tailDirCap e)
    (t' : ℕ) (ht' : t' < readDirField e mem' dirTUsedIdx) :
    let u := readDirField e mem' (dirTailOwnerRootIdx e t')
    let o := readDirField e mem' (dirTailOwnerOrdIdx e t')
    (if u = u₁ then o < k + 1 ∨ (e.slabSize + (k + 1) ≤ o ∧ o < 2 * e.slabSize)
     else activeBase u o) ∧ readDirField e mem' (dirRootTailPosIdx e u o) = t' := by
  rw [hd_tu] at ht'
  rcases eq_or_ne t' (readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k))) with
    rfl | hne_tp
  · dsimp only
    rw [hd_tor htp_tc, htor_k, hrd', ite_eq_left rfl]
    exact ⟨Or.inl (Nat.lt_succ_self k), htp_new⟩
  · obtain ⟨hao_old, htp_old⟩ := hraw_k.tail_bwd t' ht'
    obtain ⟨hu', ho', _⟩ := hraw_k.active_bounds _ _ hao_old
    have ht_tc := ht'.trans (Nat.lt_of_succ_lt hraw_k.tUsed_lt)
    dsimp only
    rw [hd_tor ht_tc, hd_too hne_tp ht_tc, hd_rt hu' ho' fun ⟨h1, h2⟩ => by
      rw [h1, h2, ite_eq_left rfl] at hao_old
      omega]
    exact ⟨shiftAct_step (fun ⟨h1, h2⟩ => hne_tp (by rw [← htp_old, h1, h2])) hao_old, htp_old⟩

private theorem promoteShiftOrdStep_framed {w totalBits V lowBound u₁ k : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {tValsBase : ℕ → ℕ → ℕ} {uValsNew : ℕ → ℕ}
    {s₁ t : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hwf_t : Memory.WellFormed w t) (hfr₁ : e.streamBase + packedWords totalBits 1 w ≤ s₁.frontier)
    (hptr : RootPoolPtrBounds e) (hu : u₁ < e.numRoots) (hk : k < e.slabSize)
    (hfr_t : t.frontier = s₁.frontier)
    (hraw_k : PoolRawTailRep V e lowBound
      (fun u o => if u = u₁ then o < k ∨ (e.slabSize + k ≤ o ∧ o < 2 * e.slabSize)
        else activeBase u o)
      (fun u o => if u = u₁ then (if o < e.slabSize then uValsNew o else uValsNew (o - e.slabSize))
        else tValsBase u o) t.mem)
    (hdir_k : ∀ fidx < dirRootTailPosOff e,
      readDirField e t.mem fidx = readDirField e s₁.mem fidx)
    (hp_k : ∀ p < e.poolCap, readPoolSlot e t.mem p = readPoolSlot e s₁.mem p)
    (hdis_k : ∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
      readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₁.mem) :
    Memory.FramedTriple w t (promoteShiftOrdStepGenProg ((e, u₁), k)) 10
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t' =>
      t'.frontier = s₁.frontier ∧ Memory.WellFormed w t' ∧
      PoolRawTailRep V e lowBound
        (fun u o =>
          if u = u₁ then o < k + 1 ∨ (e.slabSize + (k + 1) ≤ o ∧ o < 2 * e.slabSize)
          else activeBase u o)
        (fun u o =>
          if u = u₁ then (if o < e.slabSize then uValsNew o else uValsNew (o - e.slabSize))
          else tValsBase u o) t'.mem ∧
      (∀ fidx < dirRootTailPosOff e, readDirField e t'.mem fidx = readDirField e s₁.mem fidx) ∧
      (∀ p < e.poolCap, readPoolSlot e t'.mem p = readPoolSlot e s₁.mem p) ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t'.mem =
          readBitsAt e.streamBase off width w s₁.mem) := by
  have hact_k := shiftAct_k_mem (activeBase := activeBase) (u₁ := u₁) hk
  obtain ⟨htp_lt, htor_k, htoo_k, hpv_k⟩ := hraw_k.tail_fwd u₁ (e.slabSize + k) hact_k
  have htp_tc : readDirField e t.mem (dirRootTailPosIdx e u₁ (e.slabSize + k)) < tailDirCap e :=
    htp_lt.trans (Nat.lt_of_succ_lt hraw_k.tUsed_lt)
  have hbo := rootPool_dirIdx_bounds_tail hu (by omega : e.slabSize + k < 2 * e.slabSize) htp_tc
  have hbn := rootPool_dirIdx_bounds_tail hu (by omega : k < 2 * e.slabSize) htp_tc
  have ho := dir_offsets_eq e hv.hslab
  have hk_ptr := rootPool_tail_lt_ptr (by omega) hptr hk
  dsimp only [promoteShiftOrdStepGenProg]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, pure_bind,
    ho.two_mps, ho.tor, ho.too,
    show dirRootTailPosOff e + u₁ * (2 * e.slabSize) + (e.slabSize + k) =
      dirRootTailPosIdx e u₁ (e.slabSize + k) from rfl,
    show dirRootTailPosOff e + u₁ * (2 * e.slabSize) + k = dirRootTailPosIdx e u₁ k from rfl,
    show (10 : ℕ) = 2 + (4 + 4) from rfl]
  refine ((readDirField_framedTriple hv (hfr_t ▸ hfr₁) hbo.rtail).mono le_rfl
    fun tPos t₁ ⟨htp1, ht₁⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [ht₁, htp1]
  have hft2 := writeDirField_framedTriple hv hwf_t (hfr_t ▸ hfr₁) hbn.rtail
    (htp_tc.trans_le hptr.tailDir_le)
  refine ((hft2.wellFormed hwf_t).mono le_rfl
    fun _ t₂ ⟨⟨hfr2, hrd2, hd_oth2, hp_oth2, hdis2⟩, hwf2⟩ => ?_).bind_same
  have hft' := writeDirField_framedTriple hv hwf2 (hfr2 ▸ hfr_t ▸ hfr₁) hbo.too hk_ptr
  refine (hft'.wellFormed hwf2).mono le_rfl
    fun _ t' ⟨⟨hfr', hrd', hd_oth', hp_oth', hdis'⟩, hwf_t'⟩ => ?_
  set tPos := readDirField e t.mem (dirRootTailPosIdx e u₁ (e.slabSize + k))
  have htp_new : readDirField e t'.mem (dirRootTailPosIdx e u₁ k) = tPos := by
    rw [hd_oth' _ (hbn.rtail_lt_too_of hbo).ne, hrd2]
  have hd_eq : ∀ fidx, fidx ≠ dirRootTailPosIdx e u₁ k → fidx ≠ dirTailOwnerOrdIdx e tPos →
      readDirField e t'.mem fidx = readDirField e t.mem fidx := fun fidx h1 h2 => by
    rw [hd_oth' fidx h2, hd_oth2 fidx h1]
  have hd_tu := hd_eq _ hbn.rtail_ne_tu.symm hbo.too_ne_tu.symm
  have hp_oth : ∀ p < e.poolCap, readPoolSlot e t'.mem p = readPoolSlot e t.mem p := fun p hp => by
    rw [hp_oth' p hp, hp_oth2 p hp]
  have hu_pc := (Nat.le_add_left _ _).trans hraw_k.low_le
  simp only [Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte,
    Nat.add_sub_cancel_left] at htor_k htoo_k hpv_k
  exact ⟨hfr'.trans (hfr2.trans hfr_t), hwf_t',
    ⟨hd_tu ▸ hraw_k.low_le,
      fun u o hao => promoteShiftOrdStep_active_bounds hraw_k hk hao,
      promoteShiftOrdStep_tail_fwd hk hraw_k htp_lt htor_k htoo_k hpv_k htp_new hrd' hd_tu
        (shiftOrd_hd_tor hu hk htp_tc hbo · hd_eq)
        (fun hne ht => shiftOrd_hd_too hu hk htp_tc hne ht hd_eq)
        (fun hu' ho' hne => shiftOrd_hd_rt hk htp_tc hbo hu' ho' hne hd_eq) hp_oth htp_tc hu_pc,
      promoteShiftOrdStep_tail_bwd hraw_k htor_k htp_new hrd' hd_tu
        (shiftOrd_hd_tor hu hk htp_tc hbo · hd_eq)
        (fun hne ht => shiftOrd_hd_too hu hk htp_tc hne ht hd_eq)
        (fun hu' ho' hne => shiftOrd_hd_rt hk htp_tc hbo hu' ho' hne hd_eq) htp_tc⟩,
    fun fidx hf => by
      rw [hd_eq fidx (hf.trans_le hbn.rtail_ge).ne (hf.trans_le hbo.too_ge_rtOff).ne,
        hdir_k fidx hf],
    fun p hp => by rw [hp_oth p hp, hp_k p hp],
    fun off width hd => by rw [hdis' off width hd, hdis2 off width hd, hdis_k off width hd]⟩

private def promoteShiftOrdLoopProg : (RootPoolEnv × ℕ) × ℕ → Memory.Prog Unit :=
  fun (env, n) => forRangeProg promoteShiftOrdStepGenProg env n

private theorem realizes_promoteShiftOrdLoop :
    Realizes .exact promoteShiftOrdLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (env, n) s => forRangeSafe promoteShiftOrdStepGenProg PromoteShiftOrdStepPre w env n s)
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_promoteShiftOrdStepGen promoteShiftOrdStep_cost

private abbrev ShiftOrdInv (w V lowBound u₁ : ℕ) (e : RootPoolEnv)
    (activeBase : ℕ → ℕ → Prop) (tValsBase : ℕ → ℕ → ℕ) (uValsNew : ℕ → ℕ)
    (s₁ : Memory.State) (k : ℕ) (t : Memory.State) : Prop :=
  t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧
  PoolRawTailRep V e lowBound
    (fun u o => if u = u₁ then o < k ∨ (e.slabSize + k ≤ o ∧ o < 2 * e.slabSize)
      else activeBase u o)
    (fun u o => if u = u₁ then (if o < e.slabSize then uValsNew o else uValsNew (o - e.slabSize))
      else tValsBase u o) t.mem ∧
  (∀ fidx < dirRootTailPosOff e, readDirField e t.mem fidx = readDirField e s₁.mem fidx) ∧
  (∀ p < e.poolCap, readPoolSlot e t.mem p = readPoolSlot e s₁.mem p) ∧
  (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
    readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₁.mem)

private theorem promoteShiftOrdLoop_framed {w totalBits V lowBound u₁ fuel : ℕ}
    {e : RootPoolEnv} {activeBase : ℕ → ℕ → Prop} {tValsBase : ℕ → ℕ → ℕ}
    {uValsNew : ℕ → ℕ} {s₁ : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf₁ : Memory.WellFormed w s₁)
    (hfr₁ : e.streamBase + packedWords totalBits 1 w ≤ s₁.frontier) (hptr : RootPoolPtrBounds e)
    (hu : u₁ < e.numRoots) (hfuel : fuel ≤ e.slabSize)
    (hraw₁ : PoolRawTailRep V e lowBound
      (fun u o => if u = u₁ then e.slabSize ≤ o ∧ o < 2 * e.slabSize else activeBase u o)
      (fun u o => if u = u₁ then uValsNew (o - e.slabSize) else tValsBase u o) s₁.mem) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    forRangeSafe promoteShiftOrdStepGenProg PromoteShiftOrdStepPre w (e, u₁) fuel s₁ ∧
    Memory.FramedTriple w s₁ (promoteShiftOrdLoopProg ((e, u₁), fuel)) (10 * fuel) S
      (fun () =>
        ShiftOrdInv w V lowBound u₁ e activeBase tValsBase uValsNew s₁ fuel) := by
  intro S
  have hraw0 : ShiftOrdInv w V lowBound u₁ e activeBase tValsBase uValsNew s₁ 0 s₁ := by
    refine ⟨rfl, hwf₁, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    have hact0 : (fun u o => if u = u₁ then o < 0 ∨ (e.slabSize + 0 ≤ o ∧ o < 2 * e.slabSize)
        else activeBase u o) = fun u o =>
        if u = u₁ then e.slabSize ≤ o ∧ o < 2 * e.slabSize else activeBase u o := by
      ext u o
      split_ifs <;> simp only [Nat.add_zero, Nat.not_lt_zero, false_or]
    have hval0 : ∀ {u o},
        (if u = u₁ then e.slabSize ≤ o ∧ o < 2 * e.slabSize else activeBase u o) →
        (if u = u₁ then (if o < e.slabSize then uValsNew o else uValsNew (o - e.slabSize))
          else tValsBase u o) =
        (if u = u₁ then uValsNew (o - e.slabSize) else tValsBase u o) := fun {u o} hao => by
      split_ifs at hao ⊢ <;> first | rfl | omega
    rw [hact0]
    refine ⟨hraw₁.low_le, fun u o hao => ?_, fun u o hao => ?_, hraw₁.tail_bwd⟩
    · obtain ⟨hu', ho', hv'⟩ := hraw₁.active_bounds u o hao
      exact ⟨hu', ho', (hval0 hao).symm ▸ hv'⟩
    · obtain ⟨ht1, ht2, ht3, hpv⟩ := hraw₁.tail_fwd u o hao
      exact ⟨ht1, ht2, ht3, hpv.trans (hval0 hao).symm⟩
  refine forRangeProg_framed
    (ShiftOrdInv w V lowBound u₁ e activeBase tValsBase uValsNew s₁) hraw0
    (fun k hk t ⟨hfr_t, hwf_t, hraw_k, hdir_k, hp_k, hdis_k⟩ _ => ?_) fun t hi _ => hi
  have hact_k := shiftAct_k_mem (activeBase := activeBase) (u₁ := u₁) (hk.trans_le hfuel)
  have htp_tc : readDirField e t.mem (dirRootTailPosIdx e u₁ (e.slabSize + k)) < tailDirCap e :=
    (hraw_k.tail_fwd u₁ (e.slabSize + k) hact_k).1.trans (Nat.lt_of_succ_lt hraw_k.tUsed_lt)
  exact ⟨⟨totalBits, V, hv, hfr_t ▸ hfr₁, hptr, hu, hk.trans_le hfuel, htp_tc⟩,
    promoteShiftOrdStep_framed hv hwf_t hfr₁ hptr hu (hk.trans_le hfuel) hfr_t hraw_k
      hdir_k hp_k hdis_k⟩

/-! ## Section 4: 5-Field Slab Header Finalizer -/

private def promoteFinishHdrGenProg : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (e, (u₁, (q_b, sNew))) => do
    let mrs ← pure (e.tableCap1 / e.slabSize + 1)
    let mps ← pure (e.poolCap / e.slabSize + 1)
    let offRS ← pure (2 + e.numRoots)
    let offSR ← pure (offRS + e.numRoots * mrs)
    let offSO ← pure (offSR + mps)
    writeDirFieldGenProg (e, (offRS + u₁ * mrs + q_b, sNew))
    writeDirFieldGenProg (e, (offSR + sNew, u₁))
    writeDirFieldGenProg (e, (offSO + sNew, q_b))
    writeDirFieldGenProg (e, (2 + u₁, q_b + 1))
    writeDirFieldGenProg (e, (0, sNew + 1))

private def PromoteFinishHdrPre (w : ℕ) : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (e, (u₁, (q_b, sNew))), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      u₁ < e.numRoots ∧ (q_b + 1) * e.slabSize ≤ e.tableCap1 ∧ (sNew + 1) * e.slabSize ≤ e.poolCap

private theorem promoteFinishHdr_geom {e : RootPoolEnv} (hs : 0 < e.slabSize)
    (hptr : RootPoolPtrBounds e) {u₁ q_b sNew : ℕ} (hu : u₁ < e.numRoots)
    (hqK : (q_b + 1) * e.slabSize ≤ e.tableCap1) (hsK : (sNew + 1) * e.slabSize ≤ e.poolCap) :
    q_b < maxRootSlabs e ∧ sNew < maxPoolSlabs e ∧ q_b + 1 ≤ e.tableCap1 ∧
      sNew + 1 ≤ e.poolCap ∧ sNew < 2 ^ e.ptrBits ∧ u₁ < 2 ^ e.ptrBits ∧
      q_b < 2 ^ e.ptrBits ∧ q_b + 1 < 2 ^ e.ptrBits ∧ sNew + 1 < 2 ^ e.ptrBits := by
  have hm : max e.slabSize 1 = e.slabSize := max_eq_left hs
  have hqb1_lt : q_b + 1 < maxRootSlabs e := by
    dsimp only [maxRootSlabs]
    rw [hm]
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hs).mpr hqK)
  have hs1_lt : sNew + 1 < maxPoolSlabs e := by
    dsimp only [maxPoolSlabs]
    rw [hm]
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hs).mpr hsK)
  have hq1_ptr := hqb1_lt.trans_le hptr.maxRootSlabs_le
  have hs1_ptr := hs1_lt.trans_le hptr.maxPoolSlabs_le
  have h2nr : e.numRoots ≤ 2 * e.numRoots * e.slabSize :=
    (Nat.le_mul_of_pos_left e.numRoots zero_lt_two).trans (Nat.le_mul_of_pos_right _ hs)
  have hu_ptr : u₁ < 2 ^ e.ptrBits := by
    have := hptr.tailDir_le
    dsimp only [tailDirCap] at this
    omega
  exact ⟨Nat.lt_of_succ_lt hqb1_lt, Nat.lt_of_succ_lt hs1_lt,
    (Nat.le_mul_of_pos_right (q_b + 1) hs).trans hqK,
    (Nat.le_mul_of_pos_right (sNew + 1) hs).trans hsK,
    Nat.lt_of_succ_lt hs1_ptr, hu_ptr, Nat.lt_of_succ_lt hq1_ptr, hq1_ptr, hs1_ptr⟩

private theorem realizes_promoteFinishHdrGen :
    Realizes .exact promoteFinishHdrGenProg WordEncoding.encode WordEncoding.encode
      PromoteFinishHdrPre (fun _ _ => 0) := by
  realize [realizes_writeDirFieldGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, ⟨q_b, sNew⟩⟩⟩
    obtain ⟨totalBits, V, hv, hfr, hptr, hu, hqK, hsK⟩ := h
    have hg := rootPool_dir_geom_lt hv (Nat.lt_of_le_of_lt (Nat.zero_le _) hu)
    have ho := dir_offsets_eq e hv.hslab
    obtain ⟨hqb_m, hs_m, hq1, hs1, hs_p, hu_p, hq_p, hq1_p, hs1_p⟩ :=
      promoteFinishHdr_geom hv.hslab hptr hu hqK hsK
    have hbp := rootPool_dirIdx_bounds hu hqb_m hs_m
      (Nat.mul_pos zero_lt_two hv.hslab) (t := 0) (Nat.succ_pos _)
    dsimp only [WriteDirFieldPre, Fits] at *
    obtain ⟨h_rslab, h_sor, h_soo, h_rtail, _, h_tor, h_too⟩ := ho
    simp only [h_rslab, h_sor, h_soo] at *
    have hpow := rootPool_dirFields_lt_pow hv
    obtain ⟨hmrs, hmps, hrslab, hsor, hsoo, _, _, _, _, _, hnr, _, hmrs_mul⟩ := hg
    obtain ⟨htc_w, hpc_w, hK_w⟩ := rootPool_dims_fit_w hwords
    have hmr : maxRootSlabs e = e.tableCap1 / e.slabSize + 1 := by
      rw [maxRootSlabs, max_eq_left hv.hslab]
    have hm1 : u₁ * (e.tableCap1 / e.slabSize + 1) + q_b <
        e.numRoots * (e.tableCap1 / e.slabSize + 1) := by
      rw [← hmr]
      stride_omega
    first
    | exact ⟨totalBits, V, hv, hfr, hmr ▸ hbp.rslab, hs_p⟩
    | exact ⟨totalBits, V, hv,
        by repeat (first | exact hfr | refine le_trans ?_ (frontier_le_clientState _ _)),
        hbp.sor, hu_p⟩
    | exact ⟨totalBits, V, hv,
        by repeat (first | exact hfr | refine le_trans ?_ (frontier_le_clientState _ _)),
        hbp.soo, hq_p⟩
    | exact ⟨totalBits, V, hv,
        by repeat (first | exact hfr | refine le_trans ?_ (frontier_le_clientState _ _)),
        hbp.cnt, hq1_p⟩
    | exact ⟨totalBits, V, hv,
        by repeat (first | exact hfr | refine le_trans ?_ (frontier_le_clientState _ _)),
        hbp.su, hs1_p⟩
    | (have h1 := hbp.rslab.trans hpow
       have h2 := hbp.sor.trans hpow
       have h3 := hbp.soo.trans hpow
       have h4 := hbp.cnt.trans hpow
       have h5 := hbp.su.trans hpow
       have h6 := hbp.too.trans hpow
       have := hv.hslab
       dsimp only [dirRootSlabIdx, dirSlabOwnerRootIdx, dirSlabOwnerOrdIdx, dirSlabCntIdx,
         dirSlabCntOff, dirSUsedIdx, dirTailOwnerOrdIdx, dirTailOwnerOrdOff, dirTailOwnerRootOff,
         dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, maxRootSlabs,
         maxPoolSlabs, tailDirCap, poolDirFields] at *
       rw [max_eq_left hv.hslab] at *
       omega)

private theorem promoteFinishHdr_framedTriple {w totalBits V u₁ q_b sNew : ℕ} {e : RootPoolEnv}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hu : u₁ < e.numRoots) (hqK : (q_b + 1) * e.slabSize ≤ e.tableCap1)
    (hsK : (sNew + 1) * e.slabSize ≤ e.poolCap) :
    Memory.FramedTriple w s (promoteFinishHdrGenProg (e, (u₁, (q_b, sNew)))) 20
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      readDirField e t.mem dirSUsedIdx = sNew + 1 ∧
      readDirField e t.mem (dirSlabCntIdx u₁) = q_b + 1 ∧
      readDirField e t.mem (dirRootSlabIdx e u₁ q_b) = sNew ∧
      readDirField e t.mem (dirSlabOwnerRootIdx e sNew) = u₁ ∧
      readDirField e t.mem (dirSlabOwnerOrdIdx e sNew) = q_b ∧
      (∀ fidx, fidx ≠ dirSUsedIdx → fidx ≠ dirSlabCntIdx u₁ →
        fidx ≠ dirRootSlabIdx e u₁ q_b → fidx ≠ dirSlabOwnerRootIdx e sNew →
        fidx ≠ dirSlabOwnerOrdIdx e sNew → readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < e.poolCap, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  have ⟨hqb_m, hs_m, _, _, hs_p, hu_p, hq_p, hq1_p, hs1_p⟩ :=
    promoteFinishHdr_geom hv.hslab hptr hu hqK hsK
  have hb := rootPool_dirIdx_bounds hu hqb_m hs_m
    (Nat.mul_pos zero_lt_two hv.hslab) (t := 0) (Nat.succ_pos _)
  have ho := dir_offsets_eq e hv.hslab
  dsimp only [promoteFinishHdrGenProg]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, ho.rslab, ho.sor, ho.soo,
    show dirRootSlabOff e + u₁ * (e.tableCap1 / e.slabSize + 1) + q_b = dirRootSlabIdx e u₁ q_b
      from by rw [dirRootSlabIdx, maxRootSlabs, max_eq_left hv.hslab],
    show dirSlabOwnerRootOff e + sNew = dirSlabOwnerRootIdx e sNew from rfl,
    show dirSlabOwnerOrdOff e + sNew = dirSlabOwnerOrdIdx e sNew from rfl,
    show 2 + u₁ = dirSlabCntIdx u₁ from rfl, show (0 : ℕ) = dirSUsedIdx from rfl,
    show (20 : ℕ) = 4 + (4 + (4 + (4 + 4))) from rfl]
  refine (((writeDirField_framedTriple hv hwf hfr hb.rslab hs_p).wellFormed hwf).mono le_rfl
    fun _ t₁ ⟨⟨hr1, hw1, ho1, hp1, hd1⟩, hw_t1⟩ => ?_).bind_same
  refine (((writeDirField_framedTriple hv hw_t1 (hr1 ▸ hfr) hb.sor hu_p).wellFormed hw_t1).mono
    le_rfl fun _ t₂ ⟨⟨hr2, hw2, ho2, hp2, hd2⟩, hw_t2⟩ => ?_).bind_same
  refine (((writeDirField_framedTriple hv hw_t2 (hr2 ▸ hr1 ▸ hfr) hb.soo hq_p).wellFormed
    hw_t2).mono le_rfl fun _ t₃ ⟨⟨hr3, hw3, ho3, hp3, hd3⟩, hw_t3⟩ => ?_).bind_same
  refine (((writeDirField_framedTriple hv hw_t3 (hr3 ▸ hr2 ▸ hr1 ▸ hfr) hb.cnt hq1_p).wellFormed
    hw_t3).mono le_rfl fun _ t₄ ⟨⟨hr4, hw4, ho4, hp4, hd4⟩, hw_t4⟩ => ?_).bind_same
  have f5 := writeDirField_framedTriple hv hw_t4 (hr4 ▸ hr3 ▸ hr2 ▸ hr1 ▸ hfr) hb.su hs1_p
  refine (f5.wellFormed hw_t4).mono le_rfl fun _ t ⟨⟨hr5, hw5, ho5, hp5, hd5⟩, hw_t⟩ => ?_
  have hdisj := hb.hdr_lt
  refine ⟨hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1))), hw_t, hw5,
    by rw [ho5 _ (by omega), hw4],
    by rw [ho5 _ (by omega), ho4 _ (by omega), ho3 _ (by omega), ho2 _ (by omega), hw1],
    by rw [ho5 _ (by omega), ho4 _ (by omega), ho3 _ (by omega), hw2],
    by rw [ho5 _ (by omega), ho4 _ (by omega), hw3],
    fun f h1 h2 h3 h4 h5 => by rw [ho5 _ h1, ho4 _ h2, ho3 _ h5, ho2 _ h4, ho1 _ h3],
    fun p hp => by rw [hp5 p hp, hp4 p hp, hp3 p hp, hp2 p hp, hp1 p hp],
    fun off width hd => by rw [hd5 off width hd, hd4 off width hd, hd3 off width hd,
      hd2 off width hd, hd1 off width hd]⟩

/-! ## Section 5: Complete `2 * K` Slab Promotion (`promoteRootSlabGenProg`) -/

/-- Parameter-free `Memory.Prog` promoting root `u₁`'s `K` lower tail entries `(u₁, 0 .. K - 1)`
into physical slab `sNew = sUsed`, shifting `(u₁, K .. 2 * K - 1)` down to `(u₁, 0 .. K - 1)`,
and updating the 5 slab-directory header fields (`cost ≤ 46 * e.slabSize + 22`). -/
def promoteRootSlabGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (e, (u₁, q_b)) => do
    let sNew ← readDirFieldGenProg (e, 0)
    promoteMoveLoopProg ((e, (u₁, sNew)), e.slabSize)
    promoteShiftOrdLoopProg ((e, u₁), e.slabSize)
    promoteFinishHdrGenProg (e, (u₁, (q_b, sNew)))

/-- Admissibility domain for `promoteRootSlabGenProg` on root `u₁` with current slab count `q_b`
and `2 * K` active tail items `(u₁, 0 .. 2 * K - 1)`. -/
@[expose] def PromoteRootSlabPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (u₁, q_b)), s =>
    ∃ (totalBits V : ℕ) (activeBase : ℕ → ℕ → Prop) (tValsBase : ℕ → ℕ → ℕ) (uVals : ℕ → ℕ),
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      (q_b + 1) * e.slabSize ≤ e.tableCap1 ∧
      PoolRawTailRep V e (readDirField e s.mem dirSUsedIdx * e.slabSize)
        (fun u o => if u = u₁ then o < 2 * e.slabSize else activeBase u o)
        (fun u o => if u = u₁ then uVals o else tValsBase u o) s.mem

private theorem promote_sNew_slab_le {V : ℕ} {e : RootPoolEnv} {u₁ : ℕ}
    {activeBase : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} (hs : 1 ≤ e.slabSize)
    (hraw : PoolRawTailRep V e (readDirField e mem dirSUsedIdx * e.slabSize)
      (fun u o => if u = u₁ then o < 2 * e.slabSize else activeBase u o) tVals mem) :
    (readDirField e mem dirSUsedIdx + 1) * e.slabSize ≤ e.poolCap := by
  have hcard : (range (2 * e.slabSize)).card ≤ (range (readDirField e mem dirTUsedIdx)).card := by
    refine card_le_card_of_injOn (fun o => readDirField e mem (dirRootTailPosIdx e u₁ o))
      (fun o ho => mem_range.mpr
        (hraw.tail_fwd u₁ o ((ite_eq_left rfl).mpr (mem_range.mp ho))).1)
      fun o₁ ho₁ o₂ ho₂ heq => ?_
    have ⟨_, _, ho1, _⟩ := hraw.tail_fwd u₁ o₁ ((ite_eq_left rfl).mpr (mem_range.mp ho₁))
    have ⟨_, _, ho2, _⟩ := hraw.tail_fwd u₁ o₂ ((ite_eq_left rfl).mpr (mem_range.mp ho₂))
    dsimp only at heq
    rw [← ho1, heq, ho2]
  rw [card_range, card_range] at hcard
  have hlow := hraw.low_le
  rw [Nat.add_one_mul]
  omega

private theorem promoteRootSlab_stages {w totalBits V u₁ : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {tValsBase : ℕ → ℕ → ℕ} {uVals : ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e)
    (hraw : PoolRawTailRep V e (readDirField e s.mem dirSUsedIdx * e.slabSize)
      (fun u o => if u = u₁ then o < 2 * e.slabSize else activeBase u o)
      (fun u o => if u = u₁ then uVals o else tValsBase u o) s.mem) :
    let sNew := readDirField e s.mem dirSUsedIdx
    (sNew + 1) * e.slabSize ≤ e.poolCap ∧
    (∀ j < e.slabSize, (fun u o => if u = u₁ then o < 2 * e.slabSize else activeBase u o) u₁ j) ∧
    (∀ {mem : ℕ → ℕ}, PoolRawTailRep V e ((sNew + 1) * e.slabSize)
      (fun u o => (if u = u₁ then o < 2 * e.slabSize else activeBase u o) ∧
        ¬(u = u₁ ∧ o < e.slabSize))
      (fun u o => if u = u₁ then uVals o else tValsBase u o) mem →
      PoolRawTailRep V e ((sNew + 1) * e.slabSize)
        (fun u o => if u = u₁ then e.slabSize ≤ o ∧ o < 2 * e.slabSize else activeBase u o)
        (fun u o => if u = u₁ then uVals (e.slabSize + (o - e.slabSize)) else tValsBase u o)
        mem) ∧
    (∀ {mem : ℕ → ℕ}, PoolRawTailRep V e ((sNew + 1) * e.slabSize)
      (fun u o =>
        if u = u₁ then o < e.slabSize ∨ (e.slabSize + e.slabSize ≤ o ∧ o < 2 * e.slabSize)
        else activeBase u o)
      (fun u o =>
        if u = u₁ then
          (if o < e.slabSize then uVals (e.slabSize + o)
           else uVals (e.slabSize + (o - e.slabSize)))
        else tValsBase u o) mem →
      PoolRawTailRep V e ((sNew + 1) * e.slabSize)
        (fun u o => if u = u₁ then o < e.slabSize else activeBase u o)
        (fun u o => if u = u₁ then uVals (e.slabSize + o) else tValsBase u o) mem) := by
  intro sNew
  refine ⟨promote_sNew_slab_le hv.hslab hraw,
      fun j hj => (ite_eq_left rfl).mpr (hj.trans (by omega)),
      fun {mem} hraw_m => ?_, fun {mem} hraw_s => ?_⟩
  · have hact_eq : (fun u o => (if u = u₁ then o < 2 * e.slabSize else activeBase u o) ∧
        ¬(u = u₁ ∧ o < e.slabSize)) =
        (fun u o => if u = u₁ then e.slabSize ≤ o ∧ o < 2 * e.slabSize else activeBase u o) := by
      ext u o
      by_cases hu_eq : u = u₁
      · subst u
        simp only [↓reduceIte, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h1⟩, fun ⟨_, h2⟩ => ⟨h2, by omega⟩⟩
      · simp only [hu_eq, ↓reduceIte, false_and, not_false_eq_true, and_true]
    have hval_m : ∀ {u o},
        (if u = u₁ then e.slabSize ≤ o ∧ o < 2 * e.slabSize else activeBase u o) →
        (if u = u₁ then uVals (e.slabSize + (o - e.slabSize)) else tValsBase u o) =
        (if u = u₁ then uVals o else tValsBase u o) := fun {u o} hao => by
      by_cases hu_eq : u = u₁
      · simp only [hu_eq, ↓reduceIte] at hao ⊢
        rw [Nat.add_sub_of_le hao.1]
      · simp only [hu_eq, ↓reduceIte]
    rw [hact_eq] at hraw_m
    refine ⟨hraw_m.low_le, fun u o hao => ?_, fun u o hao => ?_, hraw_m.tail_bwd⟩
    · obtain ⟨hu', ho', hv'⟩ := hraw_m.active_bounds u o hao
      exact ⟨hu', ho', hval_m hao ▸ hv'⟩
    · obtain ⟨ht1, ht2, ht3, hpv⟩ := hraw_m.tail_fwd u o hao
      exact ⟨ht1, ht2, ht3, hpv.trans (hval_m hao).symm⟩
  · have h_of : ∀ {u o}, (if u = u₁ then o < e.slabSize else activeBase u o) →
        (if u = u₁ then o < e.slabSize ∨ (e.slabSize + e.slabSize ≤ o ∧ o < 2 * e.slabSize)
          else activeBase u o) := fun {u o} hao => by
      by_cases hu_eq : u = u₁
      · rw [ite_eq_left hu_eq] at hao ⊢
        exact Or.inl hao
      · rw [ite_eq_right hu_eq] at hao ⊢
        exact hao
    have hval_s : ∀ {u o}, (if u = u₁ then o < e.slabSize else activeBase u o) →
        (if u = u₁ then (if o < e.slabSize then uVals (e.slabSize + o)
          else uVals (e.slabSize + (o - e.slabSize))) else tValsBase u o) =
        (if u = u₁ then uVals (e.slabSize + o) else tValsBase u o) := fun {u o} hao => by
      by_cases hu_eq : u = u₁
      · simp only [hu_eq, ↓reduceIte] at hao ⊢
        rw [ite_eq_left hao]
      · simp only [hu_eq, ↓reduceIte]
    refine ⟨hraw_s.low_le, fun u o hao => ?_, fun u o hao => ?_, fun t' ht' => ?_⟩
    · obtain ⟨hu', ho', hb⟩ := hraw_s.active_bounds u o (h_of hao)
      exact ⟨hu', ho', hval_s hao ▸ hb⟩
    · obtain ⟨h1, h2, h3, hf⟩ := hraw_s.tail_fwd u o (h_of hao)
      exact ⟨h1, h2, h3, hf.trans (hval_s hao)⟩
    · obtain ⟨hao, htp⟩ := hraw_s.tail_bwd t' ht'
      refine ⟨?_, htp⟩
      by_cases hu_eq : readDirField e mem (dirTailOwnerRootIdx e t') = u₁
      · rw [hu_eq, ite_eq_left rfl] at hao ⊢
        exact hao.elim id fun ⟨h1, _⟩ => by omega
      · rw [ite_eq_right hu_eq] at hao ⊢
        exact hao

/-- `Memory.FramedTriple` specification for `promoteRootSlabGenProg`
(`cost ≤ 46 * slabSize + 22`). -/
theorem promoteRootSlab_framedTriple {w totalBits V u₁ q_b : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {tValsBase : ℕ → ℕ → ℕ} {uVals : ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hqK : (q_b + 1) * e.slabSize ≤ e.tableCap1)
    (hraw : PoolRawTailRep V e (readDirField e s.mem dirSUsedIdx * e.slabSize)
      (fun u o => if u = u₁ then o < 2 * e.slabSize else activeBase u o)
      (fun u o => if u = u₁ then uVals o else tValsBase u o) s.mem) :
    let sNew := readDirField e s.mem dirSUsedIdx
    Memory.FramedTriple w s (promoteRootSlabGenProg (e, (u₁, q_b))) (46 * e.slabSize + 22)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      readDirField e t.mem dirSUsedIdx = sNew + 1 ∧
      readDirField e t.mem dirTUsedIdx + e.slabSize = readDirField e s.mem dirTUsedIdx ∧
      readDirField e t.mem (dirSlabCntIdx u₁) = q_b + 1 ∧
      readDirField e t.mem (dirRootSlabIdx e u₁ q_b) = sNew ∧
      readDirField e t.mem (dirSlabOwnerRootIdx e sNew) = u₁ ∧
      readDirField e t.mem (dirSlabOwnerOrdIdx e sNew) = q_b ∧
      (∀ fidx, fidx ≠ dirSUsedIdx → fidx ≠ dirTUsedIdx → fidx ≠ dirSlabCntIdx u₁ →
        fidx ≠ dirRootSlabIdx e u₁ q_b → fidx ≠ dirSlabOwnerRootIdx e sNew →
        fidx ≠ dirSlabOwnerOrdIdx e sNew → fidx < dirRootTailPosOff e →
        readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < sNew * e.slabSize, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off < e.slabSize, readPoolSlot e t.mem (sNew * e.slabSize + off) = uVals off) ∧
      PoolRawTailRep V e ((sNew + 1) * e.slabSize)
        (fun u o => if u = u₁ then o < e.slabSize else activeBase u o)
        (fun u o => if u = u₁ then uVals (e.slabSize + o) else tValsBase u o) t.mem ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  intro sNew
  have hu : u₁ < e.numRoots :=
    (hraw.active_bounds u₁ 0 ((ite_eq_left rfl).mpr (Nat.mul_pos zero_lt_two hv.hslab))).1
  obtain ⟨hsK, hact_m, hbridge1, hbridge2⟩ := promoteRootSlab_stages hv hraw
  dsimp only [promoteRootSlabGenProg]
  rw [show (46 * e.slabSize + 22 : ℕ) = 2 + (36 * e.slabSize + (10 * e.slabSize + 20)) from by
    omega]
  refine ((readDirField_framedTriple hv hfr (rootPool_dirIdx_bounds_tail hu (ord := 0) (t := 0)
    (Nat.mul_pos zero_lt_two hv.hslab) (Nat.succ_pos _)).su).mono le_rfl
    fun s0 t0 ⟨hs0, ht0⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [ht0, hs0]
  refine ((promoteMoveLoop_framed hv hwf hfr hptr hraw hact_m).2.mono le_rfl
    fun _ s1 ⟨hfr1, hwf1, hraw1, htu1, hdir1, hlow1, hslab1, hdis1⟩ => ?_).bind_same
  refine ((promoteShiftOrdLoop_framed (uValsNew := fun k => uVals (e.slabSize + k)) hv hwf1
    (hfr1 ▸ hfr) hptr hu le_rfl (hbridge1 (by rwa [Nat.add_one_mul]))).2.mono le_rfl
    fun _ s2 ⟨hfr2, hwf2, hraw2, hdir2, hp2, hdis2⟩ => ?_).bind_same
  refine (promoteFinishHdr_framedTriple hv hwf2 (hfr2 ▸ hfr1 ▸ hfr) hptr hu hqK hsK).mono le_rfl
    fun _ t ⟨hfr3, hwf3, hs3, hq3, hrs3, hsr3, hso3, hd_oth3, hp3, hdis3⟩ => ?_
  have hs_mul : readDirField e s.mem dirSUsedIdx * e.slabSize + e.slabSize ≤ e.poolCap :=
    Nat.add_one_mul _ e.slabSize ▸ hsK
  obtain ⟨hqb_m, hs_m, _⟩ := promoteFinishHdr_geom hv.hslab hptr hu hqK hsK
  have hb := rootPool_dirIdx_bounds hu hqb_m hs_m (ord := 0)
    (Nat.mul_pos zero_lt_two hv.hslab) (t := 0) (Nat.succ_pos _)
  obtain ⟨_, h12, h23, h34, h45⟩ := hb.hdr_lt
  have htu_bd : dirSUsedIdx < dirTUsedIdx ∧ dirTUsedIdx < dirSlabCntIdx u₁ :=
    ⟨Nat.zero_lt_one, Nat.lt_of_lt_of_le (by decide : dirTUsedIdx < 2) hb.cnt_ge⟩
  have htu_lt := htu_bd.2.trans (h12.trans (h23.trans (h34.trans h45)))
  have hraw3 : PoolRawTailRep V e ((sNew + 1) * e.slabSize)
      (fun u o => if u = u₁ then o < e.slabSize else activeBase u o)
      (fun u o => if u = u₁ then uVals (e.slabSize + o) else tValsBase u o) t.mem :=
    (hbridge2 hraw2).congr
      (hd_oth3 _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun idx hge _ => hd_oth3 _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun p _ hp => hp3 p hp)
  refine ⟨hfr3.trans (hfr2.trans hfr1), hwf3, hs3,
    by rw [hd_oth3 _ (by omega) (by omega) (by omega) (by omega) (by omega), hdir2 _ htu_lt, htu1],
    hq3, hrs3, hsr3, hso3,
    fun f h1 h2 h3 h4 h5 h6 hf => by rw [hd_oth3 _ h1 h3 h4 h5 h6, hdir2 f hf, hdir1 f hf h2],
    fun p hp => by
      dsimp only [sNew] at hp
      rw [hp3 p (by omega), hp2 p (by omega), hlow1 p hp],
    fun off hoff => by
      dsimp only [sNew]
      rw [hp3 _ (by omega), hp2 _ (by omega)]
      simpa only [↓reduceIte] using hslab1 off hoff,
    hraw3, fun off width hd => by
      have hd' := hd.elim Or.inl fun h => h.elim (fun ⟨hb, _⟩ => Or.inr hb)
        fun hb => Or.inr (hv.hdir_val.trans (le_trans (Nat.le_add_right _ _) hb))
      rw [hdis3 off width hd', hdis2 off width hd', hdis1 off width hd]⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `promoteRootSlabGenProg`. -/
theorem realizes_promoteRootSlabGen :
    Realizes .exact promoteRootSlabGenProg WordEncoding.encode WordEncoding.encode
      PromoteRootSlabPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_promoteMoveLoop, realizes_promoteShiftOrdLoop,
    realizes_promoteFinishHdrGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, q_b⟩⟩
    obtain ⟨totalBits, V, activeBase, tValsBase, uVals, hv, hfr, hptr, hqK, hraw⟩ := h
    have hu : u₁ < e.numRoots :=
      (hraw.active_bounds u₁ 0 ((ite_eq_left rfl).mpr (Nat.mul_pos zero_lt_two hv.hslab))).1
    obtain ⟨hsK, hact_m, hbridge1, _⟩ := promoteRootSlab_stages hv hraw
    have h0_df := (rootPool_dirIdx_bounds_tail hu (ord := 0) (t := 0)
      (Nat.mul_pos zero_lt_two hv.hslab) (Nat.succ_pos _)).su
    have hmv := promoteMoveLoop_framed hv hmem hfr hptr hraw hact_m
    obtain ⟨hmv_fr, hmv_wf, hmv_raw, _⟩ := hmv.2.post
    have hfr1 : ((Memory.spec 0).clientState s (promoteMoveLoopProg
        ((e, (u₁, readDirField e s.mem 0)), e.slabSize))).frontier = s.frontier :=
      (congrArg Memory.State.frontier (clientState_width w _ _)).symm.trans hmv_fr
    have hwf1 : Memory.WellFormed w ((Memory.spec 0).clientState s (promoteMoveLoopProg
        ((e, (u₁, readDirField e s.mem 0)), e.slabSize))) :=
      clientState_width w _ _ ▸ hmv_wf
    rw [clientState_width w, ← Nat.add_one_mul] at hmv_raw
    have hsh := promoteShiftOrdLoop_framed (uValsNew := fun k => uVals (e.slabSize + k))
      hv hwf1 (hfr1 ▸ hfr) hptr hu le_rfl (hbridge1 hmv_raw)
    have hfr2 : ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (promoteMoveLoopProg
          ((e, (u₁, readDirField e s.mem 0)), e.slabSize)))
        (promoteShiftOrdLoopProg ((e, u₁), e.slabSize))).frontier = s.frontier :=
      (congrArg Memory.State.frontier (clientState_width w _ _)).symm.trans
        (hsh.2.post.1.trans hfr1)
    have hnr_w : e.numRoots < 2 ^ w := (rootPool_dir_geom_lt hv (by omega)).nr_w
    obtain ⟨htc_w, hpc_w, hK_w⟩ := rootPool_dims_fit_w hwords
    have hq1_le : q_b + 1 ≤ e.tableCap1 := (Nat.le_mul_of_pos_right _ hv.hslab).trans hqK
    have hsNew_w : readDirField e s.mem 0 < 2 ^ w := by
      have hle := Nat.le_mul_of_pos_right (readDirField e s.mem 0 + 1) hv.hslab
      dsimp only [dirSUsedIdx] at hsK
      omega
    dsimp only [ReadDirFieldPre, PromoteFinishHdrPre, Fits, dirSUsedIdx] at *
    try rw [clientState_readDirFieldGenProg] at *
    simp only [clientResult_readDirFieldGenProg] at *
    first
    | exact ⟨totalBits, V, hv, hfr, h0_df⟩
    | exact hmv.1
    | exact hsh.1
    | exact ⟨totalBits, V, hv, hfr2 ▸ hfr, hptr, hu, hqK, hsK⟩

/-! ## Section 6: Inline Non-Vacuity Witness -/

private def samplePromoteEnv : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 100, numRoots := 1,
    tableCap1 := 2, poolCap := 2, slabSize := 1, ptrBits := 4, valBits := 4 }

private theorem samplePromote_raw2 {mem : ℕ → ℕ} {tv : ℕ → ℕ → ℕ}
    (hraw_1 : PoolRawTailRep 16 samplePromoteEnv 0
      (fun u o => (False ∨ (u = 0 ∧ o = 0)) ∨ (u = 0 ∧ o = 1)) tv mem)
    (htv0 : tv 0 0 = 5) (htv1 : tv 0 1 = 6) :
    PoolRawTailRep 16 samplePromoteEnv 0 (fun u o => if u = 0 then o < 2 else False)
      (fun u o => if u = 0 then 5 + o else 0) mem := by
  have hact : ∀ u o, (if u = 0 then o < 2 else False) ↔
      ((False ∨ (u = 0 ∧ o = 0)) ∨ (u = 0 ∧ o = 1)) := fun u o => by
    by_cases hu : u = 0 <;> simp only [hu, ↓reduceIte, true_and, false_or, false_and, or_self]
    omega
  refine ⟨hraw_1.low_le, fun u o hao => ?_, fun u o hao => ?_,
      fun t ht => ⟨(hact _ _).mpr (hraw_1.tail_bwd t ht).1, (hraw_1.tail_bwd t ht).2⟩⟩
  · have ⟨hu, ho, _⟩ := hraw_1.active_bounds u o ((hact u o).mp hao)
    by_cases hu0 : u = 0
    · subst u
      simp only [↓reduceIte] at hao ⊢
      exact ⟨hu, ho, by omega⟩
    · simp only [hu0, ↓reduceIte] at hao
  · obtain ⟨h1, h2, h3, hp⟩ := hraw_1.tail_fwd u o ((hact u o).mp hao)
    refine ⟨h1, h2, h3, ?_⟩
    by_cases hu0 : u = 0
    · subst u
      simp only [↓reduceIte] at hao ⊢
      rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl
      · exact hp.trans htv0
      · exact hp.trans htv1
    · simp only [hu0, ↓reduceIte] at hao

private example :
    ∃ (e : RootPoolEnv) (s0 : Memory.State),
      PromoteRootSlabPre 64 (e, (0, 0)) s0 ∧ Memory.WellFormed 64 s0 ∧
        let s1 := (Memory.spec 64).clientState s0 (promoteRootSlabGenProg (e, (0, 0)))
        s1.mem ≠ s0.mem ∧ s1.mem 4 = 77 ∧
        readDirField e s1.mem dirSUsedIdx = 1 ∧ readDirField e s1.mem dirTUsedIdx = 1 ∧
        readPoolSlot e s1.mem 0 = 5 := by
  let sEmpty : Memory.State := { mem := fun a => if a = 4 then 77 else 0, frontier := 5 }
  have hwf0 : Memory.WellFormed 64 sEmpty :=
    ⟨by decide, fun a => by by_cases h : a = 4 <;> simp only [sEmpty, h, ↓reduceIte] <;> decide⟩
  have hv0 : RootPoolEnvValid 64 108 16 samplePromoteEnv :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  have hfr0 : samplePromoteEnv.streamBase + packedWords 108 1 64 ≤ sEmpty.frontier := by decide
  have hptr0 : RootPoolPtrBounds samplePromoteEnv := ⟨by decide, by decide, by decide⟩
  have hd0 : readDirField samplePromoteEnv sEmpty.mem dirSUsedIdx = 0 := by decide
  have hd1 : readDirField samplePromoteEnv sEmpty.mem dirTUsedIdx = 0 := by decide
  have hraw0 : PoolRawTailRep 16 samplePromoteEnv 2 (fun _ _ => False) (fun _ _ => 0) sEmpty.mem :=
    ⟨by decide, fun _ _ h => h.elim, fun _ _ h => h.elim,
      fun t ht => absurd (hd1 ▸ ht) (Nat.not_lt_zero _)⟩
  have f0 := poolRawTailInsert_framedTriple (u₁ := 0) (ord := 0) (val := 5)
    hv0 hwf0 hfr0 hptr0.tailDir_le hraw0 (by decide) (by decide) (by decide) id
  obtain ⟨hfr_0, hraw_0, htu_0, hdir_0, _⟩ := f0.post
  let s1 := (Memory.spec 64).clientState sEmpty
    (poolRawTailInsertGenProg (samplePromoteEnv, (0, (0, 5))))
  have hwf1 : Memory.WellFormed 64 s1 := (f0.wellFormed hwf0).post.2
  have f1 := poolRawTailInsert_framedTriple (u₁ := 0) (ord := 1) (val := 6)
    hv0 hwf1 (hfr_0 ▸ hfr0) hptr0.tailDir_le hraw_0 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hfr_1, hraw_1, htu_1, hdir_1, _⟩ := f1.post
  let s2 := (Memory.spec 64).clientState s1
    (poolRawTailInsertGenProg (samplePromoteEnv, (0, (1, 6))))
  have hwf2 : Memory.WellFormed 64 s2 := (f1.wellFormed hwf1).post.2
  have hfr2 : samplePromoteEnv.streamBase + packedWords 108 1 64 ≤ s2.frontier :=
    hfr_1 ▸ hfr_0 ▸ hfr0
  have hs2_su : readDirField samplePromoteEnv s2.mem dirSUsedIdx = 0 := by
    rw [hdir_1 _ (by decide) (by decide), hdir_0 _ (by decide) (by decide), hd0]
  have hraw2 : PoolRawTailRep 16 samplePromoteEnv
      (readDirField samplePromoteEnv s2.mem dirSUsedIdx * 1)
      (fun u o => if u = 0 then o < 2 else False)
      (fun u o => if u = 0 then 5 + o else 0) s2.mem := by
    rw [hs2_su, Nat.zero_mul]
    exact samplePromote_raw2 hraw_1 (by decide) (by decide)
  have fp := promoteRootSlab_framedTriple (u₁ := 0) (q_b := 0) hv0 hwf2 hfr2 hptr0 (by decide)
    hraw2
  obtain ⟨hfrP, _, hsP, htuP, _, _, _, _, _, _, hslotP, _, _⟩ := fp.post
  have hm4 : ((Memory.spec 64).clientState s2
      (promoteRootSlabGenProg (samplePromoteEnv, (0, 0)))).mem 4 = 77 := by
    rw [Memory.FramedTriple.mem_eq_of_frontier_eq fp hfrP 4 (by decide),
      Memory.FramedTriple.mem_eq_of_frontier_eq f1 hfr_1 4 (by decide),
      Memory.FramedTriple.mem_eq_of_frontier_eq f0 hfr_0 4 (by decide)]
    decide
  refine ⟨samplePromoteEnv, s2, ⟨108, 16, fun _ _ => False, fun _ _ => 0, fun o => 5 + o,
    hv0, hfr2, hptr0, by decide, hraw2⟩, hwf2, fun hm => ?_, hm4,
    hsP.trans (hs2_su ▸ rfl),
    Nat.add_right_cancel
      (htuP.trans (htu_1.trans (congrArg (· + 1) (htu_0.trans (congrArg (· + 1) hd1))))),
    by simpa only [hs2_su, Nat.zero_mul, Nat.zero_add] using hslotP 0 (by decide)⟩
  exact absurd (hs2_su.symm.trans ((congrArg (fun m => readDirField samplePromoteEnv m
    dirSUsedIdx) hm).symm.trans (hsP.trans (congrArg (· + 1) hs2_su)))) (by decide)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end
