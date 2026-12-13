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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.DemoteSwap
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# Shared Root Value Pool: `(K - 1)`-Step Slab Demotion (`demoteAndPopSlabGenProg`)

Implements the collision-free slab-demotion stage of shared opposite-ends root-pool pop-back
([LiLiangYuZhou2024], Sections 5.2, 5.3, and 5.6, `arXiv:2310.20536v1`, built atop
`RootPool.DemoteSwap`), leaving the outer amortized `O(1)` pop-back dispatcher to follow-up
slices:
* Moves the top slab's `K - 1` prefix entries (`ord = K - 2` down to `0`) back into the shared
  raw tail via `forRangeProg` (`demoteFeedLoopProg`, `cost = 24 * (e.slabSize - 1)`) using `0`
  extra `valBits` slots.
* Exposes parameter-free (`¬ReadsWidth`) `demoteAndPopSlabGenProg` (`cost ≤ 36 * e.slabSize + 6`),
  which swaps `(u₁, qPrev)` to the top physical slab via `demoteSwapIfLtGenProg`, reads the popped
  last slot `vRet`, decrements `dirSlabCnt[u₁]` and `dirSUsed`, and feeds the remaining `K - 1`
  entries into the raw tail, certified by `demoteAndPopSlab_framedTriple` (`Memory.FramedTriple`)
  and `realizes_demoteAndPopSlabGen` (`Realizes .exact`).

## Main definitions

* `demoteAndPopSlabGenProg`, `DemoteAndPopSlabPre`: parameter-free (`¬ReadsWidth`) slab-demotion
  and top-element pop program and admissibility domain.

## Main results

* `demoteAndPopSlab_framedTriple`, `realizes_demoteAndPopSlabGen`: `Memory.FramedTriple`
  (`cost ≤ 36 * e.slabSize + 6`, preserving `t.frontier = s.frontier`, `RootPoolRep`, and disjoint
  bitstream slices) and `Realizes .exact` certificates for `demoteAndPopSlabGenProg`.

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

/-! ## Section 1: `(K - 1)`-Step Slab-to-Tail Feed Loop (`demoteFeedLoopProg`) -/

private def demoteFeedStepGenProg : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((e, (u₁, sTop)), m) => do
    let ord ← pure (e.slabSize - 2 - m)
    let v ← readPoolSlotGenProg (e, sTop * e.slabSize + ord)
    poolRawTailInsertGenProg (e, (u₁, (ord, v)))

private def DemoteFeedStepPre (w : ℕ) : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((e, (u₁, sTop)), m), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      tailDirCap e ≤ 2 ^ e.ptrBits ∧
      u₁ < e.numRoots ∧
      (sTop + 1) * e.slabSize ≤ e.poolCap ∧
      m + 1 < e.slabSize ∧
      readPoolSlot e s.mem (sTop * e.slabSize + (e.slabSize - 2 - m)) < V ∧
      readDirField e s.mem dirTUsedIdx < e.poolCap ∧
      readDirField e s.mem dirTUsedIdx + 1 < tailDirCap e

private theorem demoteFeedStep_cost (x : (RootPoolEnv × (ℕ × ℕ)) × ℕ) (t : Memory.State) :
    1 ≤ memoryCost (demoteFeedStepGenProg x) t := by
  rcases x with ⟨⟨e, ⟨u₁, sTop⟩⟩, m⟩
  dsimp only [demoteFeedStepGenProg]
  rw [pure_bind, memoryCost_bind', memoryCost_readPoolSlotGenProg]
  omega

private theorem realizes_demoteFeedStepGen :
    Realizes .exact demoteFeedStepGenProg WordEncoding.encode WordEncoding.encode
      DemoteFeedStepPre (fun _ _ => 0) := by
  realize [realizes_readPoolSlotGen, realizes_poolRawTailInsertGen]
  all_goals
    rcases d with ⟨⟨e, ⟨u₁, sTop⟩⟩, m⟩
    obtain ⟨totalBits, V, hv, hfr, htd_ptr, hu, hsK, hm_lt, hv_lt, htu_pc, htu_td⟩ := h
    have hpow := rootPool_dirFields_lt_pow hv
    have hpc_w : e.poolCap < 2 ^ w := by
      have hk := rootPool_coord_fit_left hwords 6
      rwa [encRootPoolEnv_coord_6] at hk
    have hK_w : e.slabSize < 2 ^ w :=
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos sTop)).trans hsK).trans_lt hpc_w
    have hV_w : V ≤ 2 ^ w := hv.hV_vb.trans (Nat.pow_le_pow_right Nat.two_pos hv.hval_w)
    have h2_w : 2 < 2 ^ w := by
      have h1 : 1 ≤ e.numRoots := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hu)
      have hslab := hv.hslab
      dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
        dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap] at hpow
      omega
    have hp_pc : sTop * e.slabSize + (e.slabSize - 2 - m) < e.poolCap := by stride_omega
    have hpost := (readPoolSlot_framedTriple hv hfr hp_pc).post
    dsimp only [ReadPoolSlotPre, PoolRawTailInsertPre, Fits] at *
    try rw [← clientState_width w, ← clientResult_width w, hpost.2, hpost.1] at *
    first
    | exact ⟨totalBits, V, hv, hfr, hp_pc⟩
    | exact ⟨totalBits, V, hv, hfr, htd_ptr, hu, by omega, hv_lt, htu_pc, htu_td⟩
    | omega

private def demoteFeedLoopProg : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.Prog Unit :=
  fun (env, n) => forRangeProg demoteFeedStepGenProg env n

private theorem realizes_demoteFeedLoop :
    Realizes .exact demoteFeedLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (env, n) s => forRangeSafe demoteFeedStepGenProg DemoteFeedStepPre w env n s)
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_demoteFeedStepGen demoteFeedStep_cost

private theorem demoteFeedStep_framed {w totalBits V u₁ sTop k : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {tValsBase : ℕ → ℕ → ℕ} {uVals : ℕ → ℕ}
    {s₀ t : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s₀.frontier)
    (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits) (hu : u₁ < e.numRoots)
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap) (hk : k + 1 < e.slabSize)
    (ht_fr : t.frontier = s₀.frontier) (hwf_t : Memory.WellFormed w t)
    (hraw_t : PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1 - k))
      (fun u o => if u = u₁ then e.slabSize - 1 - k ≤ o ∧ o < e.slabSize - 1 else activeBase u o)
      (fun u o => if u = u₁ then uVals o else tValsBase u o) t.mem)
    (htu_t : readDirField e t.mem dirTUsedIdx = readDirField e s₀.mem dirTUsedIdx + k)
    (hd_t : ∀ f, f ≠ dirTUsedIdx → f < dirRootTailPosOff e →
      readDirField e t.mem f = readDirField e s₀.mem f)
    (hp_t : ∀ p < sTop * e.slabSize + (e.slabSize - 1 - k),
      readPoolSlot e t.mem p = readPoolSlot e s₀.mem p)
    (hdis_t : ∀ off width,
      (off + width ≤ e.dirBitOff ∨
        (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
        e.valPoolBitOff + poolValBits e ≤ off) →
      readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₀.mem)
    (hsl_vals : ∀ ord < e.slabSize - 1,
      readPoolSlot e s₀.mem (sTop * e.slabSize + ord) = uVals ord ∧ uVals ord < V) :
    DemoteFeedStepPre w ((e, (u₁, sTop)), k) t ∧
    Memory.FramedTriple w t (demoteFeedStepGenProg ((e, (u₁, sTop)), k)) 24
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t' =>
      t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
      PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1 - (k + 1)))
        (fun u o =>
          if u = u₁ then e.slabSize - 1 - (k + 1) ≤ o ∧ o < e.slabSize - 1 else activeBase u o)
        (fun u o => if u = u₁ then uVals o else tValsBase u o) t'.mem ∧
      readDirField e t'.mem dirTUsedIdx = readDirField e s₀.mem dirTUsedIdx + (k + 1) ∧
      (∀ f, f ≠ dirTUsedIdx → f < dirRootTailPosOff e →
        readDirField e t'.mem f = readDirField e s₀.mem f) ∧
      (∀ p < sTop * e.slabSize + (e.slabSize - 1 - (k + 1)),
        readPoolSlot e t'.mem p = readPoolSlot e s₀.mem p) ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  set ord := e.slabSize - 2 - k
  have hp_pc : sTop * e.slabSize + ord < e.poolCap := by stride_omega
  have hv_eq : readPoolSlot e t.mem (sTop * e.slabSize + ord) = uVals ord :=
    (hp_t _ (by omega)).trans (hsl_vals ord (by omega)).1
  have hv_lt : readPoolSlot e t.mem (sTop * e.slabSize + ord) < V :=
    hv_eq ▸ (hsl_vals ord (by omega)).2
  have hlow := hraw_t.low_le
  have htu_pc : readDirField e t.mem dirTUsedIdx < e.poolCap := by omega
  have hraw_k' : PoolRawTailRep V e (sTop * e.slabSize + ord + 1)
      (fun u o => if u = u₁ then e.slabSize - 1 - k ≤ o ∧ o < e.slabSize - 1 else activeBase u o)
      (fun u o => if u = u₁ then uVals o else tValsBase u o) t.mem := by
    rwa [show sTop * e.slabSize + ord + 1 = sTop * e.slabSize + (e.slabSize - 1 - k) by omega]
  have hnot_k : ¬(if u₁ = u₁ then e.slabSize - 1 - k ≤ ord ∧ ord < e.slabSize - 1
      else activeBase u₁ ord) := by
    rw [ite_eq_left rfl]
    omega
  refine ⟨⟨totalBits, V, hv, ht_fr ▸ hfr, htd_ptr, hu, hsK, hk, hv_lt, htu_pc, hraw_t.tUsed_lt⟩,
    ?_⟩
  dsimp only [demoteFeedStepGenProg]
  rw [pure_bind, show (24 : ℕ) = 2 + 22 from rfl]
  refine ((readPoolSlot_framedTriple hv (ht_fr ▸ hfr) hp_pc).mono le_rfl
    fun v t0 ⟨hv0, ht0⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [ht0, hv0]
  refine ((poolRawTailInsert_framedTriple (lowBound := sTop * e.slabSize + ord) hv hwf_t
    (ht_fr ▸ hfr) htd_ptr hraw_k' hu (by omega) hv_lt hnot_k).wellFormed hwf_t).mono le_rfl
    fun _ t' ⟨⟨hfr', hraw', htu', hd', hp', hdis'⟩, hwf'⟩ => ?_
  have hact_eq :
      (fun u o => (if u = u₁ then e.slabSize - 1 - k ≤ o ∧ o < e.slabSize - 1
        else activeBase u o) ∨ (u = u₁ ∧ o = ord)) =
      fun u o => if u = u₁ then e.slabSize - 1 - (k + 1) ≤ o ∧ o < e.slabSize - 1
        else activeBase u o := by
    ext u o
    by_cases hu_eq : u = u₁
    · subst u
      simp only [↓reduceIte, true_and]
      omega
    · simp only [hu_eq, ↓reduceIte, false_and, or_false]
  have hval_eq :
      Function.update (fun u o => if u = u₁ then uVals o else tValsBase u o) u₁
        (Function.update (fun o => if u₁ = u₁ then uVals o else tValsBase u₁ o) ord
          (readPoolSlot e t.mem (sTop * e.slabSize + ord))) =
      fun u o => if u = u₁ then uVals o else tValsBase u o := by
    ext u o
    by_cases hu_eq : u = u₁
    · subst u
      rw [Function.update_self, ite_eq_left rfl]
      by_cases ho_eq : o = ord
      · subst o
        update_simp
        exact hv_eq
      · update_simp
    · rw [Function.update_of_ne hu_eq, ite_eq_right hu_eq]
  rw [hact_eq, hval_eq] at hraw'
  rw [show sTop * e.slabSize + ord =
    sTop * e.slabSize + (e.slabSize - 1 - (k + 1)) from by omega] at hraw' hp'
  exact ⟨hfr'.trans ht_fr, hwf', hraw', htu'.trans (by rw [htu_t, Nat.add_assoc]),
    fun f h1 h2 => (hd' f h2 h1).trans (hd_t f h1 h2),
    fun p hp => (hp' p hp).trans (hp_t p (by omega)),
    fun off wd hd => (hdis' off wd hd).trans (hdis_t off wd hd)⟩

private theorem demoteFeedLoop_framed {w totalBits V u₁ sTop fuel : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {tValsBase : ℕ → ℕ → ℕ} {uVals : ℕ → ℕ}
    {s₀ : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hwf₀ : Memory.WellFormed w s₀) (hfr : e.streamBase + packedWords totalBits 1 w ≤ s₀.frontier)
    (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits) (hu : u₁ < e.numRoots)
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap) (hfuel_le : fuel ≤ e.slabSize - 1)
    (hraw₀ : PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1))
      (fun u o => if u = u₁ then False else activeBase u o)
      (fun u o => if u = u₁ then uVals o else tValsBase u o) s₀.mem)
    (hsl_vals : ∀ ord < e.slabSize - 1,
      readPoolSlot e s₀.mem (sTop * e.slabSize + ord) = uVals ord ∧ uVals ord < V) :
    forRangeSafe demoteFeedStepGenProg DemoteFeedStepPre w (e, (u₁, sTop)) fuel s₀ ∧
    Memory.FramedTriple w s₀ (demoteFeedLoopProg ((e, (u₁, sTop)), fuel)) (24 * fuel)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t =>
      t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1 - fuel))
        (fun u o => if u = u₁ then e.slabSize - 1 - fuel ≤ o ∧ o < e.slabSize - 1
          else activeBase u o)
        (fun u o => if u = u₁ then uVals o else tValsBase u o) t.mem ∧
      readDirField e t.mem dirTUsedIdx = readDirField e s₀.mem dirTUsedIdx + fuel ∧
      (∀ f, f ≠ dirTUsedIdx → f < dirRootTailPosOff e →
        readDirField e t.mem f = readDirField e s₀.mem f) ∧
      (∀ p < sTop * e.slabSize + (e.slabSize - 1 - fuel),
        readPoolSlot e t.mem p = readPoolSlot e s₀.mem p) ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  have hact0 :
      (fun u o => if u = u₁ then e.slabSize - 1 - 0 ≤ o ∧ o < e.slabSize - 1 else activeBase u o) =
      fun u o => if u = u₁ then False else activeBase u o := by
    ext u o
    by_cases hu_eq : u = u₁
    · subst u
      simp only [↓reduceIte]
      exact ⟨fun ⟨h1, h2⟩ => absurd h2 (not_lt_of_ge h1), False.elim⟩
    · simp only [ite_eq_right hu_eq]
  exact forRangeProg_framed (body := demoteFeedStepGenProg) (bodySafe := DemoteFeedStepPre)
    (env := (e, (u₁, sTop))) (n := fuel) (c := 24)
    (fun k t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1 - k))
        (fun u o => if u = u₁ then e.slabSize - 1 - k ≤ o ∧ o < e.slabSize - 1
          else activeBase u o)
        (fun u o => if u = u₁ then uVals o else tValsBase u o) t.mem ∧
      readDirField e t.mem dirTUsedIdx = readDirField e s₀.mem dirTUsedIdx + k ∧
      (∀ f, f ≠ dirTUsedIdx → f < dirRootTailPosOff e →
        readDirField e t.mem f = readDirField e s₀.mem f) ∧
      (∀ p < sTop * e.slabSize + (e.slabSize - 1 - k),
        readPoolSlot e t.mem p = readPoolSlot e s₀.mem p) ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s₀.mem))
    ⟨rfl, hwf₀, Nat.sub_zero _ ▸ hact0.symm ▸ hraw₀, (Nat.add_zero _).symm,
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    (fun k hk t ⟨ht_fr, hwf_t, hraw_t, htu_t, hd_t, hp_t, hdis_t⟩ _ =>
      demoteFeedStep_framed hv hfr htd_ptr hu hsK (by omega) ht_fr hwf_t hraw_t htu_t hd_t hp_t
        hdis_t hsl_vals)
    fun _ h _ => h

/-! ## Section 2: Slab Demotion & Top-Element Pop (`demoteAndPopSlabGenProg`) -/

/-- Parameter-free `Memory.Prog` demoting slab `(u₁, qPrev)` into `e.slabSize - 1` tail entries
and popping its last element (`vals u₁ (counts u₁ - 1)`). -/
def demoteAndPopSlabGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (e, (u₁, qPrev)) => do
    let sTop ← demoteSwapIfLtGenProg (e, (u₁, qPrev))
    let vRet ← readPoolSlotGenProg (e, sTop * e.slabSize + (e.slabSize - 1))
    writeDirFieldGenProg (e, (2 + u₁, qPrev))
    writeDirFieldGenProg (e, (0, sTop))
    demoteFeedLoopProg ((e, (u₁, sTop)), e.slabSize - 1)
    pure vRet

/-- Admissibility domain for `demoteAndPopSlabGenProg` on full slab boundary
`counts u₁ = (qPrev + 1) * e.slabSize`. -/
@[expose] def DemoteAndPopSlabPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (u₁, qPrev)), s =>
    ∃ totalBits V counts vals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      RootPoolRep V e counts vals s.mem ∧
      u₁ < e.numRoots ∧
      qPrev + 1 = readDirField e s.mem (dirSlabCntIdx u₁) ∧
      counts u₁ = (qPrev + 1) * e.slabSize

private theorem demote_slab_dir_range {e : RootPoolEnv} (hs : 1 ≤ e.slabSize) {u : ℕ}
    (hu : u < e.numRoots) (j sb : ℕ) (hj : (j + 1) * e.slabSize ≤ e.tableCap1)
    (hsb : (sb + 1) * e.slabSize ≤ e.poolCap) :
    dirRootSlabOff e ≤ dirRootSlabIdx e u j ∧ dirRootSlabIdx e u j < dirRootTailPosOff e ∧
    dirRootSlabOff e ≤ dirSlabOwnerRootIdx e sb ∧ dirSlabOwnerRootIdx e sb < dirRootTailPosOff e ∧
    dirRootSlabOff e ≤ dirSlabOwnerOrdIdx e sb ∧ dirSlabOwnerOrdIdx e sb < dirRootTailPosOff e := by
  have hm0 : max e.slabSize 1 = e.slabSize := max_eq_left hs
  have hjm : j < maxRootSlabs e := by
    dsimp only [maxRootSlabs]
    rw [hm0]
    stride_omega
  have hsbm : sb < maxPoolSlabs e := by
    dsimp only [maxPoolSlabs]
    rw [hm0]
    stride_omega
  have hmul : u * maxRootSlabs e + j < e.numRoots * maxRootSlabs e := by stride_omega
  dsimp only [dirRootSlabIdx, dirSlabOwnerRootIdx, dirSlabOwnerOrdIdx, dirRootTailPosOff,
    dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem demote_hdr_dir_bounds {e : RootPoolEnv} {u : ℕ} (hu : u < e.numRoots) :
    dirSUsedIdx < dirRootSlabOff e ∧ dirTUsedIdx < dirRootSlabOff e ∧
      dirSlabCntIdx u < dirRootSlabOff e ∧ dirRootSlabOff e ≤ dirRootTailPosOff e := by
  dsimp only [dirSUsedIdx, dirTUsedIdx, dirSlabCntIdx, dirSlabCntOff, dirRootSlabOff,
    dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem demote_hdr_write_bounds {e : RootPoolEnv} {u₁ : ℕ} (qPrev sTop : ℕ)
    (hslab : 1 ≤ e.slabSize) (hu : u₁ < e.numRoots) (hptr : RootPoolPtrBounds e)
    (hq_bd : (qPrev + 1) * e.slabSize ≤ e.tableCap1) (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap) :
    dirSlabCntIdx u₁ < poolDirFields e ∧ dirSUsedIdx < poolDirFields e ∧
      qPrev < 2 ^ e.ptrBits ∧ sTop < 2 ^ e.ptrBits := by
  have hm0 : max e.slabSize 1 = e.slabSize := max_eq_left hslab
  have hq_mrs : qPrev < maxRootSlabs e := by
    dsimp only [maxRootSlabs]
    rw [hm0]
    stride_omega
  have hs_mps : sTop < maxPoolSlabs e := by
    dsimp only [maxPoolSlabs]
    rw [hm0]
    stride_omega
  have hdir : dirSlabCntIdx u₁ < poolDirFields e ∧ dirSUsedIdx < poolDirFields e := by
    dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
      dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, dirSlabCntIdx, dirSlabCntOff,
      dirSUsedIdx, tailDirCap]
    exact ⟨by omega, by omega⟩
  exact ⟨hdir.1, hdir.2, hq_mrs.trans_le hptr.maxRootSlabs_le,
    hs_mps.trans_le hptr.maxPoolSlabs_le⟩

private theorem demote_post_hdr_setup {V u₁ qPrev sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ mem₂ mem₃ : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀) (hu : u₁ < e.numRoots)
    (hq_top : qPrev + 1 = readDirField e mem₀ (dirSlabCntIdx u₁))
    (hcnt0 : counts u₁ = (qPrev + 1) * e.slabSize)
    (hv_top : ∀ off < e.slabSize,
      readPoolSlot e mem₁ (sTop * e.slabSize + off) = vals u₁ (qPrev * e.slabSize + off))
    (hraw₁ : PoolRawTailRep V e ((sTop + 1) * e.slabSize)
      (fun u o => u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) *
        e.slabSize)
      (fun u o => vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₁)
    (hd₂_oth : ∀ f, f ≠ dirSlabCntIdx u₁ → readDirField e mem₂ f = readDirField e mem₁ f)
    (hd₃_oth : ∀ f, f ≠ dirSUsedIdx → readDirField e mem₃ f = readDirField e mem₂ f)
    (hp31 : ∀ p < e.poolCap, readPoolSlot e mem₃ p = readPoolSlot e mem₁ p) :
    PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1))
      (fun u o => if u = u₁ then False
        else u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize)
      (fun u o => if u = u₁ then vals u₁ (qPrev * e.slabSize + o)
        else vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₃ ∧
    (∀ ord < e.slabSize - 1,
      readPoolSlot e mem₃ (sTop * e.slabSize + ord) = vals u₁ (qPrev * e.slabSize + ord) ∧
      vals u₁ (qPrev * e.slabSize + ord) < V) ∧
    readDirField e mem₃ dirTUsedIdx = readDirField e mem₁ dirTUsedIdx ∧
    (∀ f, f ≠ dirSUsedIdx → f ≠ dirSlabCntIdx u₁ →
      readDirField e mem₃ f = readDirField e mem₁ f) := by
  have hd31 : ∀ f, f ≠ dirSUsedIdx → f ≠ dirSlabCntIdx u₁ →
      readDirField e mem₃ f = readDirField e mem₁ f :=
    fun f h1 h2 => (hd₃_oth f h1).trans (hd₂_oth f h2)
  have htu31 : readDirField e mem₃ dirTUsedIdx = readDirField e mem₁ dirTUsedIdx :=
    hd31 _ (by decide) (by
      dsimp only [dirTUsedIdx, dirSlabCntIdx, dirSlabCntOff]
      omega)
  have hraw3_pre : PoolRawTailRep V e ((sTop + 1) * e.slabSize)
      (fun u o => u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) *
        e.slabSize)
      (fun u o => vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₃ := by
    obtain ⟨hsu_rs, _, hq_rs, _⟩ := demote_hdr_dir_bounds hu
    exact hraw₁.congr htu31 (fun f hge _ => hd31 f (by omega) (by omega))
      fun p _ hp => hp31 p hp
  have hact_iff : ∀ u o,
      (u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize) ↔
        if u = u₁ then False
        else u < e.numRoots ∧
          o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize := by
    intro u o
    by_cases hu_eq : u = u₁
    · subst u
      simp only [↓reduceIte, iff_false, not_and, not_lt]
      intro _
      rw [← hq_top, hcnt0, Nat.sub_self]
      exact Nat.zero_le _
    · rw [ite_eq_right hu_eq]
  have hlow3 : sTop * e.slabSize + (e.slabSize - 1) + readDirField e mem₃ dirTUsedIdx ≤
      e.poolCap := by
    have hlow1 := hraw3_pre.low_le
    rw [Nat.add_one_mul] at hlow1
    omega
  have hne_of {u o : ℕ} (hao : if u = u₁ then False
      else u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize) :
      u ≠ u₁ := by
    rintro rfl
    simp only [↓reduceIte] at hao
  refine ⟨⟨hlow3, fun u o hao => ?_, fun u o hao => ?_, fun t ht => ?_⟩, fun ord hord => ?_,
      htu31, hd31⟩
  · have hne := hne_of hao
    obtain ⟨hu', ho', hv'⟩ := hraw3_pre.active_bounds u o ((hact_iff u o).mpr hao)
    exact ⟨hu', ho', by simpa only [ite_eq_right hne] using hv'⟩
  · have hne := hne_of hao
    simpa only [ite_eq_right hne] using hraw3_pre.tail_fwd u o ((hact_iff u o).mpr hao)
  · obtain ⟨hao, htp⟩ := hraw3_pre.tail_bwd t ht
    exact ⟨(hact_iff _ _).mp hao, htp⟩
  · have hp_pc : sTop * e.slabSize + ord < e.poolCap := by stride_omega
    obtain ⟨_, _, _, hv_bd⟩ := hrep.root_bounds u₁ hu
    rw [hp31 _ hp_pc, hv_top ord (by omega)]
    exact ⟨rfl, hv_bd _ (by
      rw [hcnt0, Nat.add_one_mul qPrev e.slabSize]
      omega)⟩

private theorem demote_raw4_of_feed {V u₁ qPrev sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₄ : ℕ → ℕ}
    (hu : u₁ < e.numRoots) (hcnt0 : counts u₁ = (qPrev + 1) * e.slabSize)
    (hq4_u : readDirField e mem₄ (dirSlabCntIdx u₁) = qPrev)
    (hq4_other : ∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem₄ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u))
    (hraw4 : PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1 - (e.slabSize - 1)))
      (fun u o => if u = u₁ then e.slabSize - 1 - (e.slabSize - 1) ≤ o ∧ o < e.slabSize - 1
        else u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize)
      (fun u o => if u = u₁ then vals u₁ (qPrev * e.slabSize + o)
        else vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₄) :
    let counts' := Function.update counts u₁ (counts u₁ - 1)
    PoolRawTailRep V e (sTop * e.slabSize)
      (fun u o =>
        u < e.numRoots ∧ o < counts' u - readDirField e mem₄ (dirSlabCntIdx u) * e.slabSize)
      (fun u o => vals u (readDirField e mem₄ (dirSlabCntIdx u) * e.slabSize + o)) mem₄ := by
  intro counts'
  have hlow := by simpa only [Nat.sub_self, Nat.add_zero] using hraw4.low_le
  have hact_iff : ∀ u o, (if u = u₁ then e.slabSize - 1 - (e.slabSize - 1) ≤ o ∧
      o < e.slabSize - 1 else u < e.numRoots ∧
      o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize) ↔ (u < e.numRoots ∧
      o < counts' u - readDirField e mem₄ (dirSlabCntIdx u) * e.slabSize) := fun u o => by
    dsimp only [counts']
    by_cases hu_eq : u = u₁
    · subst u
      update_simp
      rw [Nat.sub_self, hq4_u, hcnt0, Nat.add_one_mul]
      exact ⟨fun h => ⟨hu, by omega⟩, fun h => ⟨Nat.zero_le _, by omega⟩⟩
    · update_simp
      exact and_congr_right fun hu' => by rw [hq4_other u hu' hu_eq]
  have hval_pt : ∀ u < e.numRoots, ∀ o, (if u = u₁ then vals u₁ (qPrev * e.slabSize + o)
      else vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) =
      vals u (readDirField e mem₄ (dirSlabCntIdx u) * e.slabSize + o) := fun u hu' o => by
    by_cases hu_eq : u = u₁
    · rw [ite_eq_left hu_eq, hu_eq, hq4_u]
    · rw [ite_eq_right hu_eq, hq4_other u hu' hu_eq]
  refine ⟨hlow, fun u o hao => ?_, fun u o hao => ?_, fun t ht => ?_⟩
  · obtain ⟨hu', ho', hv'⟩ := hraw4.active_bounds u o ((hact_iff u o).mpr hao)
    exact ⟨hu', ho', hval_pt u hu' o ▸ hv'⟩
  · obtain ⟨h1, h2, h3, hpv⟩ := hraw4.tail_fwd u o ((hact_iff u o).mpr hao)
    exact ⟨h1, h2, h3, hpv.trans (hval_pt u hao.1 o)⟩
  · exact ⟨(hact_iff _ _).mp (hraw4.tail_bwd t ht).1, (hraw4.tail_bwd t ht).2⟩

private theorem demote_dir_eq_of_stages {V u₁ qPrev sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ mem₃ mem₄ : ℕ → ℕ}
    (hslab : 1 ≤ e.slabSize) (hrep : RootPoolRep V e counts vals mem₀) (hu : u₁ < e.numRoots)
    (hcnt0 : counts u₁ = (qPrev + 1) * e.slabSize)
    (hsu0 : readDirField e mem₀ dirSUsedIdx = sTop + 1)
    (htu1 : readDirField e mem₁ dirTUsedIdx = readDirField e mem₀ dirTUsedIdx)
    (hq1_oth : ∀ u < e.numRoots,
      readDirField e mem₁ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u))
    (hsu3 : readDirField e mem₃ dirSUsedIdx = sTop)
    (hq3_u : readDirField e mem₃ (dirSlabCntIdx u₁) = qPrev)
    (htu31 : readDirField e mem₃ dirTUsedIdx = readDirField e mem₁ dirTUsedIdx)
    (hd31 : ∀ f, f ≠ dirSUsedIdx → f ≠ dirSlabCntIdx u₁ →
      readDirField e mem₃ f = readDirField e mem₁ f)
    (htu4 : readDirField e mem₄ dirTUsedIdx = readDirField e mem₃ dirTUsedIdx + (e.slabSize - 1))
    (hd4_oth : ∀ f, f ≠ dirTUsedIdx → f < dirRootTailPosOff e →
      readDirField e mem₄ f = readDirField e mem₃ f) :
    let counts' := Function.update counts u₁ (counts u₁ - 1)
    readDirField e mem₄ dirSUsedIdx = sTop ∧
    readDirField e mem₄ (dirSlabCntIdx u₁) = qPrev ∧
    (∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem₄ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u)) ∧
    (∀ f, dirRootSlabOff e ≤ f → f < dirRootTailPosOff e →
      readDirField e mem₄ f = readDirField e mem₁ f) ∧
    (∑ u ∈ range e.numRoots, counts' u) + 1 = ∑ u ∈ range e.numRoots, counts u ∧
    readDirField e mem₄ dirSUsedIdx * e.slabSize + readDirField e mem₄ dirTUsedIdx =
      ∑ u ∈ range e.numRoots, counts' u := by
  intro counts'
  obtain ⟨hsu_rs, _, hq_rs, hrs_rt⟩ := demote_hdr_dir_bounds hu
  have hne_dir {k : ℕ} (hk : k < dirSlabCntOff) (u : ℕ) : dirSlabCntIdx u ≠ k :=
    Nat.ne_of_gt (hk.trans_le (Nat.le_add_right _ u))
  have hsum_upd : (∑ u ∈ range e.numRoots, counts' u) + 1 = ∑ u ∈ range e.numRoots, counts u := by
    have hmem := mem_range.mpr hu
    dsimp only [counts']
    rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ counts hmem, Function.update_self,
      sum_congr rfl fun x hx => Function.update_of_ne (ne_of_mem_erase hx) _ _,
      hcnt0, Nat.add_one_mul qPrev]
    omega
  refine ⟨(hd4_oth _ (by decide) (hsu_rs.trans_le hrs_rt)).trans hsu3,
    (hd4_oth _ (hne_dir (by decide) u₁) (hq_rs.trans_le hrs_rt)).trans hq3_u, fun u hu' hne => by
      obtain ⟨_, _, hq_rs', _⟩ := demote_hdr_dir_bounds hu'
      exact (hd4_oth _ (hne_dir (by decide) u) (hq_rs'.trans_le hrs_rt)).trans
        ((hd31 _ (hne_dir (by decide) u) (fun h => hne (Nat.add_left_cancel h))).trans
          (hq1_oth u hu')),
    fun f hlo hhi => (hd4_oth f (by omega) hhi).trans (hd31 f (by omega) (by omega)), hsum_upd, ?_⟩
  have hst0 := hrep.st_eq
  have hsu_rw := (congrArg (· * e.slabSize) hsu0).trans (Nat.add_one_mul sTop e.slabSize)
  rw [(hd4_oth _ (by decide) (hsu_rs.trans_le hrs_rt)).trans hsu3, htu4, htu31, htu1]
  omega

private theorem demote_slabs_of_stages {V u₁ qPrev sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ mem₃ mem₄ : ℕ → ℕ}
    (hslab : 1 ≤ e.slabSize) (hrep : RootPoolRep V e counts vals mem₀)
    (hq_top : qPrev + 1 = readDirField e mem₀ (dirSlabCntIdx u₁))
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (hsu4 : readDirField e mem₄ dirSUsedIdx = sTop)
    (hq4_u : readDirField e mem₄ (dirSlabCntIdx u₁) = qPrev)
    (hq4_oth : ∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem₄ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u))
    (hdir41 : ∀ f, dirRootSlabOff e ≤ f → f < dirRootTailPosOff e →
      readDirField e mem₄ f = readDirField e mem₁ f)
    (hslab_f1 : ∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      ¬(u = u₁ ∧ j = qPrev) →
      let sb := readDirField e mem₁ (dirRootSlabIdx e u j)
      sb < sTop ∧ readDirField e mem₁ (dirSlabOwnerRootIdx e sb) = u ∧
      readDirField e mem₁ (dirSlabOwnerOrdIdx e sb) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem₁ (sb * e.slabSize + off) = vals u (j * e.slabSize + off))
    (hslab_b1 : ∀ sb < sTop,
      let u := readDirField e mem₁ (dirSlabOwnerRootIdx e sb)
      let j := readDirField e mem₁ (dirSlabOwnerOrdIdx e sb)
      u < e.numRoots ∧ j < readDirField e mem₀ (dirSlabCntIdx u) ∧
      ¬(u = u₁ ∧ j = qPrev) ∧ readDirField e mem₁ (dirRootSlabIdx e u j) = sb)
    (hp31 : ∀ p < e.poolCap, readPoolSlot e mem₃ p = readPoolSlot e mem₁ p)
    (hp4_low : ∀ p < sTop * e.slabSize, readPoolSlot e mem₄ p = readPoolSlot e mem₃ p) :
    (∀ u < e.numRoots, ∀ j < readDirField e mem₄ (dirSlabCntIdx u),
      let sb := readDirField e mem₄ (dirRootSlabIdx e u j)
      sb < readDirField e mem₄ dirSUsedIdx ∧
      readDirField e mem₄ (dirSlabOwnerRootIdx e sb) = u ∧
      readDirField e mem₄ (dirSlabOwnerOrdIdx e sb) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem₄ (sb * e.slabSize + off) = vals u (j * e.slabSize + off)) ∧
    (∀ sb < readDirField e mem₄ dirSUsedIdx,
      let u := readDirField e mem₄ (dirSlabOwnerRootIdx e sb)
      let j := readDirField e mem₄ (dirSlabOwnerOrdIdx e sb)
      u < e.numRoots ∧ j < readDirField e mem₄ (dirSlabCntIdx u) ∧
      readDirField e mem₄ (dirRootSlabIdx e u j) = sb) := by
  refine ⟨fun u hu' j hj => ?_, fun sb hsb => ?_⟩
  · have hj_old : j < readDirField e mem₀ (dirSlabCntIdx u) :=
      if hu_eq : u = u₁ then hu_eq.symm ▸ hq_top ▸ Nat.lt_succ_of_lt (hq4_u ▸ hu_eq ▸ hj)
      else hq4_oth u hu' hu_eq ▸ hj
    obtain ⟨hsb_lt, hsr1, hso1, hsl_v1⟩ := hslab_f1 u hu' j hj_old
      fun ⟨h1, h2⟩ => absurd (hq4_u ▸ h1 ▸ h2 ▸ hj) (lt_irrefl _)
    obtain ⟨hc_u, hqK_u, _, _⟩ := hrep.root_bounds u hu'
    obtain ⟨a1, a2, b1, b2, c1, c2⟩ := demote_slab_dir_range hslab hu'
      j (readDirField e mem₁ (dirRootSlabIdx e u j)) (by stride_omega) (by stride_omega)
    rw [hsu4, hdir41 _ a1 a2]
    dsimp only
    rw [hdir41 _ b1 b2, hdir41 _ c1 c2]
    exact ⟨hsb_lt, hsr1, hso1, fun off hoff => by
      rw [hp4_low _ (by stride_omega), hp31 _ (by stride_omega)]
      exact hsl_v1 off hoff⟩
  · obtain ⟨hu', hj', hne_rem, hrs1⟩ := hslab_b1 sb (hsu4 ▸ hsb)
    obtain ⟨hc_u, hqK_u, _, _⟩ := hrep.root_bounds _ hu'
    obtain ⟨a1, a2, b1, b2, c1, c2⟩ := demote_slab_dir_range hslab hu'
      (readDirField e mem₁ (dirSlabOwnerOrdIdx e sb)) sb (by stride_omega) (by stride_omega)
    rw [hdir41 _ b1 b2, hdir41 _ c1 c2]
    dsimp only
    rw [hdir41 _ a1 a2]
    exact ⟨hu', if hu_eq : readDirField e mem₁ (dirSlabOwnerRootIdx e sb) = u₁ then by
        rw [hu_eq, hq4_u]
        rw [hu_eq, ← hq_top] at hj'
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj') (fun h => hne_rem ⟨hu_eq, h⟩)
      else hq4_oth _ hu' hu_eq ▸ hj', hrs1⟩

private theorem demote_rep_of_slab {V u₁ qPrev sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ mem₃ mem₄ : ℕ → ℕ}
    (hslab : 1 ≤ e.slabSize) (hrep : RootPoolRep V e counts vals mem₀) (hu : u₁ < e.numRoots)
    (hq_top : qPrev + 1 = readDirField e mem₀ (dirSlabCntIdx u₁))
    (hcnt0 : counts u₁ = (qPrev + 1) * e.slabSize) (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (hsu0 : readDirField e mem₀ dirSUsedIdx = sTop + 1)
    (htu1 : readDirField e mem₁ dirTUsedIdx = readDirField e mem₀ dirTUsedIdx)
    (hq1_oth : ∀ u < e.numRoots,
      readDirField e mem₁ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u))
    (hslab_f1 : ∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      ¬(u = u₁ ∧ j = qPrev) →
      let sb := readDirField e mem₁ (dirRootSlabIdx e u j)
      sb < sTop ∧ readDirField e mem₁ (dirSlabOwnerRootIdx e sb) = u ∧
      readDirField e mem₁ (dirSlabOwnerOrdIdx e sb) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem₁ (sb * e.slabSize + off) = vals u (j * e.slabSize + off))
    (hslab_b1 : ∀ sb < sTop,
      let u := readDirField e mem₁ (dirSlabOwnerRootIdx e sb)
      let j := readDirField e mem₁ (dirSlabOwnerOrdIdx e sb)
      u < e.numRoots ∧ j < readDirField e mem₀ (dirSlabCntIdx u) ∧
      ¬(u = u₁ ∧ j = qPrev) ∧ readDirField e mem₁ (dirRootSlabIdx e u j) = sb)
    (hsu3 : readDirField e mem₃ dirSUsedIdx = sTop)
    (hq3_u : readDirField e mem₃ (dirSlabCntIdx u₁) = qPrev)
    (hp31 : ∀ p < e.poolCap, readPoolSlot e mem₃ p = readPoolSlot e mem₁ p)
    (htu31 : readDirField e mem₃ dirTUsedIdx = readDirField e mem₁ dirTUsedIdx)
    (hd31 : ∀ f, f ≠ dirSUsedIdx → f ≠ dirSlabCntIdx u₁ →
      readDirField e mem₃ f = readDirField e mem₁ f)
    (htu4 : readDirField e mem₄ dirTUsedIdx = readDirField e mem₃ dirTUsedIdx + (e.slabSize - 1))
    (hd4_oth : ∀ f, f ≠ dirTUsedIdx → f < dirRootTailPosOff e →
      readDirField e mem₄ f = readDirField e mem₃ f)
    (hp4_low : ∀ p < sTop * e.slabSize, readPoolSlot e mem₄ p = readPoolSlot e mem₃ p)
    (hraw4 : PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1 - (e.slabSize - 1)))
      (fun u o => if u = u₁ then e.slabSize - 1 - (e.slabSize - 1) ≤ o ∧ o < e.slabSize - 1
        else u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize)
      (fun u o => if u = u₁ then vals u₁ (qPrev * e.slabSize + o)
        else vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₄) :
    let counts' := Function.update counts u₁ (counts u₁ - 1)
    RootPoolRep V e counts' vals mem₄ ∧
    readDirField e mem₄ (dirSlabCntIdx u₁) = qPrev ∧
    (∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem₄ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u)) := by
  intro counts'
  obtain ⟨hsu4, hq4_u, hq4_oth, hdir41, hsum_upd, hst_eq4⟩ := demote_dir_eq_of_stages hslab hrep
    hu hcnt0 hsu0 htu1 hq1_oth hsu3 hq3_u htu31 hd31 htu4 hd4_oth
  obtain ⟨hslab_f4, hslab_b4⟩ := demote_slabs_of_stages hslab hrep hq_top hsK hsu4 hq4_u
    hq4_oth hdir41 hslab_f1 hslab_b1 hp31 hp4_low
  refine ⟨RootPoolRep.of_rawTail (lowBound := sTop * e.slabSize)
      ((Nat.le_add_right _ 1).trans (hsum_upd ▸ hrep.sum_le)) hst_eq4 (fun u hu' => ?_)
      hslab_f4 hslab_b4 (demote_raw4_of_feed hu hcnt0 hq4_u hq4_oth hraw4), hq4_u, hq4_oth⟩
  dsimp only [counts']
  exact if hu_eq : u = u₁ then by
    subst u
    obtain ⟨hc, _, _, hv_bd⟩ := hrep.root_bounds u₁ hu'
    have hcnt1 : counts u₁ - 1 = qPrev * e.slabSize + (e.slabSize - 1) := by
      rw [hcnt0, Nat.add_one_mul, Nat.add_sub_assoc hslab]
    update_simp
    rw [hq4_u, hcnt1]
    exact ⟨(hcnt1 ▸ Nat.sub_le _ 1).trans hc, Nat.le_add_right _ _,
      (Nat.add_sub_cancel_left (qPrev * e.slabSize) (e.slabSize - 1)).symm ▸
        (Nat.sub_lt hslab Nat.one_pos).trans_le (Nat.le_mul_of_pos_left _ Nat.two_pos),
      fun idx hidx => hv_bd idx (hidx.trans_le (hcnt1 ▸ Nat.sub_le _ 1))⟩
  else by
    update_simp
    exact (hq4_oth u hu' hu_eq).symm ▸ hrep.root_bounds u hu'

private theorem demoteAndPopSlab_setup {w totalBits V u₁ qPrev : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hq_top : qPrev + 1 = readDirField e s.mem (dirSlabCntIdx u₁))
    (hcnt0 : counts u₁ = (qPrev + 1) * e.slabSize) :
    let sTop := readDirField e s.mem dirSUsedIdx - 1
    let s1 := (Memory.spec 0).clientState s (demoteSwapIfLtGenProg (e, (u₁, qPrev)))
    let s2 := (Memory.spec 0).clientState s1 (writeDirFieldGenProg (e, (2 + u₁, qPrev)))
    let s3 := (Memory.spec 0).clientState s2 (writeDirFieldGenProg (e, (0, sTop)))
    DemoteSwapIfLtPre w (e, (u₁, qPrev)) s ∧
    (Memory.spec 0).clientResult s (demoteSwapIfLtGenProg (e, (u₁, qPrev))) = sTop ∧
    (sTop + 1) * e.slabSize ≤ e.poolCap ∧
    s1.frontier = s.frontier ∧ s2.frontier = s.frontier ∧
    forRangeSafe demoteFeedStepGenProg DemoteFeedStepPre w (e, (u₁, sTop)) (e.slabSize - 1) s3 ∧
    dirSlabCntIdx u₁ < poolDirFields e ∧ dirSUsedIdx < poolDirFields e ∧
    qPrev < 2 ^ e.ptrBits ∧ sTop < 2 ^ e.ptrBits := by
  intro sTop s1 s2 s3
  have hslab := hv.hslab
  have hsw := demoteSwapIfLt_framedTriple hv hwf hfr hptr hrep hu (by omega : qPrev < _)
  obtain ⟨hr1, hfr1, hwf1, hsK, _, _, _, hv_top, _, _, hraw1, _⟩ := hsw.post
  obtain ⟨hq_idx, hs_idx, hq_ptr, hsT_ptr⟩ := demote_hdr_write_bounds qPrev sTop hslab hu hptr
    (hcnt0 ▸ (hrep.root_bounds u₁ hu).1) hsK
  have hw1 := (writeDirField_framedTriple hv hwf1 (hfr1 ▸ hfr) hq_idx hq_ptr).wellFormed hwf1
  obtain ⟨⟨hfr2, _, hd2, hp2, _⟩, hwf2⟩ := hw1.post
  have hw2 := (writeDirField_framedTriple hv hwf2
    (hfr2 ▸ hfr1 ▸ hfr) hs_idx hsT_ptr).wellFormed hwf2
  obtain ⟨⟨hfr3, _, hd3, hp3, _⟩, hwf3⟩ := hw2.post
  obtain ⟨hraw3, hsl3, _, _⟩ := demote_post_hdr_setup hrep hu hq_top hcnt0 hv_top hraw1
    hd2 hd3 fun p hp => (hp3 p hp).trans (hp2 p hp)
  have hfd := demoteFeedLoop_framed hv hwf3 ((hfr3.trans (hfr2.trans hfr1)) ▸ hfr) hptr.tailDir_le
    hu hsK le_rfl hraw3 hsl3
  simp only [s1, s2, s3, ← clientState_width w, ← clientResult_width w]
  exact ⟨⟨totalBits, V, counts, vals, hv, hfr, hptr, hrep, hu, by omega⟩, hr1, hsK,
    hfr1, hfr2.trans hfr1, hfd.1, hq_idx, hs_idx, hq_ptr, hsT_ptr⟩

/-- `Memory.FramedTriple` specification for `demoteAndPopSlabGenProg`
(`cost ≤ 36 * e.slabSize + 6`), returning `vals u₁ (counts u₁ - 1)` and preserving `RootPoolRep`
for `Function.update counts u₁ (counts u₁ - 1)`. -/
theorem demoteAndPopSlab_framedTriple {w totalBits V u₁ qPrev : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hq_top : qPrev + 1 = readDirField e s.mem (dirSlabCntIdx u₁))
    (hcnt0 : counts u₁ = (qPrev + 1) * e.slabSize) :
    Memory.FramedTriple w s (demoteAndPopSlabGenProg (e, (u₁, qPrev))) (36 * e.slabSize + 6)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = vals u₁ (counts u₁ - 1) ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      readDirField e t.mem (dirSlabCntIdx u₁) = qPrev ∧
      (∀ u < e.numRoots, u ≠ u₁ →
        readDirField e t.mem (dirSlabCntIdx u) = readDirField e s.mem (dirSlabCntIdx u)) ∧
      RootPoolRep V e (Function.update counts u₁ (counts u₁ - 1)) vals t.mem ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have hslab := hv.hslab
  dsimp only [demoteAndPopSlabGenProg]
  rw [show 36 * e.slabSize + 6 = 12 * e.slabSize + 20 + (2 + (4 + (4 + 24 * (e.slabSize - 1))))
    from by omega]
  refine ((demoteSwapIfLt_framedTriple hv hwf hfr hptr hrep hu (by omega)).mono le_rfl
    fun r1 t1 ⟨hr1, hfr1, hwf1, hsK, _, htu1, hq1, hv_top, hf1, hb1, hraw1, hd1⟩ => ?_).bind_same
  rw [hr1]
  refine ((readPoolSlot_framedTriple hv (hfr1 ▸ hfr) (by stride_omega)).mono le_rfl
    fun vR t1' ⟨hvR, ht1'⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [ht1', hvR]
  obtain ⟨hq_idx, hs_idx, hq_ptr, hsT_ptr⟩ := demote_hdr_write_bounds qPrev
    (readDirField e s.mem dirSUsedIdx - 1) hslab hu hptr (hcnt0 ▸ (hrep.root_bounds u₁ hu).1) hsK
  refine ((writeDirField_framedTriple hv hwf1 (hfr1 ▸ hfr) hq_idx hq_ptr).wellFormed hwf1
    |>.mono le_rfl fun _ t2 ⟨⟨hfr2, hq2, hd2, hp2, hdis2⟩, hwf2⟩ => ?_).bind_same
  refine ((writeDirField_framedTriple hv hwf2 (hfr2 ▸ hfr1 ▸ hfr) hs_idx hsT_ptr).wellFormed hwf2
    |>.mono le_rfl fun _ t3 ⟨⟨hfr3, hsu3, hd3, hp3, hdis3⟩, hwf3⟩ => ?_).bind_same
  have hp31 : ∀ p < e.poolCap, readPoolSlot e t3.mem p = readPoolSlot e t1.mem p :=
    fun p hp => (hp3 p hp).trans (hp2 p hp)
  obtain ⟨hraw3, hsl3, htu31, hd31⟩ := demote_post_hdr_setup hrep hu hq_top hcnt0
    hv_top hraw1 hd2 hd3 hp31
  rw [← Nat.add_zero (24 * (e.slabSize - 1))]
  refine ((demoteFeedLoop_framed hv hwf3 (hfr3 ▸ hfr2 ▸ hfr1 ▸ hfr) hptr.tailDir_le hu hsK
    le_rfl hraw3 hsl3).2.mono le_rfl
    fun _ t4 ⟨hfr4, hwf4, hraw4, htu4, hd4, hp4, hdis4⟩ => Memory.FramedTriple.pure
      (a := readPoolSlot e t1.mem ((readDirField e s.mem dirSUsedIdx - 1) * e.slabSize +
        (e.slabSize - 1))) ?_).bind_same
  have hsu0 : readDirField e s.mem dirSUsedIdx = readDirField e s.mem dirSUsedIdx - 1 + 1 := by
    obtain ⟨hs_lt, _, _, _⟩ := hrep.slab_fwd u₁ hu qPrev (by omega)
    omega
  obtain ⟨hrep4, hq4_u, hq4_oth⟩ := demote_rep_of_slab hv.hslab hrep hu hq_top hcnt0 hsK
    hsu0 htu1 hq1 hf1 hb1 hsu3 ((hd3 _ (by
      dsimp only [dirSlabCntIdx, dirSlabCntOff, dirSUsedIdx]
      omega)).trans hq2) hp31 htu31 hd31 htu4 hd4 (fun p hp => hp4 p (by omega)) hraw4
  refine ⟨(hv_top (e.slabSize - 1) (Nat.sub_lt hv.hslab Nat.one_pos)).trans (congrArg (vals u₁)
      (by rw [hcnt0, Nat.add_one_mul, Nat.add_sub_assoc hv.hslab])),
    hfr4.trans (hfr3.trans (hfr2.trans hfr1)), hwf4, hq4_u, hq4_oth, hrep4, fun off wd hd => ?_⟩
  have hdir : off + wd ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off := hd.elim Or.inl
    fun h => h.elim (fun ⟨h1, _⟩ => Or.inr h1) fun h2 => Or.inr (hv.hdir_val.trans
      (le_trans (Nat.le_add_right _ _) h2))
  exact (hdis4 off wd hd).trans ((hdis3 off wd hdir).trans ((hdis2 off wd hdir).trans
    (hd1 off wd hd)))

/-- Uniform parameter-free `Realizes .exact` certificate for `demoteAndPopSlabGenProg`. -/
theorem realizes_demoteAndPopSlabGen :
    Realizes .exact demoteAndPopSlabGenProg WordEncoding.encode WordEncoding.encode
      DemoteAndPopSlabPre (fun _ _ => 0) := by
  realize [realizes_demoteSwapIfLtGen, realizes_readPoolSlotGen, realizes_writeDirFieldGen,
    realizes_demoteFeedLoop]
  all_goals
    rcases d with ⟨e, ⟨u₁, qPrev⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hptr, hrep, hu, hq_top, hcnt0⟩ := h
    obtain ⟨hsw_pre, hr1_eq, hsK, hs1_fr, hs2_fr, hfd_safe, hq_idx, hs_idx,
      hq_ptr, hsT_ptr⟩ := demoteAndPopSlab_setup hv hmem hfr hptr hrep hu hq_top hcnt0
    have hpow := rootPool_dirFields_lt_pow hv
    have hpc_w : e.poolCap < 2 ^ w := by
      have hk := rootPool_coord_fit hwords 6
      rwa [encRootPoolEnv_coord_6] at hk
    have htc_w : e.tableCap1 < 2 ^ w := by
      have hk := rootPool_coord_fit hwords 5
      rwa [encRootPoolEnv_coord_5] at hk
    have hK_w : e.slabSize < 2 ^ w :=
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hsK).trans_lt hpc_w
    have hV_w : V ≤ 2 ^ w := hv.hV_vb.trans (Nat.pow_le_pow_right Nat.two_pos hv.hval_w)
    have hslab := hv.hslab
    have h2_w : 2 < 2 ^ w := by
      have h1 : 1 ≤ e.numRoots := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hu)
      dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
        dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap] at hpow
      omega
    obtain ⟨hc_u, _, _, _⟩ := hrep.root_bounds u₁ hu
    have hq_tc : qPrev * e.slabSize ≤ e.tableCap1 := by stride_omega
    have hq_w : qPrev < 2 ^ w :=
      (Nat.le_mul_of_pos_right qPrev hv.hslab).trans_lt (hq_tc.trans_lt htc_w)
    have hsT_w : readDirField e s.mem dirSUsedIdx - 1 < 2 ^ w :=
      lt_trans ((Nat.lt_succ_self _).trans_le
        ((Nat.le_mul_of_pos_right _ hv.hslab).trans hsK)) hpc_w
    have hp_pc : (readDirField e s.mem dirSUsedIdx - 1) * e.slabSize + (e.slabSize - 1) <
        e.poolCap := by stride_omega
    have hrpost := (readPoolSlot_framedTriple hv (hs1_fr ▸ hfr) hp_pc).post
    dsimp only [ReadPoolSlotPre, WriteDirFieldPre, Fits, dirSlabCntIdx, dirSlabCntOff] at *
    simp only [clientResult_width w, clientState_width w] at *
    rw [hr1_eq] at *
    rw [hrpost.2, hrpost.1] at *
    first
    | exact hsw_pre
    | exact ⟨totalBits, V, hv, hs1_fr ▸ hfr, hp_pc⟩
    | exact ⟨totalBits, V, hv, hs1_fr ▸ hfr, hq_idx, hq_ptr⟩
    | exact ⟨totalBits, V, hv, hs2_fr ▸ hfr, hs_idx, hsT_ptr⟩
    | exact hfd_safe
    | omega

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
  if a = 0 then 2 + (2 <<< 10) + (1 <<< 15) + (1 <<< 45)
  else if a = 2 then (11 <<< 12) + (12 <<< 16) + (5 <<< 20) + (6 <<< 24)
  else if a = 12 then 77
  else 0

private theorem sampleDemote_rep :
    RootPoolRep 16 sampleDemoteEnv (fun _ => 4) sampleDemoteVals sampleDemoteMem := by
  have hd0 : readDirField sampleDemoteEnv sampleDemoteMem dirSUsedIdx = 2 := by decide
  have hd1 : readDirField sampleDemoteEnv sampleDemoteMem dirTUsedIdx = 0 := by decide
  have hd2 : readDirField sampleDemoteEnv sampleDemoteMem (dirSlabCntIdx 0) = 2 := by decide
  refine RootPoolRep.of_rawTail (lowBound := 4) (by decide) ?_
    (fun u hu => ?_) (fun u hu j hj => ?_) (fun sb hsb => ?_) ⟨by
      rw [hd1]
      decide,
    fun u o hao => by
      obtain rfl : u = 0 := Nat.lt_one_iff.mp hao.1
      rw [hd2] at hao
      dsimp only [sampleDemoteEnv] at hao
      omega,
    fun u o hao => by
      obtain rfl : u = 0 := Nat.lt_one_iff.mp hao.1
      rw [hd2] at hao
      dsimp only [sampleDemoteEnv] at hao
      omega,
    fun t ht => by
      rw [hd1] at ht
      exact absurd ht (Nat.not_lt_zero _)⟩
  · rw [hd0, hd1]
    decide
  · obtain rfl : u = 0 := Nat.lt_one_iff.mp hu
    rw [hd2]
    exact ⟨by decide, by decide, by decide, fun idx hidx => by
      rcases idx with _ | _ | _ | _ | _ <;> first | decide | omega⟩
  · obtain rfl : u = 0 := Nat.lt_one_iff.mp hu
    rw [hd2] at hj
    rcases j with _ | _ | _
    · exact ⟨by decide, by decide, by decide, fun off hoff => by
        dsimp only [sampleDemoteEnv] at hoff
        rcases off with _ | _ | _ <;> first | decide | omega⟩
    · exact ⟨by decide, by decide, by decide, fun off hoff => by
        dsimp only [sampleDemoteEnv] at hoff
        rcases off with _ | _ | _ <;> first | decide | omega⟩
    · omega
  · rw [hd0] at hsb
    rcases sb with _ | _ | _
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide⟩
    · omega

private example :
    ∃ (e : RootPoolEnv) (s1 : Memory.State),
      DemoteAndPopSlabPre 64 (e, (0, 1)) s1 ∧
      Memory.WellFormed 64 s1 ∧
      let r := (Memory.spec 64).clientResult s1 (demoteAndPopSlabGenProg (e, (0, 1)))
      let s2 := (Memory.spec 64).clientState s1 (demoteAndPopSlabGenProg (e, (0, 1)))
      r = 12 ∧ s2.mem ≠ s1.mem ∧ s2.mem 12 = 77 ∧
      readDirField e s2.mem (dirSlabCntIdx 0) = 1 ∧
      readDirField e s2.mem dirSUsedIdx = 1 ∧
      readDirField e s2.mem dirTUsedIdx = 1 ∧
      readPoolSlot e s2.mem 0 = 5 ∧ readPoolSlot e s2.mem 1 = 6 ∧
      readPoolSlot e s2.mem (poolSlotOf e s2.mem 0 2) = 11 := by
  let s1 : Memory.State := { mem := sampleDemoteMem, frontier := 10 }
  have hwf1 : Memory.WellFormed 64 s1 := ⟨by decide, fun a => by
    dsimp only [s1, sampleDemoteMem]
    split_ifs <;> decide⟩
  have hv0 : RootPoolEnvValid 64 156 16 sampleDemoteEnv :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  have hfr0 : sampleDemoteEnv.streamBase + packedWords 156 1 64 ≤ s1.frontier := by decide
  have hptr0 : RootPoolPtrBounds sampleDemoteEnv := ⟨by decide, by decide, by decide⟩
  have fDem := demoteAndPopSlab_framedTriple hv0 hwf1 hfr0 hptr0 sampleDemote_rep (u₁ := 0)
    (qPrev := 1) (by decide) (by decide) (by decide)
  obtain ⟨hr2, hfr2, _, hq2, _, hrep2, _⟩ := fDem.post
  have hst2 := hrep2.st_eq
  have hcnt_rw : sampleDemoteEnv.numRoots = 1 := rfl
  simp only [hcnt_rw, range_one, sum_singleton] at hst2
  update_simp at hst2
  let s2 := (Memory.spec 64).clientState s1 (demoteAndPopSlabGenProg (sampleDemoteEnv, (0, 1)))
  have hq2_gt0 : 0 < readDirField sampleDemoteEnv s2.mem (dirSlabCntIdx 0) := by
    rw [hq2]
    decide
  obtain ⟨hs_lt, _, _, hslab0⟩ := hrep2.slab_fwd 0 (by decide) 0 hq2_gt0
  have hsu2 : readDirField sampleDemoteEnv s2.mem dirSUsedIdx = 1 := by
    dsimp only [s2]
    have hss : sampleDemoteEnv.slabSize = 2 := rfl
    rw [hss] at hst2
    omega
  have htu2 : readDirField sampleDemoteEnv s2.mem dirTUsedIdx = 1 := by
    dsimp only [s2]
    have hss : sampleDemoteEnv.slabSize = 2 := rfl
    rw [hss] at hst2
    omega
  have hps0 : readDirField sampleDemoteEnv s2.mem (dirRootSlabIdx sampleDemoteEnv 0 0) = 0 := by
    rw [hsu2] at hs_lt
    exact Nat.lt_one_iff.mp hs_lt
  rw [hps0] at hslab0
  obtain ⟨_, hslot2, _⟩ := poolSlotOf_spec hrep2 (u₁ := 0) (idx := 2) (by decide) (by
    update_simp
    decide)
  refine ⟨sampleDemoteEnv, s1, ⟨156, 16, (fun _ => 4), sampleDemoteVals, hv0, hfr0, hptr0,
      sampleDemote_rep, by decide, by decide, rfl⟩, hwf1, hr2, fun hm => absurd
    ((congrArg (fun m => readDirField sampleDemoteEnv m (dirSlabCntIdx 0)) hm).symm.trans hq2)
    (by decide), (Memory.FramedTriple.mem_eq_of_frontier_eq fDem hfr2 12 (by decide)).trans rfl,
    hq2, hsu2, htu2, hslab0 0 (by decide), hslab0 1 (by decide), hslot2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end
