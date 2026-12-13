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
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# Shared Root Value Pool: Hysteresis Potentials, Init, and Amortized `O(1)` Push-Back

Completes the initialization and push-back side of the shared level-1 root value pool toward
`#5349` ([LiLiangYuZhou2024], Sections 5.2, 5.3, and 5.6, `arXiv:2310.20536v1`, stacked on
`RootPool.Promote`), leaving demotion and amortized pop-back to `RootPoolPop`:
* Zero-initial-value hysteresis potential `rootSlabPot` / `rootPoolPot` with single-step
  push/pop amortization inequalities (`rootSlabPot_push_no_promote`, `rootSlabPot_push_promote`,
  `rootSlabPot_pop_no_demote`, `rootSlabPot_pop_demote`, `rootSlabPot_le_count`).
* `O(N_1)` worst-case directory initialization `poolInitDirGenProg` (`cost ≤ 4 * e.numRoots + 8`),
  certified by `poolInitDir_framedTriple` (`Memory.FramedTriple`) and `realizes_poolInitDirGen`
  (`Realizes .exact`).
* Amortized `O(1)` push-back `poolPushBackGenProg` (`cost + 46 * pot' ≤ 46 * pot + 92`, worst-case
  `cost ≤ 46 * e.slabSize + 46`), appending directly when `t_b + 1 < 2 * K` and promoting via
  `promoteRootSlabGenProg` when `t_b + 1 = 2 * K`, certified by `poolPushBack_framedTriple` and
  `realizes_poolPushBackGen`.

## Main definitions

* `rootSlabPot`, `rootPoolPot`: zero-initial-value hysteresis potential for a single root and its
  sum across all `u₁ < e.numRoots`.
* `poolInitDirGenProg`, `PoolInitDirPre`: parameter-free (`¬ReadsWidth`) `O(N_1)` directory
  initializer and admissibility domain.
* `poolPushBackGenProg`, `PoolPushBackPre`: parameter-free (`¬ReadsWidth`) amortized `O(1)`
  push-back program and admissibility domain.

## Main results

* `rootSlabPot_push_no_promote`, `rootSlabPot_push_promote`, `rootSlabPot_pop_no_demote`,
  `rootSlabPot_pop_demote`, `rootSlabPot_le_count`: potential invariants.
* `RootPoolRep.preserveOldSlabs`, `RootPoolRep.preserveSlabs_of_tailOp`: representation
  preservation across old-slab directory and slot updates.
* `rootPoolPot_update_le`: single-root hysteresis potential lifting to `rootPoolPot`.
* `poolInitDir_framedTriple`, `realizes_poolInitDirGen`: `Memory.FramedTriple` and `Realizes .exact`
  certificates for `poolInitDirGenProg`.
* `poolPushBack_framedTriple`, `realizes_poolPushBackGen`: `Memory.FramedTriple` (including
  `cost + 46 * pot' ≤ 46 * pot + 92`) and `Realizes .exact` certificates for `poolPushBackGenProg`.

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

/-! ## Section 1: Hysteresis Potentials (`rootSlabPot`, `rootPoolPot`) -/

/-- Zero-initial-value hysteresis potential for a single root's slab/tail split:
* `rootSlabPot K 0 0 = 0`,
* drops from `K - 1` to `0` on `2 * K` promotion (`t = 2 * K - 1 ↦ q + 1, t' = K`),
* drops from `K` to `≤ 1` (`Δ ≥ K - 1`) on `t = 0, q ≥ 1` demotion+pop (`q ↦ q - 1, t' = K - 1`),
* increases by at most `1` on any non-promoting push or non-demoting pop. -/
@[expose] def rootSlabPot (K count q : ℕ) : ℕ :=
  if q = 0 then count - K
  else (K - (count - q * K)) + ((count - q * K) - K)

/-- Empty root has zero slab/tail potential. -/
@[simp] theorem rootSlabPot_zero (K : ℕ) : rootSlabPot K 0 0 = 0 := by
  dsimp only [rootSlabPot]
  simp only [↓reduceIte, Nat.zero_sub]

/-- Non-promoting push increases `rootSlabPot` by at most `1`. -/
theorem rootSlabPot_push_no_promote {K count q : ℕ} :
    rootSlabPot K (count + 1) q ≤ rootSlabPot K count q + 1 := by
  dsimp only [rootSlabPot]
  split_ifs <;> omega

/-- Promoting push (`t = 2 * K - 1 ↦ q + 1, t' = K`) releases `K - 1` potential units. -/
theorem rootSlabPot_push_promote {K count q : ℕ} (hK : 1 ≤ K) (ht : count - q * K = 2 * K - 1) :
    rootSlabPot K (count + 1) (q + 1) + (K - 1) = rootSlabPot K count q := by
  have hqK : q * K ≤ count := by omega
  have hcount_eq : count + 1 = (q + 1) * K + K := by
    rw [Nat.succ_mul]
    omega
  dsimp only [rootSlabPot]
  rw [ite_eq_right (Nat.succ_ne_zero q), hcount_eq, Nat.add_sub_cancel_left, Nat.sub_self,
    Nat.add_zero, zero_add]
  split_ifs with hq0
  · subst hq0
    omega
  · omega

/-- Non-demoting pop decreases `count` while increasing `rootSlabPot` by at most `1`. -/
theorem rootSlabPot_pop_no_demote {K count q : ℕ} :
    rootSlabPot K (count - 1) q ≤ rootSlabPot K count q + 1 := by
  dsimp only [rootSlabPot]
  split_ifs <;> omega

/-- Demoting pop (`q ≥ 1`, `t = 0`) releases at least `K - 1` potential units. -/
theorem rootSlabPot_pop_demote {K count q : ℕ} (hq1 : 1 ≤ q) (ht0 : count = q * K) :
    rootSlabPot K (count - 1) (q - 1) + (K - 1) ≤ rootSlabPot K count q := by
  rcases eq_or_lt_of_le hq1 with hq_eq | hq2
  · rw [← hq_eq] at ht0 ⊢
    rw [one_mul] at ht0
    rw [ht0]
    dsimp only [rootSlabPot]
    simp only [Nat.sub_self, one_mul, Nat.sub_zero, Nat.one_ne_zero, ↓reduceIte,
      Nat.sub_eq_zero_of_le (Nat.sub_le K 1), Nat.zero_sub, zero_add, add_zero]
    exact Nat.sub_le K 1
  · have hsub_eq : count - 1 - (q - 1) * K = K - 1 := by
      have hq_mul : q * K = (q - 1) * K + K := by
        conv_lhs => rw [← Nat.sub_add_cancel hq1, Nat.succ_mul]
      omega
    dsimp only [rootSlabPot]
    rw [hsub_eq, ht0, Nat.sub_self, Nat.sub_zero]
    split_ifs <;> omega

/-- Single-root potential never exceeds its live element count. -/
theorem rootSlabPot_le_count {K count q : ℕ} (hqK : q * K ≤ count) :
    rootSlabPot K count q ≤ count := by
  dsimp only [rootSlabPot]
  split_ifs with hq0
  · omega
  · have hK_le : K ≤ q * K := Nat.le_mul_of_pos_left K (Nat.pos_of_ne_zero hq0)
    omega

/-- Sum of `rootSlabPot` across all `u₁ < e.numRoots`. -/
@[expose] def rootPoolPot (e : RootPoolEnv) (counts : ℕ → ℕ) (mem : ℕ → ℕ) : ℕ :=
  ∑ u₁ ∈ range e.numRoots,
    rootSlabPot e.slabSize (counts u₁) (readDirField e mem (dirSlabCntIdx u₁))

/-- Zero counts and zero slab counts yield zero total root-pool potential. -/
@[simp] theorem rootPoolPot_zero (e : RootPoolEnv) (mem : ℕ → ℕ)
    (hq0 : ∀ u₁ < e.numRoots, readDirField e mem (dirSlabCntIdx u₁) = 0) :
    rootPoolPot e (fun _ => 0) mem = 0 := by
  dsimp only [rootPoolPot]
  refine Finset.sum_eq_zero fun u₁ hu₁ => ?_
  rw [hq0 u₁ (Finset.mem_range.mp hu₁), rootSlabPot_zero]

/-! ## Section 2: `O(N_1)` Directory Initialization (`poolInitDirGenProg`) -/

private def poolZeroDirStepGenProg : RootPoolEnv × ℕ → Memory.Prog Unit
  | (e, idx) => writeDirFieldGenProg (e, (idx, 0))

private def PoolZeroDirStepPre (w : ℕ) : RootPoolEnv × ℕ → Memory.State → Prop
  | (e, idx), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      idx < 2 + e.numRoots

private theorem poolZeroDirStep_cost (x : RootPoolEnv × ℕ) (t : Memory.State) :
    1 ≤ memoryCost (poolZeroDirStepGenProg x) t := by
  rcases x with ⟨e, idx⟩
  dsimp only [poolZeroDirStepGenProg]
  rw [memoryCost_writeDirFieldGenProg]
  omega

private theorem realizes_poolZeroDirStepGen :
    Realizes .exact poolZeroDirStepGenProg WordEncoding.encode WordEncoding.encode
      PoolZeroDirStepPre (fun _ _ => 0) := by
  realize [realizes_writeDirFieldGen]
  rcases d with ⟨e, idx⟩
  obtain ⟨totalBits, V, hv, hfr, hidx⟩ := h
  have hpow := rootPool_dirFields_lt_pow hv
  have hidx_df : idx < poolDirFields e := by
    dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
      dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap]
    omega
  exact ⟨totalBits, V, hv, hfr, hidx_df, Nat.two_pow_pos e.ptrBits⟩

private theorem poolInitDirLoop_framed {w totalBits V : ℕ} {e : RootPoolEnv}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    forRangeSafe poolZeroDirStepGenProg PoolZeroDirStepPre w e (2 + e.numRoots) s ∧
      Memory.FramedTriple w s (forRangeProg poolZeroDirStepGenProg e (2 + e.numRoots))
        (4 * (2 + e.numRoots))
        (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t =>
        t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        (∀ j < 2 + e.numRoots, readDirField e t.mem j = 0) ∧
        (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
          readBitsAt e.streamBase off width w t.mem =
            readBitsAt e.streamBase off width w s.mem) :=
  forRangeProg_framed (body := poolZeroDirStepGenProg) (bodySafe := PoolZeroDirStepPre)
    (env := e) (n := 2 + e.numRoots) (c := 4)
    (fun k t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (∀ j < k, readDirField e t.mem j = 0) ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem))
    ⟨rfl, hwf, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk t ⟨hfr_t, hwf_t, hz_k, hdis_k⟩ _ => by
      have hk_df : k < poolDirFields e := by
        dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
          dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap]
        omega
      refine ⟨⟨totalBits, V, hv, hfr_t ▸ hfr, hk⟩, ?_⟩
      dsimp only [poolZeroDirStepGenProg]
      refine ((writeDirField_framedTriple hv hwf_t (hfr_t ▸ hfr) hk_df
        (Nat.two_pow_pos e.ptrBits)).wellFormed hwf_t).mono le_rfl
        fun _ t' ⟨⟨hfr', hself, hoth, _, hdis'⟩, hwf'⟩ =>
          ⟨hfr'.trans hfr_t, hwf', fun j hj => (eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim
            (fun heq => heq ▸ hself) fun hlt => (hoth j (Nat.ne_of_lt hlt)).trans (hz_k j hlt),
            fun off width hd => (hdis' off width hd).trans (hdis_k off width hd)⟩)
    fun _ hi _ => hi

/-- Zero the `2 + e.numRoots` header fields (`dirSUsed`, `dirTUsed`, `dirSlabCnt[0 .. N_1 - 1]`)
of `RootPoolEnv` in `O(N_1)` worst-case steps, establishing `RootPoolRep` and `rootPoolPot = 0`. -/
def poolInitDirGenProg : RootPoolEnv → Memory.Prog Unit
  | e => forRangeProg poolZeroDirStepGenProg e (2 + e.numRoots)

/-- Admissibility domain for `poolInitDirGenProg`. -/
@[expose] def PoolInitDirPre (w : ℕ) : RootPoolEnv → Memory.State → Prop
  | e, s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `poolInitDirGenProg` (`cost ≤ 4 * e.numRoots + 8`),
establishing `RootPoolRep V e (fun _ => 0) (fun _ _ => 0)` and `rootPoolPot = 0`. -/
theorem poolInitDir_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (poolInitDirGenProg e) (4 * e.numRoots + 8)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      RootPoolRep V e (fun _ => 0) (fun _ _ => 0) t.mem ∧
      rootPoolPot e (fun _ => 0) t.mem = 0 ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  dsimp only [poolInitDirGenProg]
  rw [show 4 * e.numRoots + 8 = 4 * (2 + e.numRoots) from by omega]
  refine (poolInitDirLoop_framed hv hwf hfr).2.mono le_rfl fun _ t ⟨hfr_t, hwf_t, hz, hdis⟩ => ?_
  have hd0 : readDirField e t.mem dirSUsedIdx = 0 := hz 0 (by omega)
  have hd1 : readDirField e t.mem dirTUsedIdx = 0 := hz 1 (by omega)
  have hq0 : ∀ u < e.numRoots, readDirField e t.mem (dirSlabCntIdx u) = 0 := fun u hu =>
    hz (2 + u) (by omega)
  have hrep : RootPoolRep V e (fun _ => 0) (fun _ _ => 0) t.mem :=
    { sum_le := by simp only [sum_const_zero, Nat.zero_le]
      st_eq := by rw [hd0, hd1, Nat.zero_mul, Nat.add_zero, sum_const_zero]
      root_bounds := fun u hu => by
        rw [hq0 u hu, Nat.zero_mul, Nat.sub_zero]
        exact ⟨Nat.zero_le _, Nat.le_refl 0, Nat.mul_pos zero_lt_two hv.hslab,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩
      slab_fwd := fun u hu j hj => by
        rw [hq0 u hu] at hj
        exact absurd hj (Nat.not_lt_zero _)
      slab_bwd := fun sb hsb => by
        rw [hd0] at hsb
        exact absurd hsb (Nat.not_lt_zero _)
      tail_fwd := fun u hu _ hord => by
        rw [hq0 u hu, Nat.zero_mul, Nat.sub_zero] at hord
        exact absurd hord (Nat.not_lt_zero _)
      tail_bwd := fun t' ht' => by
        rw [hd1] at ht'
        exact absurd ht' (Nat.not_lt_zero _) }
  exact ⟨hfr_t, hwf_t, hrep, rootPoolPot_zero e t.mem hq0, hdis⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `poolInitDirGenProg`. -/
theorem realizes_poolInitDirGen :
    Realizes .exact poolInitDirGenProg WordEncoding.encode WordEncoding.encode
      PoolInitDirPre (fun _ _ => 0) := by
  have hlp : Realizes .exact (fun (env, n) => forRangeProg poolZeroDirStepGenProg env n)
      WordEncoding.encode WordEncoding.encode
      (fun w (env, n) s => forRangeSafe poolZeroDirStepGenProg PoolZeroDirStepPre w env n s)
      (fun _ _ => 0) :=
    realizes_forRangeProg realizes_poolZeroDirStepGen poolZeroDirStep_cost
  realize [hlp]
  all_goals
    obtain ⟨totalBits, V, hv, hfr⟩ := h
    have h2nr : 2 + d.numRoots < 2 ^ w := by
      have hle : 2 + d.numRoots ≤ poolDirFields d := by
        dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
          dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap]
        omega
      exact hle.trans_lt (rootPool_dirFields_lt_pow hv)
    first
    | exact h2nr
    | exact (poolInitDirLoop_framed hv hmem hfr).1

/-! ## Section 3: Amortized `O(1)` Push-Back (`poolPushBackGenProg`) -/

/-- Append `val < V` at logical index `count_b = counts u₁` of root `u₁` in the shared root value
pool, promoting `K` tail entries into a full slab whenever `t_b + 1 = 2 * K`. -/
def poolPushBackGenProg : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (e, (u₁, (count_b, val))) => do
    let q_b ← readDirFieldGenProg (e, 2 + u₁)
    let t_b ← pure (count_b - q_b * e.slabSize)
    poolRawTailInsertGenProg (e, (u₁, (t_b, val)))
    if t_b + 1 = 2 * e.slabSize then
      promoteRootSlabGenProg (e, (u₁, q_b))
    else
      pure ()

/-- Admissibility domain for `poolPushBackGenProg` on root `u₁` with `count_b = counts u₁`. -/
@[expose] def PoolPushBackPre (w : ℕ) : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (e, (u₁, (count_b, val))), s =>
    ∃ totalBits V counts vals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      RootPoolRep V e counts vals s.mem ∧
      u₁ < e.numRoots ∧
      count_b = counts u₁ ∧
      count_b + 1 ≤ e.tableCap1 ∧
      (∑ u ∈ range e.numRoots, counts u) + 1 ≤ e.poolCap ∧
      val < V

private theorem dirSUsed_lt_rtOff (e : RootPoolEnv) :
    dirSUsedIdx ≠ dirTUsedIdx ∧ dirSUsedIdx < dirRootTailPosOff e := by
  dsimp only [dirSUsedIdx, dirTUsedIdx, dirRootTailPosOff, dirSlabOwnerOrdOff,
    dirSlabOwnerRootOff, dirRootSlabOff]
  omega

private theorem poolPushBack_insert_raw_eq {V u₁ count_b val q_b t_b : ℕ}
    {e : RootPoolEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀)
    (hu : u₁ < e.numRoots) (hcnt_eq : count_b = counts u₁)
    (hq_def : q_b = readDirField e mem₀ (dirSlabCntIdx u₁))
    (ht_def : t_b = count_b - q_b * e.slabSize)
    (hs_eq : readDirField e mem₁ dirSUsedIdx = readDirField e mem₀ dirSUsedIdx)
    (hprom : t_b + 1 = 2 * e.slabSize)
    (hraw1 : PoolRawTailRep V e (readDirField e mem₀ dirSUsedIdx * e.slabSize)
      (fun u o => (u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) *
        e.slabSize) ∨ (u = u₁ ∧ o = t_b))
      (Function.update (fun u o => vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize
        + o)) u₁ (Function.update (fun o => vals u₁ (q_b * e.slabSize + o)) t_b val)) mem₁) :
    let vals' := Function.update vals u₁ (Function.update (vals u₁) count_b val)
    PoolRawTailRep V e (readDirField e mem₁ dirSUsedIdx * e.slabSize)
      (fun u o => if u = u₁ then o < 2 * e.slabSize else
        u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize)
      (fun u o => if u = u₁ then vals' u₁ (q_b * e.slabSize + o)
        else vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₁ := by
  intro vals'
  obtain ⟨_, hqK_u, _, _⟩ := hrep.root_bounds u₁ hu
  have hqK0 : q_b * e.slabSize ≤ count_b := hq_def ▸ hcnt_eq ▸ hqK_u
  rw [hs_eq]
  have hact_eq : (fun u o => (u < e.numRoots ∧
        o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize) ∨ (u = u₁ ∧ o = t_b)) =
      fun u o => if u = u₁ then o < 2 * e.slabSize else
        u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize := by
    ext u o
    by_cases hu_eq : u = u₁
    · subst u
      rw [ite_eq_left rfl, ht_def, ← hq_def, ← hcnt_eq]
      exact ⟨fun h => h.elim (fun h' => by omega) (fun ⟨_, heq⟩ => by omega),
        fun h => (Nat.lt_or_eq_of_le (by omega : o ≤ t_b)).elim
          (fun hlt => Or.inl ⟨hu, ht_def ▸ hlt⟩) (fun heq => Or.inr ⟨rfl, ht_def ▸ heq⟩)⟩
    · rw [ite_eq_right hu_eq]
      exact ⟨fun h => h.elim id fun h' => absurd h'.1 hu_eq, Or.inl⟩
  have hval_eq : Function.update (fun u o => vals u (readDirField e mem₀ (dirSlabCntIdx u) *
        e.slabSize + o)) u₁ (Function.update (fun o => vals u₁ (q_b * e.slabSize + o)) t_b val) =
      fun u o => if u = u₁ then vals' u₁ (q_b * e.slabSize + o)
        else vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o) := by
    ext u o
    by_cases hu_eq : u = u₁
    · subst u
      dsimp only [vals']
      rw [ite_eq_left rfl, Function.update_self, Function.update_self]
      by_cases ho_eq : o = t_b
      · subst o
        have hsum_c : q_b * e.slabSize + t_b = count_b := by omega
        update_simp [hsum_c]
      · have hne_c : q_b * e.slabSize + o ≠ count_b := by omega
        update_simp [ho_eq, hne_c]
    · dsimp only [vals']
      rw [ite_eq_right hu_eq, Function.update_of_ne hu_eq]
  rw [← hact_eq, ← hval_eq]
  exact hraw1

private theorem poolPushBack_insert_stage {w totalBits V u₁ count_b val : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hcnt_eq : count_b = counts u₁) (hcap_root : count_b + 1 ≤ e.tableCap1)
    (hcap_pool : (∑ u ∈ range e.numRoots, counts u) + 1 ≤ e.poolCap) (hval : val < V) :
    let q_b := readDirField e s.mem (dirSlabCntIdx u₁)
    let t_b := count_b - q_b * e.slabSize
    let s1 := (Memory.spec w).clientState s (poolRawTailInsertGenProg (e, (u₁, (t_b, val))))
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    PoolRawTailInsertPre w (e, (u₁, (t_b, val))) s ∧
    Memory.FramedTriple w s (poolRawTailInsertGenProg (e, (u₁, (t_b, val)))) 22 S
      (fun () t =>
        t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        PoolRawTailRep V e (readDirField e s.mem dirSUsedIdx * e.slabSize)
          (fun u o => (u < e.numRoots ∧ o < counts u - readDirField e s.mem (dirSlabCntIdx u) *
            e.slabSize) ∨ (u = u₁ ∧ o = t_b))
          (Function.update (fun u o => vals u (readDirField e s.mem (dirSlabCntIdx u) * e.slabSize
            + o)) u₁ (Function.update (fun o => vals u₁ (q_b * e.slabSize + o)) t_b val))
          t.mem ∧
        readDirField e t.mem dirTUsedIdx = readDirField e s.mem dirTUsedIdx + 1 ∧
        (∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
          readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
        (∀ p < readDirField e s.mem dirSUsedIdx * e.slabSize,
          readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
        (∀ off width,
          (off + width ≤ e.dirBitOff ∨
            (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
            e.valPoolBitOff + poolValBits e ≤ off) →
          readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem)) ∧
    (t_b + 1 = 2 * e.slabSize → PromoteRootSlabPre w (e, (u₁, q_b)) s1) := by
  intro q_b t_b s1 S
  have hraw0 : PoolRawTailRep V e (readDirField e s.mem dirSUsedIdx * e.slabSize + 1)
      (fun u o => u < e.numRoots ∧ o < counts u - readDirField e s.mem (dirSlabCntIdx u) *
        e.slabSize)
      (fun u o => vals u (readDirField e s.mem (dirSlabCntIdx u) * e.slabSize + o)) s.mem :=
    hrep.toPoolRawTailRep hcap_pool
  obtain ⟨_, hqK_u, htb_lt, _⟩ := hrep.root_bounds u₁ hu
  have htb_lt' : t_b < 2 * e.slabSize := by
    dsimp only [t_b, q_b]
    rw [hcnt_eq]
    exact htb_lt
  have hnot_act : ¬(u₁ < e.numRoots ∧ t_b < counts u₁ - readDirField e s.mem (dirSlabCntIdx u₁) *
      e.slabSize) := by
    dsimp only [t_b, q_b]
    rw [hcnt_eq]
    omega
  have hins := (poolRawTailInsert_framedTriple (lowBound := readDirField e s.mem dirSUsedIdx *
    e.slabSize) hv hwf hfr hptr.tailDir_le hraw0 hu htb_lt' hval hnot_act).wellFormed hwf
  have ht_cap : readDirField e s.mem dirTUsedIdx < e.poolCap := by
    have := hraw0.low_le
    omega
  refine ⟨⟨totalBits, V, hv, hfr, hptr.tailDir_le, hu, htb_lt', hval, ht_cap,
      hraw0.tUsed_lt⟩,
    hins.mono le_rfl fun _ t ⟨⟨hfr1, hraw1, htu1, hd1, hp1, hdis1⟩, hwf1⟩ =>
      ⟨hfr1, hwf1, hraw1, htu1, hd1, hp1, hdis1⟩, fun hprom => ?_⟩
  obtain ⟨⟨hfr1, hraw1, _, hd1, _, _⟩, _⟩ := hins.post
  have hsu := dirSUsed_lt_rtOff e
  have hs_eq : readDirField e s1.mem dirSUsedIdx = readDirField e s.mem dirSUsedIdx :=
    hd1 dirSUsedIdx hsu.2 hsu.1
  have hqK1 : (q_b + 1) * e.slabSize ≤ e.tableCap1 := by
    have : q_b * e.slabSize ≤ count_b := hcnt_eq ▸ hqK_u
    stride_omega
  exact ⟨totalBits, V, _, _, _, hv, hfr1 ▸ hfr, hptr, hqK1,
    poolPushBack_insert_raw_eq hrep hu hcnt_eq rfl rfl hs_eq hprom hraw1⟩

private theorem maxRootSlabs_lt_of_mul_le {e : RootPoolEnv} (hs : 1 ≤ e.slabSize) {j : ℕ}
    (h : (j + 1) * e.slabSize ≤ e.tableCap1) : j < maxRootSlabs e := by
  dsimp only [maxRootSlabs]
  rw [max_eq_left hs]
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hs).mpr (by stride_omega))

private theorem slabIdx_lt_rtOff {e : RootPoolEnv} (hs : 1 ≤ e.slabSize)
    {sNew s : ℕ} (hs_lt : s < sNew) (hst : sNew * e.slabSize ≤ e.poolCap) :
    dirSlabOwnerRootIdx e s < dirSlabOwnerOrdOff e ∧
      dirSlabOwnerRootIdx e s < dirRootTailPosOff e ∧
      dirSlabOwnerOrdIdx e s < dirRootTailPosOff e ∧
      dirTUsedIdx < dirSlabOwnerRootIdx e s ∧
      dirTUsedIdx < dirSlabOwnerOrdIdx e s := by
  have hmps : s < maxPoolSlabs e := by
    dsimp only [maxPoolSlabs]
    rw [max_eq_left hs]
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hs).mpr (by stride_omega))
  dsimp only [dirSlabOwnerRootIdx, dirSlabOwnerOrdIdx, dirRootTailPosOff, dirSlabOwnerOrdOff,
    dirTUsedIdx, dirSlabOwnerRootOff, dirRootSlabOff]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem dir_rootSlabIdx_bounds {e : RootPoolEnv} (hs : 1 ≤ e.slabSize)
    {u j : ℕ} (hu : u < e.numRoots) (hj : (j + 1) * e.slabSize ≤ e.tableCap1) :
    dirRootSlabIdx e u j < dirSlabOwnerRootOff e ∧
      dirRootSlabIdx e u j < dirRootTailPosOff e ∧
      dirTUsedIdx < dirRootSlabIdx e u j := by
  have hjm := maxRootSlabs_lt_of_mul_le hs hj
  dsimp only [dirRootSlabIdx, dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff,
    dirTUsedIdx, dirRootSlabOff]
  exact ⟨by stride_omega, by stride_omega, by omega⟩

/-- Preserve old-slab directory and slot invariants `< sNew` across pool updates that leave
existing slab descriptors, owner headers, and lower pool slots unchanged. -/
theorem RootPoolRep.preserveOldSlabs {V sNew : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ} {mem₀ mem' : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀)
    (hs_def : sNew = readDirField e mem₀ dirSUsedIdx)
    (hq_lt : ∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      j < readDirField e mem' (dirSlabCntIdx u))
    (hs_le : sNew ≤ readDirField e mem' dirSUsedIdx)
    (hd_rs : ∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      readDirField e mem' (dirRootSlabIdx e u j) = readDirField e mem₀ (dirRootSlabIdx e u j))
    (hd_sr : ∀ s < sNew,
      readDirField e mem' (dirSlabOwnerRootIdx e s) =
        readDirField e mem₀ (dirSlabOwnerRootIdx e s))
    (hd_so : ∀ s < sNew,
      readDirField e mem' (dirSlabOwnerOrdIdx e s) =
        readDirField e mem₀ (dirSlabOwnerOrdIdx e s))
    (hp_low : ∀ p < sNew * e.slabSize, readPoolSlot e mem' p = readPoolSlot e mem₀ p)
    (hvals : ∀ u < e.numRoots, ∀ idx < readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize,
      vals' u idx = vals u idx) :
    (∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      let s := readDirField e mem' (dirRootSlabIdx e u j)
      s < readDirField e mem' dirSUsedIdx ∧
      readDirField e mem' (dirSlabOwnerRootIdx e s) = u ∧
      readDirField e mem' (dirSlabOwnerOrdIdx e s) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem' (s * e.slabSize + off) = vals' u (j * e.slabSize + off)) ∧
    (∀ s < sNew,
      let u := readDirField e mem' (dirSlabOwnerRootIdx e s)
      let j := readDirField e mem' (dirSlabOwnerOrdIdx e s)
      u < e.numRoots ∧ j < readDirField e mem' (dirSlabCntIdx u) ∧
      readDirField e mem' (dirRootSlabIdx e u j) = s) := by
  refine ⟨fun u hu j hj => ?_, fun s hs => ?_⟩
  · obtain ⟨hs_lt, hsr_eq, hso_eq, hp_eq⟩ := hrep.slab_fwd u hu j hj
    have hs_lt' : readDirField e mem₀ (dirRootSlabIdx e u j) < sNew := hs_def ▸ hs_lt
    dsimp only
    rw [hd_rs u hu j hj, hd_sr _ hs_lt', hd_so _ hs_lt', hsr_eq, hso_eq]
    refine ⟨hs_lt'.trans_le hs_le, rfl, rfl, fun off hoff => ?_⟩
    have hp_lt : readDirField e mem₀ (dirRootSlabIdx e u j) * e.slabSize + off <
        sNew * e.slabSize := by
      stride_omega
    have hidx_lt : j * e.slabSize + off < readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize := by
      stride_omega
    rw [hp_low _ hp_lt, hp_eq off hoff, hvals u hu _ hidx_lt]
  · obtain ⟨hu_b, hj_b, hr_b⟩ := hrep.slab_bwd s (hs_def ▸ hs)
    dsimp only
    rw [hd_sr s hs, hd_so s hs]
    exact ⟨hu_b, hq_lt _ hu_b _ hj_b, (hd_rs _ hu_b _ hj_b).trans hr_b⟩

/-- Preserve `dirSUsedIdx`, per-root `dirSlabCntIdx`, and slab invariants across a tail-only
update leaving directory fields `< dirRootTailPosOff e` (except `dirTUsedIdx`) and pool slots
`< readDirField e mem₀ dirSUsedIdx * e.slabSize` unchanged. -/
theorem RootPoolRep.preserveSlabs_of_tailOp {V : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀)
    (hd1_oth : ∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
      readDirField e mem₁ fidx = readDirField e mem₀ fidx)
    (hp1_low : ∀ p < readDirField e mem₀ dirSUsedIdx * e.slabSize,
      readPoolSlot e mem₁ p = readPoolSlot e mem₀ p)
    (hvals : ∀ u < e.numRoots, ∀ idx < readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize,
      vals' u idx = vals u idx) :
    readDirField e mem₁ dirSUsedIdx = readDirField e mem₀ dirSUsedIdx ∧
    (∀ u < e.numRoots,
      readDirField e mem₁ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u)) ∧
    (∀ u < e.numRoots, ∀ j < readDirField e mem₁ (dirSlabCntIdx u),
      let s := readDirField e mem₁ (dirRootSlabIdx e u j)
      s < readDirField e mem₁ dirSUsedIdx ∧
      readDirField e mem₁ (dirSlabOwnerRootIdx e s) = u ∧
      readDirField e mem₁ (dirSlabOwnerOrdIdx e s) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem₁ (s * e.slabSize + off) = vals' u (j * e.slabSize + off)) ∧
    (∀ sb < readDirField e mem₁ dirSUsedIdx,
      let u := readDirField e mem₁ (dirSlabOwnerRootIdx e sb)
      let j := readDirField e mem₁ (dirSlabOwnerOrdIdx e sb)
      u < e.numRoots ∧ j < readDirField e mem₁ (dirSlabCntIdx u) ∧
      readDirField e mem₁ (dirRootSlabIdx e u j) = sb) := by
  have hsu1 : readDirField e mem₁ dirSUsedIdx = readDirField e mem₀ dirSUsedIdx :=
    hd1_oth dirSUsedIdx (dirSUsed_lt_rtOff e).2 (dirSUsed_lt_rtOff e).1
  have hd1_q : ∀ u < e.numRoots,
      readDirField e mem₁ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u) :=
    fun u hu_lt => hd1_oth _ (dir_slabCnt_lt_rtOff hu_lt).2 (dir_slabCnt_lt_rtOff hu_lt).1
  by_cases hslab : 1 ≤ e.slabSize
  · have hslab_le : readDirField e mem₀ dirSUsedIdx * e.slabSize ≤ e.poolCap := Nat.le_trans
      (Nat.le_add_right _ (readDirField e mem₀ dirTUsedIdx)) (hrep.st_eq.symm ▸ hrep.sum_le)
    have h_slabs := hrep.preserveOldSlabs (vals' := vals') rfl
      (fun u hu_lt j hj => hd1_q u hu_lt ▸ hj) hsu1.symm.le
      (fun u hu_lt j hj =>
        let ⟨hcap_u, hq_le, _, _⟩ := hrep.root_bounds u hu_lt
        let ⟨_, hrt, htu⟩ := dir_rootSlabIdx_bounds hslab hu_lt (j := j) (by stride_omega)
        hd1_oth _ hrt htu.ne')
      (fun s hs =>
        let ⟨_, hrt, _, htu, _⟩ := slabIdx_lt_rtOff hslab hs hslab_le
        hd1_oth _ hrt htu.ne')
      (fun s hs =>
        let ⟨_, _, hrt, _, htu⟩ := slabIdx_lt_rtOff hslab hs hslab_le
        hd1_oth _ hrt htu.ne')
      hp1_low hvals
    exact ⟨hsu1, hd1_q, fun u hu_lt j hj =>
      (hd1_q u hu_lt ▸ h_slabs.1 u hu_lt j) (hd1_q u hu_lt ▸ hj),
      fun sb hsb => h_slabs.2 sb (hsu1 ▸ hsb)⟩
  · have hcontra : ∀ u < e.numRoots, False := fun u hu => by
      have htb := (hrep.root_bounds u hu).2.2.1
      rw [Nat.eq_zero_of_not_pos hslab, Nat.mul_zero] at htb
      exact Nat.not_lt_zero _ htb
    exact ⟨hsu1, hd1_q, fun u hu_lt _ _ => (hcontra u hu_lt).elim,
      fun sb hsb => (hcontra _ (hrep.slab_bwd sb (hsu1 ▸ hsb)).1).elim⟩

private theorem push_vals_eq_old {u₁ count_b val : ℕ} {vals : ℕ → ℕ → ℕ}
    {u idx : ℕ} (hidx : u = u₁ → idx < count_b) :
    Function.update vals u₁ (Function.update (vals u₁) count_b val) u idx = vals u idx := by
  by_cases hu_eq : u = u₁
  · subst u
    rw [Function.update_self, Function.update_of_ne (Nat.ne_of_lt (hidx rfl))]
  · rw [Function.update_of_ne hu_eq]

private theorem rootPoolRep_push_of_slabs {V u₁ count_b val lowBound : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem' : ℕ → ℕ}
    {active' : ℕ → ℕ → Prop} {tVals' : ℕ → ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀)
    (hu : u₁ < e.numRoots) (hcnt_eq : count_b = counts u₁) (hval : val < V)
    (hcap_root : count_b + 1 ≤ e.tableCap1)
    (hcap_pool : (∑ u ∈ range e.numRoots, counts u) + 1 ≤ e.poolCap)
    (hst_eq : readDirField e mem' dirSUsedIdx * e.slabSize + readDirField e mem' dirTUsedIdx =
      (∑ u ∈ range e.numRoots, counts u) + 1)
    (hq_other : ∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem' (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u))
    (hq_u1 : readDirField e mem' (dirSlabCntIdx u₁) * e.slabSize ≤ count_b + 1 ∧
      count_b + 1 - readDirField e mem' (dirSlabCntIdx u₁) * e.slabSize < 2 * e.slabSize)
    (hslab_f : ∀ u < e.numRoots, ∀ j < readDirField e mem' (dirSlabCntIdx u),
      let s := readDirField e mem' (dirRootSlabIdx e u j)
      s < readDirField e mem' dirSUsedIdx ∧
      readDirField e mem' (dirSlabOwnerRootIdx e s) = u ∧
      readDirField e mem' (dirSlabOwnerOrdIdx e s) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem' (s * e.slabSize + off) =
          Function.update vals u₁ (Function.update (vals u₁) count_b val) u
            (j * e.slabSize + off))
    (hslab_b : ∀ s < readDirField e mem' dirSUsedIdx,
      let u := readDirField e mem' (dirSlabOwnerRootIdx e s)
      let j := readDirField e mem' (dirSlabOwnerOrdIdx e s)
      u < e.numRoots ∧ j < readDirField e mem' (dirSlabCntIdx u) ∧
      readDirField e mem' (dirRootSlabIdx e u j) = s)
    (hraw : PoolRawTailRep V e lowBound active' tVals' mem')
    (hact_iff : ∀ u o,
      (u < e.numRoots ∧
        o < Function.update counts u₁ (count_b + 1) u -
          readDirField e mem' (dirSlabCntIdx u) * e.slabSize) ↔ active' u o)
    (hval_eq : ∀ u o, active' u o →
      tVals' u o = Function.update vals u₁ (Function.update (vals u₁) count_b val) u
        (readDirField e mem' (dirSlabCntIdx u) * e.slabSize + o)) :
    RootPoolRep V e (Function.update counts u₁ (count_b + 1))
      (Function.update vals u₁ (Function.update (vals u₁) count_b val)) mem' := by
  let vals' := Function.update vals u₁ (Function.update (vals u₁) count_b val)
  have hsum_upd :
      (∑ u ∈ range e.numRoots, Function.update counts u₁ (count_b + 1) u) =
        (∑ u ∈ range e.numRoots, counts u) + 1 := by
    have hadd := Finset.sum_apply_update_add_of_mem (mem_range.mpr hu) (fun _ c => c) counts
      (count_b + 1)
    omega
  refine RootPoolRep.of_rawTail (lowBound := lowBound) (by omega) (by omega) (fun u hu_lt => ?_)
    hslab_f hslab_b (hraw.relabel le_rfl (fun u o => (hact_iff u o).symm) fun u o hao =>
      hval_eq u o ((hact_iff u o).mp hao))
  · by_cases hu_eq : u = u₁
    · subst u
      update_simp
      obtain ⟨_, _, _, hval_old⟩ := hrep.root_bounds u₁ hu_lt
      refine ⟨hcap_root, hq_u1.1, hq_u1.2, fun idx hi => ?_⟩
      rw [Function.update_self]
      by_cases hi_eq : idx = count_b
      · subst idx
        update_simp
        exact hval
      · update_simp [hi_eq]
        exact hval_old idx (by omega)
    · rw [Function.update_of_ne hu_eq, hq_other u hu_lt hu_eq, Function.update_of_ne hu_eq]
      exact hrep.root_bounds u hu_lt

private theorem rootPoolRep_of_tailInsert {V u₁ count_b val sNew : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀) (hcnt_eq : count_b = counts u₁)
    (hcap_root : count_b + 1 ≤ e.tableCap1) (hs_def : sNew = readDirField e mem₀ dirSUsedIdx)
    (hnoprom : count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize + 1 ≠ 2 * e.slabSize)
    (htu1 : readDirField e mem₁ dirTUsedIdx = readDirField e mem₀ dirTUsedIdx + 1)
    (hd1_oth : ∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
      readDirField e mem₁ fidx = readDirField e mem₀ fidx)
    (hp1_low : ∀ p < sNew * e.slabSize, readPoolSlot e mem₁ p = readPoolSlot e mem₀ p)
    (hraw1 : PoolRawTailRep V e (sNew * e.slabSize)
      (fun u o => (u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) *
        e.slabSize) ∨ (u = u₁ ∧ o = count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize))
      (Function.update (fun u o => vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o))
        u₁ (Function.update (fun o => vals u₁ (readDirField e mem₀ (dirSlabCntIdx u₁) *
          e.slabSize + o)) (count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize) val))
      mem₁) :
    let counts' := Function.update counts u₁ (count_b + 1)
    let vals' := Function.update vals u₁ (Function.update (vals u₁) count_b val)
    RootPoolRep V e counts' vals' mem₁ := by
  intro counts' vals'
  obtain ⟨hu, _, hval⟩ := hraw1.active_bounds u₁ _ (Or.inr ⟨rfl, rfl⟩)
  rw [Function.update_self, Function.update_self] at hval
  obtain ⟨_, hqK_u, htb_u, _⟩ := hrep.root_bounds u₁ hu
  obtain ⟨hs1_su', hd1_q, hslab_f, hslab_b⟩ := hrep.preserveSlabs_of_tailOp (vals' := vals')
    hd1_oth (hs_def ▸ hp1_low) fun u _ idx hi => push_vals_eq_old fun heq => by
      subst u
      omega
  have hs1_su : readDirField e mem₁ dirSUsedIdx = sNew := hs_def ▸ hs1_su'
  have hst_eq : readDirField e mem₁ dirSUsedIdx * e.slabSize + readDirField e mem₁ dirTUsedIdx =
      (∑ u ∈ range e.numRoots, counts u) + 1 := by
    rw [hs1_su, htu1, hs_def, ← hrep.st_eq]
    omega
  have hlow1 := hraw1.low_le
  rw [← hs1_su] at hlow1
  refine rootPoolRep_push_of_slabs hrep hu hcnt_eq hval hcap_root (by omega) hst_eq
    (fun u hu_lt _ => hd1_q u hu_lt) (hd1_q u₁ hu ▸ ⟨by omega, by omega⟩)
    hslab_f hslab_b hraw1 (fun u o => ?_) (fun u o hao => ?_)
  · by_cases hu_eq : u = u₁
    · subst u
      update_simp
      rw [hd1_q u₁ hu]
      exact ⟨fun ⟨_, hlt⟩ => (Nat.lt_or_eq_of_le (by omega : o ≤ _)).elim
          (fun h => Or.inl ⟨hu, hcnt_eq ▸ h⟩) (fun h => Or.inr ⟨rfl, h⟩),
        by rintro (⟨_, _⟩ | ⟨_, rfl⟩) <;> exact ⟨hu, by omega⟩⟩
    · update_simp [hu_eq]
      exact ⟨fun h => Or.inl ⟨h.1, (hd1_q _ h.1).symm ▸ h.2⟩,
        by rintro (h | h) <;> [exact ⟨h.1, (hd1_q _ h.1) ▸ h.2⟩; exact absurd h.1 hu_eq]⟩
  · by_cases hu_eq : u = u₁
    · subst u
      rw [Function.update_self, Function.update_self, hd1_q u₁ hu]
      by_cases ho_eq : o = count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize
      · have hsum_c : readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize + o = count_b := by omega
        update_simp [ho_eq, hsum_c]
      · have hne_c : readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize + o ≠ count_b := by omega
        update_simp [ho_eq, hne_c]
    · have hu' : u < e.numRoots := hao.elim (fun h => h.1) (fun h => absurd h.1 hu_eq)
      rw [Function.update_of_ne hu_eq, Function.update_of_ne hu_eq, hd1_q u hu']

private theorem promote_old_dir_eq {V u₁ q_b sNew : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ mem₂ : ℕ → ℕ}
    (hv_hslab : 1 ≤ e.slabSize) (hrep : RootPoolRep V e counts vals mem₀)
    (hu : u₁ < e.numRoots) (hq_def : q_b = readDirField e mem₀ (dirSlabCntIdx u₁))
    (hs_def : sNew = readDirField e mem₀ dirSUsedIdx)
    (hqK1 : (q_b + 1) * e.slabSize ≤ e.tableCap1)
    (hd1_oth : ∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
      readDirField e mem₁ fidx = readDirField e mem₀ fidx)
    (hd2_oth : ∀ fidx, fidx ≠ dirSUsedIdx → fidx ≠ dirTUsedIdx → fidx ≠ dirSlabCntIdx u₁ →
      fidx ≠ dirRootSlabIdx e u₁ q_b → fidx ≠ dirSlabOwnerRootIdx e sNew →
      fidx ≠ dirSlabOwnerOrdIdx e sNew → fidx < dirRootTailPosOff e →
      readDirField e mem₂ fidx = readDirField e mem₁ fidx) :
    (∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem₂ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u)) ∧
    (∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      readDirField e mem₂ (dirRootSlabIdx e u j) = readDirField e mem₀ (dirRootSlabIdx e u j)) ∧
    (∀ s < sNew,
      readDirField e mem₂ (dirSlabOwnerRootIdx e s) =
        readDirField e mem₀ (dirSlabOwnerRootIdx e s)) ∧
    (∀ s < sNew,
      readDirField e mem₂ (dirSlabOwnerOrdIdx e s) =
        readDirField e mem₀ (dirSlabOwnerOrdIdx e s)) := by
  have hslab_le : sNew * e.slabSize ≤ e.poolCap :=
    hs_def ▸ Nat.le_trans (Nat.le_add_right _ (readDirField e mem₀ dirTUsedIdx))
      (hrep.st_eq.symm ▸ hrep.sum_le)
  have hsNew_lt : dirSlabOwnerRootIdx e sNew < dirSlabOwnerOrdOff e := by
    have hmps : sNew < maxPoolSlabs e := by
      dsimp only [maxPoolSlabs]
      rw [max_eq_left hv_hslab]
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hv_hslab).mpr hslab_le)
    dsimp only [dirSlabOwnerRootIdx, dirSlabOwnerOrdOff]
    omega
  have hrslab_new := dir_rootSlabIdx_bounds hv_hslab hu hqK1
  have hmps : 1 ≤ maxPoolSlabs e := Nat.le_add_left 1 _
  have hd_u : ∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem₂ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u) := by
    intro u hu_lt hne
    have hlt := (dir_slabCnt_lt_rtOff hu_lt).2
    refine (hd2_oth _ ?_ ?_ ?_ ?_ ?_ ?_ hlt).trans (hd1_oth _ hlt ?_) <;>
      dsimp only [dirSlabCntIdx, dirSlabCntOff, dirSUsedIdx, dirTUsedIdx, dirRootSlabIdx,
        dirRootSlabOff, dirSlabOwnerRootIdx, dirSlabOwnerRootOff, dirSlabOwnerOrdIdx,
        dirSlabOwnerOrdOff] at hrslab_new hsNew_lt ⊢ <;> omega
  refine ⟨hd_u, fun u hu_lt j hj => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨hcap_u, hq_le, _, _⟩ := hrep.root_bounds u hu_lt
    have hmul : (j + 1) * e.slabSize ≤ e.tableCap1 := by stride_omega
    obtain ⟨hlt_sor, hlt_rt, htu_lt⟩ := dir_rootSlabIdx_bounds hv_hslab hu_lt hmul
    have hne_rs : dirRootSlabIdx e u j ≠ dirRootSlabIdx e u₁ q_b := by
      have hm1 := maxRootSlabs_lt_of_mul_le hv_hslab hmul
      have hm2 := maxRootSlabs_lt_of_mul_le hv_hslab hqK1
      dsimp only [dirRootSlabIdx]
      rcases eq_or_ne u u₁ with rfl | hne_u
      · omega
      · stride_omega
    refine (hd2_oth _ ?_ ?_ ?_ hne_rs ?_ ?_ hlt_rt).trans (hd1_oth _ hlt_rt ?_) <;>
      dsimp only [dirSUsedIdx, dirTUsedIdx, dirSlabCntIdx, dirSlabCntOff, dirRootSlabIdx,
        dirRootSlabOff, dirSlabOwnerRootIdx, dirSlabOwnerRootOff, dirSlabOwnerOrdIdx,
        dirSlabOwnerOrdOff] at hrslab_new hsNew_lt hlt_sor htu_lt ⊢ <;> omega
  · obtain ⟨hsr_soo, hlt, _, htu_sr, _⟩ := slabIdx_lt_rtOff hv_hslab hs hslab_le
    refine (hd2_oth _ ?_ ?_ ?_ ?_ ?_ ?_ hlt).trans (hd1_oth _ hlt ?_) <;>
      dsimp only [dirSUsedIdx, dirTUsedIdx, dirSlabCntIdx, dirSlabCntOff, dirRootSlabIdx,
        dirRootSlabOff, dirSlabOwnerRootIdx, dirSlabOwnerRootOff, dirSlabOwnerOrdIdx,
        dirSlabOwnerOrdOff] at hrslab_new hsNew_lt hsr_soo htu_sr ⊢ <;> omega
  · obtain ⟨_, _, hlt, _, htu_so⟩ := slabIdx_lt_rtOff hv_hslab hs hslab_le
    refine (hd2_oth _ ?_ ?_ ?_ ?_ ?_ ?_ hlt).trans (hd1_oth _ hlt ?_) <;>
      dsimp only [dirSUsedIdx, dirTUsedIdx, dirSlabCntIdx, dirSlabCntOff, dirRootSlabIdx,
        dirRootSlabOff, dirSlabOwnerRootIdx, dirSlabOwnerRootOff, dirSlabOwnerOrdIdx,
        dirSlabOwnerOrdOff] at hrslab_new hsNew_lt htu_so ⊢ <;> omega

private theorem rootPoolRep_of_promoteSlab {V u₁ count_b val q_b sNew : ℕ}
    {e : RootPoolEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ mem₂ : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀) (hcnt_eq : count_b = counts u₁)
    (hcap_root : count_b + 1 ≤ e.tableCap1)
    (hq_def : q_b = readDirField e mem₀ (dirSlabCntIdx u₁))
    (hs_def : sNew = readDirField e mem₀ dirSUsedIdx)
    (hprom : count_b - q_b * e.slabSize + 1 = 2 * e.slabSize)
    (htu1 : readDirField e mem₁ dirTUsedIdx = readDirField e mem₀ dirTUsedIdx + 1)
    (hd1_oth : ∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
      readDirField e mem₁ fidx = readDirField e mem₀ fidx)
    (hp1_low : ∀ p < sNew * e.slabSize, readPoolSlot e mem₁ p = readPoolSlot e mem₀ p)
    (hs2 : readDirField e mem₂ dirSUsedIdx = sNew + 1)
    (htu2 : readDirField e mem₂ dirTUsedIdx + e.slabSize = readDirField e mem₁ dirTUsedIdx)
    (hq2 : readDirField e mem₂ (dirSlabCntIdx u₁) = q_b + 1)
    (hrs2 : readDirField e mem₂ (dirRootSlabIdx e u₁ q_b) = sNew)
    (hsr2 : readDirField e mem₂ (dirSlabOwnerRootIdx e sNew) = u₁)
    (hso2 : readDirField e mem₂ (dirSlabOwnerOrdIdx e sNew) = q_b)
    (hd2_oth : ∀ fidx, fidx ≠ dirSUsedIdx → fidx ≠ dirTUsedIdx → fidx ≠ dirSlabCntIdx u₁ →
      fidx ≠ dirRootSlabIdx e u₁ q_b → fidx ≠ dirSlabOwnerRootIdx e sNew →
      fidx ≠ dirSlabOwnerOrdIdx e sNew → fidx < dirRootTailPosOff e →
      readDirField e mem₂ fidx = readDirField e mem₁ fidx)
    (hp2_low : ∀ p < sNew * e.slabSize, readPoolSlot e mem₂ p = readPoolSlot e mem₁ p)
    (hp2_new : ∀ off < e.slabSize, readPoolSlot e mem₂ (sNew * e.slabSize + off) =
      Function.update vals u₁ (Function.update (vals u₁) count_b val) u₁ (q_b * e.slabSize + off))
    (hraw2 : PoolRawTailRep V e ((sNew + 1) * e.slabSize)
      (fun u o => if u = u₁ then o < e.slabSize
        else u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize)
      (fun u o => if u = u₁ then Function.update vals u₁ (Function.update (vals u₁) count_b val) u₁
          (q_b * e.slabSize + (e.slabSize + o))
        else vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₂) :
    let counts' := Function.update counts u₁ (count_b + 1)
    let vals' := Function.update vals u₁ (Function.update (vals u₁) count_b val)
    RootPoolRep V e counts' vals' mem₂ := by
  intro counts' vals'
  have hv_hslab : 1 ≤ e.slabSize := by omega
  obtain ⟨hu, _, hval⟩ := hraw2.active_bounds u₁ (e.slabSize - 1) (by
    rw [ite_eq_left rfl]
    omega)
  have hsum_v : q_b * e.slabSize + (e.slabSize + (e.slabSize - 1)) = count_b := by omega
  rw [ite_eq_left rfl, Function.update_self, hsum_v, Function.update_self] at hval
  have hqK_u : q_b * e.slabSize ≤ count_b :=
    hq_def ▸ hcnt_eq ▸ (hrep.root_bounds u₁ hu).2.1
  have hlow2 := hraw2.low_le
  have hcnt1_eq : count_b + 1 = (q_b + 1) * e.slabSize + e.slabSize := by stride_omega
  have hqK1 : (q_b + 1) * e.slabSize ≤ e.tableCap1 := by stride_omega
  obtain ⟨hd_u, hd_rs, hd_sr, hd_so⟩ := promote_old_dir_eq hv_hslab hrep hu hq_def hs_def hqK1
    hd1_oth hd2_oth
  have hst := hs_def ▸ hrep.st_eq
  have h_slabs := hrep.preserveOldSlabs (vals' := vals') hs_def
    (fun u hu_lt j hj => (em (u = u₁)).elim
      (fun hu_eq => hu_eq.symm ▸ hq2.symm ▸ (hq_def ▸ (hu_eq ▸ hj)).trans (Nat.lt_succ_self _))
      fun hne => (hd_u u hu_lt hne).symm ▸ hj)
    (hs2 ▸ Nat.le_succ _) hd_rs hd_sr hd_so
    (fun p hp => (hp2_low p hp).trans (hp1_low p hp))
    fun u _ idx hi => push_vals_eq_old fun heq => by
      subst u
      rw [← hq_def] at hi
      omega
  refine rootPoolRep_push_of_slabs hrep hu hcnt_eq hval hcap_root (by stride_omega)
    (by
      rw [hs2]
      stride_omega)
    hd_u (hq2 ▸ hcnt1_eq ▸ Nat.add_sub_cancel_left ((q_b + 1) * e.slabSize) e.slabSize ▸
      ⟨Nat.le_add_right _ _, by omega⟩)
    (fun u hu_lt j hj => by
      by_cases hnew : u = u₁ ∧ j = q_b
      · rcases hnew with ⟨rfl, rfl⟩
        rw [hrs2, hs2]
        exact ⟨Nat.lt_succ_self sNew, hsr2, hso2, hp2_new⟩
      · exact h_slabs.1 u hu_lt j ((em (u = u₁)).elim
          (fun hu_eq => hu_eq.symm ▸ hq_def.symm ▸ lt_of_le_of_ne
            (Nat.lt_add_one_iff.mp (hq2 ▸ hu_eq ▸ hj)) fun h => hnew ⟨hu_eq, h⟩)
          fun hne => (hd_u u hu_lt hne) ▸ hj))
    (fun sb hsb => (Nat.lt_add_one_iff.mp (hs2 ▸ hsb)).eq_or_lt.elim
      (fun h => by
        subst sb
        dsimp only
        rw [hsr2, hso2, hq2, hrs2]
        exact ⟨hu, Nat.lt_succ_self q_b, rfl⟩)
      (h_slabs.2 sb))
    hraw2 (fun u o => ?_) (fun u o hao => ?_)
  · rcases eq_or_ne u u₁ with rfl | hu_eq
    · rw [Function.update_self, hq2, hcnt1_eq, Nat.add_sub_cancel_left, ite_eq_left rfl]
      exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
    · rw [Function.update_of_ne hu_eq, ite_eq_right hu_eq]
      exact ⟨fun h => ⟨h.1, (hd_u u h.1 hu_eq).symm ▸ h.2⟩,
        fun h => ⟨h.1, (hd_u u h.1 hu_eq) ▸ h.2⟩⟩
  · rcases eq_or_ne u u₁ with rfl | hu_eq
    · rw [ite_eq_left rfl, hq2, show q_b * e.slabSize + (e.slabSize + o) =
        (q_b + 1) * e.slabSize + o by stride_omega]
    · rw [ite_eq_right hu_eq] at hao ⊢
      rw [Function.update_of_ne hu_eq, hd_u u hao.1 hu_eq]

/-- Lift a single-root `rootSlabPot` amortized bound at updated count `newCount` to
`rootPoolPot e (Function.update counts u₁ newCount) mem'`. -/
theorem rootPoolPot_update_le {e : RootPoolEnv} {u₁ newCount cost coeff extra : ℕ}
    {counts : ℕ → ℕ} {mem₀ mem' : ℕ → ℕ} (hu : u₁ < e.numRoots)
    (hq_eq : ∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem' (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u))
    (hstep : coeff * rootSlabPot e.slabSize newCount (readDirField e mem' (dirSlabCntIdx u₁)) +
        cost ≤ coeff * rootSlabPot e.slabSize (counts u₁) (readDirField e mem₀ (dirSlabCntIdx u₁)) +
        extra) :
    cost + coeff * rootPoolPot e (Function.update counts u₁ newCount) mem' ≤
      coeff * rootPoolPot e counts mem₀ + extra := by
  have hmem := mem_range.mpr hu
  have hrest :
      ∑ u ∈ (range e.numRoots).erase u₁,
        rootSlabPot e.slabSize (Function.update counts u₁ newCount u)
          (readDirField e mem' (dirSlabCntIdx u)) =
      ∑ u ∈ (range e.numRoots).erase u₁,
        rootSlabPot e.slabSize (counts u) (readDirField e mem₀ (dirSlabCntIdx u)) :=
    sum_congr rfl fun u hu_e => by
      have hne := ne_of_mem_erase hu_e
      update_simp
      rw [hq_eq u (mem_range.mp (mem_of_mem_erase hu_e)) hne]
  have hsum_eq :
      rootPoolPot e (Function.update counts u₁ newCount) mem' +
        rootSlabPot e.slabSize (counts u₁) (readDirField e mem₀ (dirSlabCntIdx u₁)) =
      rootPoolPot e counts mem₀ +
        rootSlabPot e.slabSize newCount (readDirField e mem' (dirSlabCntIdx u₁)) := by
    dsimp only [rootPoolPot]
    rw [← add_sum_erase _ _ hmem,
      ← add_sum_erase _ (fun u => rootSlabPot e.slabSize (counts u)
        (readDirField e mem₀ (dirSlabCntIdx u))) hmem, hrest]
    update_simp
    omega
  have hmul := congrArg (coeff * ·) hsum_eq
  simp only [Nat.mul_add] at hmul
  omega

/-- `Memory.FramedTriple` specification for `poolPushBackGenProg`: appends `val < V` at logical
index `count_b = counts u₁` in worst-case cost `46 * e.slabSize + 46` and amortized `O(1)` bound
`memoryCost prog s + 46 * rootPoolPot e counts' t.mem ≤ 46 * rootPoolPot e counts s.mem + 92`. -/
theorem poolPushBack_framedTriple {w totalBits V u₁ count_b val : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hcnt_eq : count_b = counts u₁) (hcap_root : count_b + 1 ≤ e.tableCap1)
    (hcap_pool : (∑ u ∈ range e.numRoots, counts u) + 1 ≤ e.poolCap) (hval : val < V) :
    let prog := poolPushBackGenProg (e, (u₁, (count_b, val)))
    let counts' := Function.update counts u₁ (count_b + 1)
    let vals' := Function.update vals u₁ (Function.update (vals u₁) count_b val)
    Memory.FramedTriple w s prog (46 * e.slabSize + 46)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      memoryCost prog s + 46 * rootPoolPot e counts' t.mem ≤
        46 * rootPoolPot e counts s.mem + 92 ∧
      RootPoolRep V e counts' vals' t.mem ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  intro prog counts' vals'
  obtain ⟨_, hst_ft, _⟩ :=
    poolPushBack_insert_stage hv hwf hfr hptr hrep hu hcnt_eq hcap_root hcap_pool hval
  let q₀ := readDirField e s.mem (dirSlabCntIdx u₁)
  have hqK_u : q₀ * e.slabSize ≤ count_b := hcnt_eq ▸ (hrep.root_bounds u₁ hu).2.1
  let prom := count_b - q₀ * e.slabSize + 1 = 2 * e.slabSize
  have hft_core : Memory.FramedTriple w s prog (if prom then 46 * e.slabSize + 46 else 24)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧ RootPoolRep V e counts' vals' t.mem ∧
      (∀ u < e.numRoots, u ≠ u₁ →
        readDirField e t.mem (dirSlabCntIdx u) = readDirField e s.mem (dirSlabCntIdx u)) ∧
      readDirField e t.mem (dirSlabCntIdx u₁) = q₀ + (if prom then 1 else 0) ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
    dsimp only [prog, poolPushBackGenProg]
    rw [show readDirFieldGenProg (e, 2 + u₁) = readDirFieldGenProg (e, dirSlabCntIdx u₁) from rfl,
      show (if prom then 46 * e.slabSize + 46 else 24) =
        2 + (22 + if prom then 46 * e.slabSize + 22 else 0) from by split_ifs <;> omega]
    refine ((readDirField_framedTriple hv hfr (dir_slabCnt_lt_poolDirFields hu)).mono le_rfl
      fun q₁ s0 ⟨hq1, hs0⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
    rw [hs0, hq1, pure_bind]
    refine (hst_ft.mono le_rfl fun _ s1 ⟨hfr1, hwf1, hraw1, htu1, hd1, hp1, hdis1⟩ => ?_).bind_same
    by_cases hprom : prom
    · rw [ite_eq_left hprom, ite_eq_left hprom]
      have hs1_su := hd1 dirSUsedIdx (dirSUsed_lt_rtOff e).2 (dirSUsed_lt_rtOff e).1
      have hqK1 : (q₀ + 1) * e.slabSize ≤ e.tableCap1 := by
        dsimp only [prom] at hprom
        stride_omega
      refine (promoteRootSlab_framedTriple hv hwf1 (hfr1 ▸ hfr) hptr hqK1
        (poolPushBack_insert_raw_eq hrep hu hcnt_eq rfl rfl hs1_su hprom hraw1)).mono le_rfl
        fun _ t ⟨hfr2, hwf2, hs2, htu2, hq2, hrs2, hsr2, hso2, hd2, hp2, hp_new2, hraw2,
          hdis2⟩ => ?_
      rw [hs1_su] at hs2 hrs2 hsr2 hso2 hd2 hp2 hp_new2 hraw2
      exact ⟨hfr2.trans hfr1, hwf2, rootPoolRep_of_promoteSlab hrep hcnt_eq hcap_root rfl rfl hprom
          htu1 hd1 hp1 hs2 htu2 hq2 hrs2 hsr2 hso2 hd2 hp2 hp_new2 hraw2,
        (promote_old_dir_eq hv.hslab hrep hu rfl rfl hqK1 hd1 hd2).1,
        by rw [hq2, ite_eq_left hprom], fun o w h => (hdis2 o w h).trans (hdis1 o w h)⟩
    · rw [ite_eq_right hprom, ite_eq_right hprom]
      exact Memory.FramedTriple.pure ⟨hfr1, hwf1,
        rootPoolRep_of_tailInsert hrep hcnt_eq hcap_root rfl hprom htu1 hd1 hp1 hraw1,
        fun u hu_lt _ => hd1 _ (dir_slabCnt_lt_rtOff hu_lt).2 (dir_slabCnt_lt_rtOff hu_lt).1,
        by rw [ite_eq_right hprom, Nat.add_zero]
           exact hd1 _ (dir_slabCnt_lt_rtOff hu).2 (dir_slabCnt_lt_rtOff hu).1, hdis1⟩
  have hmc := memoryCost_eq_totalCost w prog s ▸ hft_core.cost_le
  refine hft_core.mono (by split_ifs <;> omega) fun _ t ⟨hfr_t, hwf_t, hrep_t, hq_oth, hq_u1,
      hdis_t⟩ => ⟨hfr_t, hwf_t, rootPoolPot_update_le hu hq_oth (hcnt_eq ▸ ?_), hrep_t, hdis_t⟩
  by_cases hprom : prom
  · rw [ite_eq_left hprom] at hmc hq_u1
    have hpot := hq_u1.symm ▸ @rootSlabPot_push_promote e.slabSize count_b q₀ hv.hslab (by omega)
    dsimp only [q₀] at hpot
    omega
  · rw [ite_eq_right hprom] at hmc hq_u1
    rw [Nat.add_zero] at hq_u1
    have hpot := @rootSlabPot_push_no_promote e.slabSize count_b q₀
    dsimp only [q₀] at hpot hq_u1
    rw [hq_u1]
    omega

/-- Uniform parameter-free `Realizes .exact` certificate for `poolPushBackGenProg`. -/
theorem realizes_poolPushBackGen :
    Realizes .exact poolPushBackGenProg WordEncoding.encode WordEncoding.encode
      PoolPushBackPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_poolRawTailInsertGen, realizes_promoteRootSlabGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, ⟨count_b, val⟩⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hptr, hrep, hu, hcnt_eq, hcap_root,
      hcap_pool, hval⟩ := h
    have hq_df := dir_slabCnt_lt_poolDirFields hu
    have hdf_w := rootPool_dirFields_lt_pow hv
    have htwoK_w : 2 * e.slabSize < 2 ^ w := by
      have hm1 : 2 * e.slabSize ≤ 2 * e.numRoots * e.slabSize := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2
          (Nat.le_mul_of_pos_left e.slabSize (lt_of_le_of_lt (Nat.zero_le _) hu))
      dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
        tailDirCap] at hdf_w
      omega
    have hV_w : V ≤ 2 ^ w :=
      hv.hV_vb.trans (Nat.pow_le_pow_right (by omega) hv.hval_w)
    have htc_w : e.tableCap1 < 2 ^ w := by
      have hk := rootPool_coord_fit hwords 5
      rw [encRootPoolEnv_coord_5] at hk
      exact hk
    obtain ⟨hst_pre, _, hst_prom⟩ := poolPushBack_insert_stage hv hmem hfr hptr hrep hu
      hcnt_eq hcap_root hcap_pool hval
    obtain ⟨_, hqK_u', htb_lt', _⟩ := hrep.root_bounds u₁ hu
    have hqK_u : readDirField e s.mem (dirSlabCntIdx u₁) * e.slabSize ≤ count_b := hcnt_eq ▸ hqK_u'
    have hq_le_mul : readDirField e s.mem (dirSlabCntIdx u₁) ≤
        readDirField e s.mem (dirSlabCntIdx u₁) * e.slabSize :=
      Nat.le_mul_of_pos_right _ hv.hslab
    have htb_lt := hcnt_eq ▸ htb_lt'
    dsimp only [ReadDirFieldPre, Fits, dirSlabCntIdx, dirSlabCntOff] at *
    try rw [clientState_readDirFieldGenProg] at *
    try simp only [clientResult_readDirFieldGenProg] at *
    try rw [← clientState_width w]
    first
    | exact ⟨totalBits, V, hv, hfr, hq_df⟩
    | exact hst_pre
    | exact hst_prom (by assumption)
    | omega

/-! ## Section 4: Inline Non-Vacuity Witness -/

private def samplePushEnv : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 200, numRoots := 1,
    tableCap1 := 4, poolCap := 4, slabSize := 2, ptrBits := 4, valBits := 4 }

private example :
    ∃ (e : RootPoolEnv) (s0 : Memory.State),
      PoolInitDirPre 64 e s0 ∧ Memory.WellFormed 64 s0 ∧
        let s1 := (Memory.spec 64).clientState s0 (poolInitDirGenProg e)
        PoolPushBackPre 64 (e, (0, (0, 5))) s1 ∧
          let s2 := (Memory.spec 64).clientState s1 (poolPushBackGenProg (e, (0, (0, 5))))
          let s3 := (Memory.spec 64).clientState s2 (poolPushBackGenProg (e, (0, (1, 6))))
          let s4 := (Memory.spec 64).clientState s3 (poolPushBackGenProg (e, (0, (2, 7))))
          let s5 := (Memory.spec 64).clientState s4 (poolPushBackGenProg (e, (0, (3, 8))))
          s5.mem ≠ s0.mem ∧ s5.mem 12 = 77 ∧
          1 ≤ readDirField e s5.mem dirSUsedIdx ∧
          readDirField e s5.mem dirSUsedIdx * e.slabSize + readDirField e s5.mem dirTUsedIdx = 4 ∧
          readPoolSlot e s5.mem (readDirField e s5.mem (dirRootSlabIdx e 0 0) * e.slabSize) = 5 ∧
          readPoolSlot e s5.mem
            (readDirField e s5.mem (dirRootSlabIdx e 0 0) * e.slabSize + 1) = 6 := by
  let s0 : Memory.State := { mem := fun a => if a = 12 then 77 else 0, frontier := 10 }
  have hwf0 : Memory.WellFormed 64 s0 :=
    ⟨by decide, fun a => by by_cases h : a = 12 <;> simp only [s0, h, ↓reduceIte] <;> decide⟩
  have hv0 : RootPoolEnvValid 64 216 16 samplePushEnv :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  have hfr0 : samplePushEnv.streamBase + packedWords 216 1 64 ≤ s0.frontier := by decide
  have hptr0 : RootPoolPtrBounds samplePushEnv := ⟨by decide, by decide, by decide⟩
  have fInit := poolInitDir_framedTriple hv0 hwf0 hfr0
  obtain ⟨hfr1, hwf1, hrep1, _, _⟩ := fInit.post
  have f1 := poolPushBack_framedTriple hv0 hwf1 (hfr1 ▸ hfr0) hptr0 hrep1
    (u₁ := 0) (count_b := 0) (val := 5) (by decide) rfl (by decide) (by decide) (by decide)
  obtain ⟨hfr2, hwf2, _, hrep2, _⟩ := f1.post
  have f2 := poolPushBack_framedTriple hv0 hwf2 (hfr2 ▸ hfr1 ▸ hfr0) hptr0 hrep2
    (u₁ := 0) (count_b := 1) (val := 6) (by decide) rfl (by decide) (by decide) (by decide)
  obtain ⟨hfr3, hwf3, _, hrep3, _⟩ := f2.post
  have f3 := poolPushBack_framedTriple hv0 hwf3 (hfr3 ▸ hfr2 ▸ hfr1 ▸ hfr0) hptr0
    hrep3 (u₁ := 0) (count_b := 2) (val := 7) (by decide) rfl (by decide) (by decide) (by decide)
  obtain ⟨hfr4, hwf4, _, hrep4, _⟩ := f3.post
  have f4 := poolPushBack_framedTriple hv0 hwf4 (hfr4 ▸ hfr3 ▸ hfr2 ▸ hfr1 ▸ hfr0) hptr0
    hrep4 (u₁ := 0) (count_b := 3) (val := 8) (by decide) rfl (by decide)
    (by decide) (by decide)
  obtain ⟨hfr5, _, _, hrep5, _⟩ := f4.post
  obtain ⟨_, hqK5, h2K5, _⟩ := hrep5.root_bounds 0 (by decide)
  have hst5 := hrep5.st_eq
  have hnr : samplePushEnv.numRoots = 1 := rfl
  have hsl : samplePushEnv.slabSize = 2 := rfl
  rw [hnr, hsl, range_one, sum_singleton] at hst5
  rw [Function.update_self] at hqK5 h2K5 hst5
  obtain ⟨hs0_lt, _, _, hslot0⟩ := hrep5.slab_fwd 0 (by decide) 0 (by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.zero_mul, Nat.sub_zero] at h2K5
    exact absurd h2K5 (by decide))
  refine ⟨samplePushEnv, s0, ⟨216, 16, hv0, hfr0⟩, hwf0,
    ⟨216, 16, _, _, hv0, hfr1 ▸ hfr0, hptr0, hrep1, by decide, rfl, by decide,
      by decide, by decide⟩,
    fun hm => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) (by
      rw [hm, show readDirField samplePushEnv s0.mem dirSUsedIdx = 0 from by decide] at hs0_lt
      exact hs0_lt)) (lt_irrefl 0),
    by
      rw [Memory.FramedTriple.mem_eq_of_frontier_eq f4 hfr5 12 (by decide),
        Memory.FramedTriple.mem_eq_of_frontier_eq f3 hfr4 12 (by decide),
        Memory.FramedTriple.mem_eq_of_frontier_eq f2 hfr3 12 (by decide),
        Memory.FramedTriple.mem_eq_of_frontier_eq f1 hfr2 12 (by decide),
        Memory.FramedTriple.mem_eq_of_frontier_eq fInit hfr1 12 (by decide)]
      decide,
    Nat.lt_of_le_of_lt (Nat.zero_le _) hs0_lt, hsl.symm ▸ hst5,
    by
      have h0 := hslot0 0 (by decide)
      dsimp only [samplePushEnv] at h0
      update_simp at h0
      exact h0,
    by
      have h1 := hslot0 1 (by decide)
      dsimp only [samplePushEnv] at h1
      update_simp at h1
      exact h1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end
