/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpSwarBTreeInsert
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpBufferTrie
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpFallback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure Deamortized WHP Succinct Dynamic Dictionary Model

This module combines the SWAR B+-tree query mappers (`SuccinctWhpSwarBTreeInsert`), bounded-depth
character-trie collision buffers (`SuccinctWhpBufferTrie`), probabilistic window tail bounds
(`SuccinctWhpProb`), and small-regime / in-place CSR fallback primitives (`SuccinctWhpFallback`)
into the complete pure state-transition model (`WhpDictState`, `whpInitPure`, `whpStepPure`,
`whpRunPure`) of the with-high-probability fixed-capacity succinct dynamic dictionary
([Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA 2024,
Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024]).

## Architecture

1. **Three execution regimes (`WhpDictState`)**:
   * `.small`: when `n_max < whpThreshold c`, uses `SmallDictState` (deterministic linear scan over
     `n_max < whpThreshold c` slots, zero failure probability).
   * `.fast`: when `whpThreshold c ≤ n_max`, maintains `M = numBucketsWhp n_max` Feistel buckets
     with dense local coordinates `0 .. bktCount b - 1` (front-yard `0 .. capFrontWhp - 1` plus
     backyard pointers `backPtr b k` backed by `poolFreeStack`/`poolOwner`), three orthogonal SWAR
     B+-tree slices per bucket (`liveRole`, `overmarsRole`, `rebRole`), and two epoch collision
     buffers (`buf 0`, `buf 1`) rotated every `qEpochWhp n_max` operations across stages `0 .. 5`.
   * `.fallback`: rare compressed-sparse-row (`CsrState`) mode for adversarial seed collisions or
     load imbalance; at the end of every fallback operation, `trySelfHeal` runs
     `checkGoodSeedOnState` and immediately restores `.fast` in place via `permuteByTarget` whenever
     `GoodSeedOnState` holds.

2. **Exact correctness for every seed + fast-branch hit under `GoodSeedOnWindow`**:
   * `whpStepPure_spec` (in `SuccinctWhpModelTick`): for **every** static seed `θ` and every
     admissible operation `o`, `whpStepPure` refines `Dynamic.step` while preserving
     `ValidWhpState`.
   * `isFastStepHit_of_goodSeedOnWindow` (in `SuccinctWhpFastProb`): whenever
     `whpThreshold c ≤ n_max` and `GoodSeedOnWindow c U n_max (ops ++ [o]) θ` holds after an
     admissible prefix `ops` of **any** length, `whpRunPure` is in `.fast` mode at `ops` and
     `whpStepPure` executes `o` on the fast branch (`fastStepPure` returns `some _`).

## Main definitions

* `Cslib.DataStructure.Dictionary.SuccinctWhp.FastState`, `WhpDictState`: pure fast-mode and
  combined dictionary states.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.fastQuery`, `fastInsert`, `fastDelete`,
  `overmarsStep`, `epochTick`, `fastStepPure`: fast-branch operations and background deamortization
  ticks.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.fastToCsr`, `csrToFast`, `trySelfHeal`: in-place
  mode transitions via `permuteByTarget`; `fastToCsrAct` and `fastToCsrDest` are the active-slot
  test and target index of `fastToCsr`'s permutation.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.whpInitPure`, `whpStepPure`, `whpRunPure`,
  `OvermarsBucketInv`, `ValidFastState`, `ValidWhpState`: top-level pure transitions and
  representation invariants.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.whpInitPure_spec`: initial state validity.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.ValidFastState.fastFindLoc_spec`,
  `ValidFastState.fastQuery_spec`: exact fast-mode coordinate and value lookup for all seeds.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.buildFbStart_spec`, `backPrefix_spec`,
  `csrToFast_bounds_of_good`: prefix-sum layouts of `fastToCsr` / `csrToFast` and the capacity
  bounds that `GoodSeedOnState` guarantees for `csrToFast`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.ValidFastState.fastToCsr_spec`,
  `trySelfHeal_spec`, `csrStepOp_spec`: exact mode-conversion, self-healing, and fallback step
  specifications (full step and window theorems are proved in `SuccinctWhpModelStep` and
  `SuccinctWhpModelTick`).

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Finset
open scoped BigOperators

/-! ## Section 1: `FastState`, `WhpDictState`, and fast-mode helper operations -/

/-- Total local coordinates per bucket `capFrontWhp n_max + capBackWhp n_max`. -/
@[expose] def totalLocalCoordsWhp (n_max : ℕ) : ℕ :=
  capFrontWhp n_max + capBackWhp n_max

/-- Unallocated zero `BTreeSlice` (`alloc = 0`, `root = 0`, all-zero nodes). -/
@[expose] def zeroBTreeSlice : BTreeSlice where
  alloc := 0
  root := 0
  nodes := fun _ => ⟨0, 0, 0⟩

/-- Header-only slice reset (`alloc := 0`, `root := 0`, leaving `nodes` untouched). -/
@[expose] def resetBTreeSlice (sl : BTreeSlice) : BTreeSlice where
  alloc := 0
  root := 0
  nodes := sl.nodes

/-- Pure state of the fast mode (`whpThreshold c ≤ n_max`). -/
structure FastState where
  /-- Stored Feistel quotients `< 2 ^ quotBitsWhp U n_max` across `0 .. n_max - 1`. -/
  quotArr : ℕ → ℕ
  /-- Stored values `< V` across `0 .. n_max - 1`. -/
  valArr : ℕ → ℕ
  /-- Per-coordinate location tag `∈ {0, 1, 2, 3}` (`0` = free, `1` = live B+-tree only,
  `2` = in `buf 0`, `3` = in `buf 1`). -/
  locState : ℕ → ℕ → ℕ
  /-- Active item count `≤ totalLocalCoordsWhp n_max` in bucket `b`. -/
  bktCount : ℕ → ℕ
  /-- Active fingerprint salt `< sMaxWhp c n_max` of bucket `b`. -/
  bktSalt : ℕ → ℕ
  /-- Role offset `∈ {0, 1, 2}` of bucket `b`'s live B+-tree slice (`3 * b + liveRole b`). -/
  liveRole : ℕ → ℕ
  /-- Cumulative insertions into bucket `b`'s current live B+-tree slice. -/
  liveInsCount : ℕ → ℕ
  /-- Role offset `∈ {0, 1, 2}` of bucket `b`'s Overmars shadow slice (`3 * b + overmarsRole b`). -/
  overmarsRole : ℕ → ℕ
  /-- Whether Overmars per-bucket rebuild is active (`0` or `1`) on bucket `b`. -/
  overmarsActive : ℕ → ℕ
  /-- Next local coordinate to scan in bucket `b`'s Overmars rebuild. -/
  overmarsCursor : ℕ → ℕ
  /-- Cumulative insertions into bucket `b`'s Overmars shadow slice. -/
  overmarsInsCount : ℕ → ℕ
  /-- Flag (`0` or `1`) marking that dirty bucket `b` finished Stage-2 rebuild in this epoch. -/
  rebDoneFlag : ℕ → ℕ
  /-- Deduplication flag (`0` or `1`) for dirty-bucket collection in Stage 1. -/
  rebQueued : ℕ → ℕ
  /-- Backyard pointer table mapping `(b, k)` (`k = loc - capFrontWhp`) to `< poolSizeWhp`. -/
  backPtr : ℕ → ℕ → ℕ
  /-- Number of free slots on `poolFreeStack` (`≤ poolSizeWhp n_max`). -/
  poolFreeTop : ℕ
  /-- Stack of free backyard pool indices `< poolSizeWhp n_max`. -/
  poolFreeStack : ℕ → ℕ
  /-- Reverse owner tag `b * capBackWhp n_max + k` for allocated pool slot `poolIdx`. -/
  poolOwner : ℕ → ℕ
  /-- Array of `3 * numBucketsWhp n_max` SWAR B+-tree slices. -/
  slices : ℕ → BTreeSlice
  /-- Two epoch collision buffers (`buf 0` and `buf 1`). -/
  buf : ℕ → BufTrie
  /-- Current active collision-buffer index (`0` or `1`; `oldEp = 1 - curEp`). -/
  curEp : ℕ
  /-- Tick counter `0 .. qEpochWhp n_max - 1` within the current epoch. -/
  epochClock : ℕ
  /-- Global epoch rebuild stage (`0` = reset flags, `1` = queue dirty buckets, `2` = rebuild dirty
  buckets, `3` = drain `BufOld`, `4` = clear `BufOld` nodes, `5` = idle until rotation). -/
  rebStage : ℕ
  /-- Cursor for Stages `0`, `1`, and `3` (`0 .. (buf oldEp).itemAlloc`). -/
  stageCursor : ℕ
  /-- Number of deduplicated dirty buckets queued for Stage `2`. -/
  dirtyCount : ℕ
  /-- Deduplicated dirty bucket indices `0 .. dirtyCount - 1`. -/
  dirtyBuckets : ℕ → ℕ
  /-- Index `0 .. dirtyCount` of the dirty bucket currently being rebuilt in Stage `2`. -/
  dirtyIdx : ℕ
  /-- Candidate salt `< sMaxWhp c n_max` currently being tested in Stage `2`. -/
  rebCandSalt : ℕ
  /-- Local coordinate cursor for the current `(dirtyBuckets dirtyIdx, rebCandSalt)` scan. -/
  rebScanCursor : ℕ
  /-- Cumulative insertions into the current `rebSlice` scan. -/
  rebInsCount : ℕ
  /-- Collision flag (`0` = collision-free so far, `1` = collision detected) in Stage `2`. -/
  rebCollision : ℕ

/-- Combined pure state of the WHP succinct dynamic dictionary across all `n_max`. -/
inductive WhpDictState where
  | small (st : SmallDictState)
  | fast (fs : FastState)
  | fallback (csr : CsrState)

/-- Clean initial `FastState` (`empty U`: all counts `0`, `curEp = 0`, `epochClock = 0`,
`rebStage = 5`, `poolFreeStack i = i` for `i < poolSizeWhp n_max`). -/
@[expose] def emptyFastState (n_max : ℕ) : FastState where
  quotArr := fun _ => 0
  valArr := fun _ => 0
  locState := fun _ _ => 0
  bktCount := fun _ => 0
  bktSalt := fun _ => 0
  liveRole := fun _ => 0
  liveInsCount := fun _ => 0
  overmarsRole := fun _ => 1
  overmarsActive := fun _ => 0
  overmarsCursor := fun _ => 0
  overmarsInsCount := fun _ => 0
  rebDoneFlag := fun _ => 0
  rebQueued := fun _ => 0
  backPtr := fun _ _ => 0
  poolFreeTop := poolSizeWhp n_max
  poolFreeStack := fun i => if i < poolSizeWhp n_max then i else 0
  poolOwner := fun _ => 0
  slices := fun _ => zeroBTreeSlice
  buf := fun _ => emptyBufTrie
  curEp := 0
  epochClock := 0
  rebStage := 5
  stageCursor := 0
  dirtyCount := 0
  dirtyBuckets := fun _ => 0
  dirtyIdx := 0
  rebCandSalt := 0
  rebScanCursor := 0
  rebInsCount := 0
  rebCollision := 0

/-- Old collision-buffer index `1 - fs.curEp`. -/
@[expose] def FastState.oldEp (fs : FastState) : ℕ :=
  1 - fs.curEp

/-- If `fs.curEp ∈ {0, 1}`, then `fs.oldEp ∈ {0, 1}`. -/
theorem FastState.oldEp_or {fs : FastState} (h : fs.curEp = 0 ∨ fs.curEp = 1) :
    fs.oldEp = 0 ∨ fs.oldEp = 1 := by
  rcases h with hc | hc <;> simp [FastState.oldEp, hc]

/-- Role offset `3 - liveRole b - overmarsRole b` of bucket `b`'s epoch-rebuild B+-tree slice. -/
@[expose] def FastState.rebRole (fs : FastState) (b : ℕ) : ℕ :=
  3 - fs.liveRole b - fs.overmarsRole b

/-- Global slice index `3 * b + liveRole b` of bucket `b`'s live B+-tree. -/
@[expose] def FastState.liveSliceIdx (fs : FastState) (b : ℕ) : ℕ :=
  3 * b + fs.liveRole b

/-- Global slice index `3 * b + overmarsRole b` of bucket `b`'s Overmars shadow B+-tree. -/
@[expose] def FastState.overmarsSliceIdx (fs : FastState) (b : ℕ) : ℕ :=
  3 * b + fs.overmarsRole b

/-- Global slice index `3 * b + rebRole b` of bucket `b`'s epoch-rebuild B+-tree. -/
@[expose] def FastState.rebSliceIdx (fs : FastState) (b : ℕ) : ℕ :=
  3 * b + fs.rebRole b

/-- Physical `(quotArr, valArr)` index `< n_max` corresponding to `(b, loc)` in `fs`. -/
@[expose] def FastState.physSlot (n_max : ℕ) (fs : FastState) (b loc : ℕ) : ℕ :=
  let cf := capFrontWhp n_max
  if loc < cf then
    b * cf + loc
  else
    numBucketsWhp n_max * cf + fs.backPtr b (loc - cf)

/-- Reconstructed universe key `feistelReconstruct b (quotArr (physSlot b loc))` at `(b, loc)`. -/
@[expose] def FastState.keyValAt (c U n_max : ℕ) (θ₁ : BktSeed c U n_max) (fs : FastState)
    (b loc : ℕ) : ℕ :=
  feistelReconstruct (bWhp n_max) (bktHash c U n_max θ₁) b
    (fs.quotArr (fs.physSlot n_max b loc))

/-- Reduced key `fpReducedKey θ₂` at `(b, loc)` (or `0` if out of range). -/
@[expose] def FastState.rKeyAt (c U n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState)
    (b loc : ℕ) : ℕ :=
  let kv := fs.keyValAt c U n_max θ.bkt b loc
  if h : kv < U then fpReducedKey c U n_max θ.fp ⟨kv, h⟩ else 0

/-- Salted fingerprint `fpHash θ₂ salt` at `(b, loc)` (or `0` if out of range). -/
@[expose] def FastState.fpAt (c U n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState)
    (salt b loc : ℕ) : ℕ :=
  if hs : salt < sMaxWhp c n_max then
    let kv := fs.keyValAt c U n_max θ.bkt b loc
    if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
  else 0

/-- Salted fingerprint of key `u : Fin U` at `salt` (`0` if `salt ≥ sMaxWhp`). -/
@[expose] def fpOfSalt (c U n_max : ℕ) (θ₂ : FpSeed c U n_max) (salt : ℕ) (u : Fin U) : ℕ :=
  if hs : salt < sMaxWhp c n_max then fpHash c U n_max θ₂ ⟨salt, hs⟩ u else 0

/-- The fingerprint with zero for an out-of-range salt or key fits the fingerprint lane. -/
theorem fpOfSaltOpt_lt (c U n_max salt kv : ℕ) (θ₂ : FpSeed c U n_max) :
    (if hs : salt < sMaxWhp c n_max then
      if hu : kv < U then fpHash c U n_max θ₂ ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
     else 0) < 2 ^ fpBitsWhp n_max := by
  split_ifs with hs hu
  exacts [fpHash_lt c U n_max θ₂ ⟨salt, hs⟩ ⟨kv, hu⟩, Nat.two_pow_pos _, Nat.two_pow_pos _]

/-- The fingerprint at any candidate salt fits the fingerprint lane. -/
theorem fpOfSalt_lt {c U n_max : ℕ} (θ₂ : FpSeed c U n_max) (salt : ℕ) (u : Fin U) :
    fpOfSalt c U n_max θ₂ salt u < 2 ^ fpBitsWhp n_max := by
  simpa only [fpOfSalt, u.isLt, ↓reduceDIte] using fpOfSaltOpt_lt c U n_max salt u.val θ₂

/-- The fingerprint at any bucket coordinate fits the fingerprint lane. -/
theorem fpAt_lt {c U n_max : ℕ} (θ : SeedWhp c U n_max) (fs : FastState)
    (salt b loc : ℕ) : fs.fpAt c U n_max θ salt b loc < 2 ^ fpBitsWhp n_max :=
  fpOfSaltOpt_lt c U n_max salt (fs.keyValAt c U n_max θ.bkt b loc) θ.fp

/-- The reduced key at a bucket coordinate fits the buffer trie. -/
theorem rKeyAt_lt {c U n_max : ℕ} (θ : SeedWhp c U n_max) (fs : FastState)
    (b loc : ℕ) : fs.rKeyAt c U n_max θ b loc < 2 ^ (cTabWhp c * bCharWhp n_max) := by
  dsimp only [FastState.rKeyAt]
  split_ifs with h
  · exact fpReducedKey_lt c U n_max θ.fp ⟨_, h⟩
  · exact Nat.two_pow_pos _

/-- Whether an active coordinate with tag `st = locState b loc` currently resides in `liveSlice[b]`:
either `st = 1`, or `st = 2 + oldEp` after bucket `b` has already swapped in its rebuilt slice in
Stage `2` (`rebStage = 2 ∧ rebDoneB = 1`) or during Stage `3` (`rebStage = 3`). -/
@[expose] def inLiveTree (rebStage oldEp rebDoneB st : ℕ) : Bool :=
  st == 1 || (st == 2 + oldEp && ((rebStage == 2 && rebDoneB == 1) || rebStage == 3))

/-- Verify whether candidate `(b_cand, loc)` holds an active item of bucket `b` with quotient
`q_val`. -/
@[expose] def FastState.matchesKey (n_max : ℕ) (fs : FastState) (b q_val b_cand loc : ℕ) : Bool :=
  b_cand == b && decide (loc < fs.bktCount b) &&
    decide (fs.quotArr (fs.physSlot n_max b loc) = q_val)

/-- Fast-mode coordinate lookup for `u : Fin U`: probes `buf curEp`, then `buf oldEp`, then
`liveSlice[b]`, verifying `(b, q_val)` at the candidate slot so false positives are impossible for
every seed `θ`. -/
@[expose] def fastFindLoc (c U n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState)
    (u : Fin U) : Option ℕ :=
  let h1 := bktHash c U n_max θ.bkt
  let b := feistelBucket (bWhp n_max) h1 u.val
  let q_val := keyQuotient (bWhp n_max) u.val
  let rKey := fpReducedKey c U n_max θ.fp u
  let c1 :=
    match bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey with
    | some (b', loc) => if fs.matchesKey n_max b q_val b' loc then some loc else none
    | none => none
  match c1 with
  | some loc => some loc
  | none =>
    let c2 :=
      if fs.rebStage ≤ 3 then
        match bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey with
        | some (b', loc) => if fs.matchesKey n_max b q_val b' loc then some loc else none
        | none => none
      else none
    match c2 with
    | some loc => some loc
    | none =>
      let fp := fpOfSalt c U n_max θ.fp (fs.bktSalt b) u
      match btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices (fs.liveSliceIdx b)) fp with
      | some loc => if fs.matchesKey n_max b q_val b loc then some loc else none
      | none => none

/-- Fast-mode value query for `u : Fin U`. -/
@[expose] def fastQuery (c U n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState)
    (u : Fin U) : Option ℕ :=
  let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
  match fastFindLoc c U n_max θ fs u with
  | some loc => some (fs.valArr (fs.physSlot n_max b loc))
  | none => none

/-! ## Section 2: Background Overmars rebuild, global `epochTick`, `fastDelete`, `fastInsert` -/

/-- Scan `rem` coordinates starting at `fs.overmarsCursor b` for bucket `b`'s Overmars shadow
slice. -/
@[expose] def overmarsScanSteps (c U n_max : ℕ) (θ : SeedWhp c U n_max) (b : ℕ) :
    ℕ → FastState → FastState
  | 0, fs => fs
  | rem + 1, fs =>
    let cur := fs.overmarsCursor b
    let fs1 :=
      if cur < fs.bktCount b ∧
          inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b cur) then
        let fp := fs.fpAt c U n_max θ (fs.bktSalt b) b cur
        let slIdx := fs.overmarsSliceIdx b
        let sl' := btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices slIdx) fp cur
        { fs with
          slices := Function.update fs.slices slIdx sl'
          overmarsCursor := Function.update fs.overmarsCursor b (cur + 1)
          overmarsInsCount := Function.update fs.overmarsInsCount b (fs.overmarsInsCount b + 1) }
      else
        { fs with overmarsCursor := Function.update fs.overmarsCursor b (cur + 1) }
    overmarsScanSteps c U n_max θ b rem fs1

/-- Activation substep of `overmarsStep` on bucket `b`. -/
@[expose] def overmarsAfterActivate (n_max b : ℕ) (fs : FastState) : FastState :=
  if fs.overmarsActive b = 0 ∧ 5 * (slabScale n_max) ^ 12 ≤ fs.liveInsCount b then
    let omIdx := fs.overmarsSliceIdx b
    { fs with
      overmarsActive := Function.update fs.overmarsActive b 1
      overmarsCursor := Function.update fs.overmarsCursor b 0
      overmarsInsCount := Function.update fs.overmarsInsCount b 0
      slices := Function.update fs.slices omIdx (resetBTreeSlice (fs.slices omIdx)) }
  else fs

/-- Advance Overmars per-bucket shadow rebuild on bucket `b` by `16` coordinates (activating when
`liveInsCount b ≥ 5 * (slabScale n_max) ^ 12`, and swapping roles once `overmarsCursor b ≥
bktCount b`). -/
@[expose] def overmarsStep (c U n_max : ℕ) (θ : SeedWhp c U n_max) (b : ℕ)
    (fs : FastState) : FastState :=
  let fs0 := overmarsAfterActivate n_max b fs
  if fs0.overmarsActive b = 1 then
    let fs1 := overmarsScanSteps c U n_max θ b 16 fs0
    if fs1.bktCount b ≤ fs1.overmarsCursor b then
      let oldLive := fs1.liveRole b
      let oldOm := fs1.overmarsRole b
      { fs1 with
        liveRole := Function.update fs1.liveRole b oldOm
        overmarsRole := Function.update fs1.overmarsRole b oldLive
        liveInsCount := Function.update fs1.liveInsCount b (fs1.overmarsInsCount b)
        overmarsActive := Function.update fs1.overmarsActive b 0
        overmarsCursor := Function.update fs1.overmarsCursor b 0
        overmarsInsCount := Function.update fs1.overmarsInsCount b 0 }
    else fs1
  else fs0

/-- Scan `rem` coordinates starting at `fs.rebScanCursor` for Stage-2 bucket `b` under candidate
salt `fs.rebCandSalt`. -/
@[expose] def rebScanSteps (c U n_max : ℕ) (θ : SeedWhp c U n_max) (b : ℕ) :
    ℕ → FastState → FastState
  | 0, fs => fs
  | rem + 1, fs =>
    if fs.rebCollision ≠ 0 then fs
    else
      let cur := fs.rebScanCursor
      let st := fs.locState b cur
      let fs1 :=
        if cur < fs.bktCount b ∧ (st = 1 ∨ st = 2 + fs.oldEp) then
          let fp := fs.fpAt c U n_max θ fs.rebCandSalt b cur
          let rIdx := fs.rebSliceIdx b
          let sl := fs.slices rIdx
          match btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) sl fp with
          | some _ =>
            { fs with rebCollision := 1 }
          | none =>
            let sl' := btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
              sl fp cur
            { fs with
              slices := Function.update fs.slices rIdx sl'
              rebScanCursor := cur + 1
              rebInsCount := fs.rebInsCount + 1 }
        else
          { fs with rebScanCursor := cur + 1 }
      rebScanSteps c U n_max θ b rem fs1

/-- Stage 0 of `epochTick`: clear `rebQueued` and `rebDoneFlag` across `oldTr`'s slots. -/
@[expose] def epochTickStage0 (fs : FastState) : FastState :=
  let oldTr := fs.buf fs.oldEp
  if fs.stageCursor < oldTr.itemAlloc then
    match bufCheckSlot oldTr fs.stageCursor with
    | some (b, _) =>
      let nextCur := fs.stageCursor + 1
      let fs' := { fs with
        rebQueued := Function.update fs.rebQueued b 0
        rebDoneFlag := Function.update fs.rebDoneFlag b 0
        stageCursor := nextCur }
      if oldTr.itemAlloc ≤ nextCur then
        { fs' with rebStage := 1, stageCursor := 0, dirtyCount := 0 }
      else fs'
    | none =>
      let nextCur := fs.stageCursor + 1
      if oldTr.itemAlloc ≤ nextCur then
        { fs with rebStage := 1, stageCursor := 0, dirtyCount := 0 }
      else { fs with stageCursor := nextCur }
  else
    { fs with rebStage := 1, stageCursor := 0, dirtyCount := 0 }

/-- End-of-Stage-1 transition of `epochTick`: enter Stage 3 when `dirtyCount = 0`, otherwise
initialize Stage 2 on `dirtyBuckets 0`. -/
@[expose] def epochTickStage1Finish (s : FastState) : FastState :=
  if s.dirtyCount = 0 then
    { s with rebStage := 3, stageCursor := 0 }
  else
    let b0 := s.dirtyBuckets 0
    let rIdx0 := s.rebSliceIdx b0
    { s with
      rebStage := 2
      dirtyIdx := 0
      rebCandSalt := 0
      rebScanCursor := 0
      rebInsCount := 0
      rebCollision := 0
      slices := Function.update s.slices rIdx0 (resetBTreeSlice (s.slices rIdx0)) }

/-- Stage 1 of `epochTick`: collect distinct dirty buckets from `oldTr` into `dirtyBuckets`. -/
@[expose] def epochTickStage1 (fs : FastState) : FastState :=
  let oldTr := fs.buf fs.oldEp
  if fs.stageCursor < oldTr.itemAlloc then
    let nextCur := fs.stageCursor + 1
    let fs' :=
      match bufCheckSlot oldTr fs.stageCursor with
      | some (b, _) =>
        if fs.rebQueued b = 0 then
          { fs with
            rebQueued := Function.update fs.rebQueued b 1
            dirtyBuckets := Function.update fs.dirtyBuckets fs.dirtyCount b
            dirtyCount := fs.dirtyCount + 1
            stageCursor := nextCur }
        else { fs with stageCursor := nextCur }
      | none => { fs with stageCursor := nextCur }
    if oldTr.itemAlloc ≤ nextCur then epochTickStage1Finish fs' else fs'
  else epochTickStage1Finish fs

/-- Role swap at the end of a collision-free Stage-2 bucket scan for `b`. -/
@[expose] def epochTickStage2Swap (b : ℕ) (fsScan : FastState) : FastState :=
  let oldReb := fsScan.rebRole b
  let omIdx := fsScan.overmarsSliceIdx b
  let nextIdx := fsScan.dirtyIdx + 1
  { fsScan with
    liveRole := Function.update fsScan.liveRole b oldReb
    bktSalt := Function.update fsScan.bktSalt b fsScan.rebCandSalt
    liveInsCount := Function.update fsScan.liveInsCount b fsScan.rebInsCount
    overmarsActive := Function.update fsScan.overmarsActive b 0
    overmarsCursor := Function.update fsScan.overmarsCursor b 0
    overmarsInsCount := Function.update fsScan.overmarsInsCount b 0
    slices := Function.update fsScan.slices omIdx (resetBTreeSlice (fsScan.slices omIdx))
    rebDoneFlag := Function.update fsScan.rebDoneFlag b 1
    dirtyIdx := nextIdx
    rebCandSalt := 0
    rebScanCursor := 0
    rebInsCount := 0
    rebCollision := 0 }

/-- Post-swap Stage-2 transition: advance to Stage 3 or reset the next dirty bucket's rebuild
slice. -/
@[expose] def epochTickStage2AfterSwap (nextIdx : ℕ) (fsSwapped : FastState) : FastState :=
  if fsSwapped.dirtyCount ≤ nextIdx then
    { fsSwapped with rebStage := 3, stageCursor := 0 }
  else
    let bNext := fsSwapped.dirtyBuckets nextIdx
    let rIdxNext := fsSwapped.rebSliceIdx bNext
    { fsSwapped with
      slices := Function.update fsSwapped.slices rIdxNext
        (resetBTreeSlice (fsSwapped.slices rIdxNext)) }

/-- Post-scan decision of Stage 2 after `rebScanSteps ... 16`. -/
@[expose] def epochTickStage2PostScan (b : ℕ) (fsScan : FastState) : FastState :=
  if fsScan.rebCollision ≠ 0 then
    let rIdx := fsScan.rebSliceIdx b
    { fsScan with
      rebCandSalt := fsScan.rebCandSalt + 1
      rebScanCursor := 0
      rebInsCount := 0
      rebCollision := 0
      slices := Function.update fsScan.slices rIdx (resetBTreeSlice (fsScan.slices rIdx)) }
  else if fsScan.bktCount b ≤ fsScan.rebScanCursor then
    epochTickStage2AfterSwap (fsScan.dirtyIdx + 1) (epochTickStage2Swap b fsScan)
  else fsScan

/-- Stage 2 of `epochTick`: scan 16 coordinates of `dirtyBuckets dirtyIdx` under `rebCandSalt`. -/
@[expose] def epochTickStage2 (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) : FastState :=
  if fs.dirtyIdx < fs.dirtyCount then
    let b := fs.dirtyBuckets fs.dirtyIdx
    if fs.rebCandSalt < sMaxWhp c n_max then
      epochTickStage2PostScan b (rebScanSteps c U n_max θ b 16 fs)
    else fs
  else { fs with rebStage := 3, stageCursor := 0 }

/-- Stage 3 of `epochTick`: untag one item from `oldTr` (`locState := 1`) and delete its key. -/
@[expose] def epochTickStage3 (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) : FastState :=
  let oldEp := fs.oldEp
  let oldTr := fs.buf oldEp
  if fs.stageCursor < oldTr.itemAlloc then
    let nextCur := fs.stageCursor + 1
    let fs' :=
      match bufCheckSlot oldTr fs.stageCursor with
      | some (b, loc) =>
        let rKey := fs.rKeyAt c U n_max θ b loc
        let tr' := bufDelete (cTabWhp c) (bCharWhp n_max) oldTr rKey
        { fs with
          buf := Function.update fs.buf oldEp tr'
          locState := Function.update fs.locState b (Function.update (fs.locState b) loc 1)
          stageCursor := nextCur }
      | none =>
        { fs with stageCursor := nextCur }
    if (fs'.buf oldEp).itemAlloc ≤ nextCur then { fs' with rebStage := 4 } else fs'
  else
    { fs with rebStage := 4 }

/-- Stage 4 of `epochTick`: clear up to 8 trie nodes of `oldTr` via `bufClearSteps 8`. -/
@[expose] def epochTickStage4 (fs : FastState) : FastState :=
  let oldEp := fs.oldEp
  let oldTr := fs.buf oldEp
  let doneClear := decide (oldTr.nodeAlloc ≤ 8)
  let tr' := bufClearSteps 8 oldTr
  { fs with
    buf := Function.update fs.buf oldEp tr'
    rebStage := if doneClear then 5 else 4 }

/-- Combined Stage `0 .. 5` step of `epochTick` prior to `epochClock` rollover. -/
@[expose] def epochTickStage (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) : FastState :=
  if fs.rebStage = 0 then epochTickStage0 fs
  else if fs.rebStage = 1 then epochTickStage1 fs
  else if fs.rebStage = 2 then epochTickStage2 c U n_max θ fs
  else if fs.rebStage = 3 then epochTickStage3 c U n_max θ fs
  else if fs.rebStage = 4 then epochTickStage4 fs
  else fs

/-- Advance `epochClock` after `epochTickStage`, flipping `curEp` at `qEpochWhp n_max` iff
`rebStage = 5` and returning `none` otherwise. -/
@[expose] def epochTickRollover (n_max : ℕ) (fs1 : FastState) : Option FastState :=
  let nextClk := fs1.epochClock + 1
  if qEpochWhp n_max ≤ nextClk then
    if fs1.rebStage = 5 then
      some { fs1 with
        curEp := 1 - fs1.curEp
        epochClock := 0
        rebStage := 0
        stageCursor := 0 }
    else none
  else
    some { fs1 with epochClock := nextClk }

/-- Execute one global deamortization tick across Stages `0 .. 5` and advance `epochClock`
(returning `none` iff `epochClock + 1 = qEpochWhp n_max` while `rebStage ≠ 5`). -/
@[expose] def epochTick (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) : Option FastState :=
  epochTickRollover n_max (epochTickStage c U n_max θ fs)

/-- Delete a fingerprint from the live slice if the coordinate is stored there. -/
@[expose] def fastDeleteLiveSlice (n_max b tag fp : ℕ) (fs : FastState) :
    ℕ → BTreeSlice :=
  if inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) tag then
    Function.update fs.slices (fs.liveSliceIdx b)
      (btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        (fs.slices (fs.liveSliceIdx b)) fp)
  else fs.slices

/-- Delete the fingerprint from the Overmars slice if its scan has copied the live coordinate. -/
@[expose] def fastDeleteOvermarsSlice (n_max b loc tag fp : ℕ) (fs : FastState)
    (slices : ℕ → BTreeSlice) : ℕ → BTreeSlice :=
  if fs.overmarsActive b = 1 ∧ loc < fs.overmarsCursor b ∧
      inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) tag then
    Function.update slices (fs.overmarsSliceIdx b)
      (btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        (slices (fs.overmarsSliceIdx b)) fp)
  else slices

/-- Delete the candidate fingerprint if the epoch rebuild has scanned the coordinate. -/
@[expose] def fastDeleteRebuildSlice (n_max b loc tag fp : ℕ) (fs : FastState)
    (rebActive : Bool) (slices : ℕ → BTreeSlice) : ℕ → BTreeSlice :=
  if rebActive && decide (loc < fs.rebScanCursor ∧ (tag = 1 ∨ tag = 2 + fs.oldEp)) then
    Function.update slices (fs.rebSliceIdx b)
      (btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        (slices (fs.rebSliceIdx b)) fp)
  else slices

/-- Substep 1 of `fastDelete`: remove `(u, loc_del)` from the epoch buffers and B+-tree slices. -/
@[expose] def fastDeleteRemove (c U n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState)
    (u : Fin U) (b loc_del : ℕ) : FastState :=
  let st_del := fs.locState b loc_del
  let rKey_u := fpReducedKey c U n_max θ.fp u
  let fp_live_u := fpOfSalt c U n_max θ.fp (fs.bktSalt b) u
  let buf1 :=
    if st_del = 2 then
      Function.update fs.buf 0 (bufDelete (cTabWhp c) (bCharWhp n_max) (fs.buf 0) rKey_u)
    else if st_del = 3 then
      Function.update fs.buf 1 (bufDelete (cTabWhp c) (bCharWhp n_max) (fs.buf 1) rKey_u)
    else fs.buf
  let live := fastDeleteLiveSlice n_max b st_del fp_live_u fs
  let overmars := fastDeleteOvermarsSlice n_max b loc_del st_del fp_live_u fs live
  let rebActiveB : Bool :=
    decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
      fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
      fs.rebCollision = 0)
  let fp_cand := fpOfSalt c U n_max θ.fp fs.rebCandSalt u
  { fs with
    buf := buf1
    slices := fastDeleteRebuildSlice n_max b loc_del st_del fp_cand fs rebActiveB overmars }

/-- Redirect the live slice's fingerprint to the coordinate filled by the terminal item. -/
@[expose] def fastDeleteMoveLiveSlice (n_max b loc_del loc_last fp : ℕ) (fs : FastState) :
    ℕ → BTreeSlice :=
  if inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_last) then
    Function.update fs.slices (fs.liveSliceIdx b)
      (btreeUpdate (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        (fs.slices (fs.liveSliceIdx b)) fp loc_del)
  else fs.slices

/-- Helper for `fastDeleteMoveLast`: relocate `loc_last → loc_del` in `liveSlice` and
`overmarsSlice`. -/
@[expose] def fastDeleteMoveSlices (n_max b loc_del loc_last fp_live_last : ℕ)
    (fs1 : FastState) : (ℕ → BTreeSlice) × (ℕ → ℕ) :=
  let st_last := fs1.locState b loc_last
  let omIdx := fs1.overmarsSliceIdx b
  let sl_live' := fastDeleteMoveLiveSlice n_max b loc_del loc_last fp_live_last fs1
  if fs1.overmarsActive b = 1 ∧
      inLiveTree fs1.rebStage fs1.oldEp (fs1.rebDoneFlag b) st_last then
    if loc_last < fs1.overmarsCursor b then
      (Function.update sl_live' omIdx
        (btreeUpdate (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (sl_live' omIdx) fp_live_last loc_del),
       fs1.overmarsInsCount)
    else if loc_del < fs1.overmarsCursor b then
      (Function.update sl_live' omIdx
        (btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (sl_live' omIdx) fp_live_last loc_del),
       Function.update fs1.overmarsInsCount b (fs1.overmarsInsCount b + 1))
    else (sl_live', fs1.overmarsInsCount)
  else (sl_live', fs1.overmarsInsCount)

/-- Candidate rebuild after moving the terminal coordinate. -/
structure DeleteRebuildState where
  /-- Slice state after any candidate update, insertion, or reset. -/
  slices : ℕ → BTreeSlice
  /-- Salt of the resulting candidate. -/
  salt : ℕ
  /-- Number of coordinates scanned for the resulting candidate. -/
  cursor : ℕ
  /-- Number of insertions made for the resulting candidate. -/
  insertions : ℕ

/-- Move a scanned fingerprint, scan it at its new coordinate, or reset the candidate
if scanning it detects a collision. -/
@[expose] def fastDeleteMoveRebuild (n_max b loc_del loc_last tag fp : ℕ) (fs : FastState)
    (rebActive : Bool) (slices : ℕ → BTreeSlice) : DeleteRebuildState :=
  let idx := fs.rebSliceIdx b
  let unchanged : DeleteRebuildState :=
    ⟨slices, fs.rebCandSalt, fs.rebScanCursor, fs.rebInsCount⟩
  if rebActive && decide (tag = 1 ∨ tag = 2 + fs.oldEp) then
    if loc_last < fs.rebScanCursor then
      { unchanged with
        slices := Function.update slices idx
          (btreeUpdate (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
            (slices idx) fp loc_del) }
    else if loc_del < fs.rebScanCursor then
      match btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (slices idx) fp with
      | some _ => ⟨Function.update slices idx (resetBTreeSlice (slices idx)),
          fs.rebCandSalt + 1, 0, 0⟩
      | none =>
        { unchanged with
          slices := Function.update slices idx
            (btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
              (slices idx) fp loc_del)
          insertions := fs.rebInsCount + 1 }
    else unchanged
  else unchanged

/-- Substep 2 of `fastDelete` (when `loc_del < loc_last`): relocate `loc_last` into `loc_del`. -/
@[expose] def fastDeleteMoveLast (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (b loc_del loc_last : ℕ) (rebActiveB : Bool) (fs1 : FastState) : FastState :=
  let p_last := fs1.physSlot n_max b loc_last
  let p_del := fs1.physSlot n_max b loc_del
  let st_last := fs1.locState b loc_last
  let rKey_last := fs1.rKeyAt c U n_max θ b loc_last
  let fp_live_last := fs1.fpAt c U n_max θ (fs1.bktSalt b) b loc_last
  let fp_cand_last := fs1.fpAt c U n_max θ fs1.rebCandSalt b loc_last
  let qArr' := Function.update fs1.quotArr p_del (fs1.quotArr p_last)
  let vArr' := Function.update fs1.valArr p_del (fs1.valArr p_last)
  let buf2 :=
    if st_last = 2 then
      Function.update fs1.buf 0
        (bufInsert (cTabWhp c) (bCharWhp n_max) (fs1.buf 0) rKey_last b loc_del)
    else if st_last = 3 then
      Function.update fs1.buf 1
        (bufInsert (cTabWhp c) (bCharWhp n_max) (fs1.buf 1) rKey_last b loc_del)
    else fs1.buf
  let omPair := fastDeleteMoveSlices n_max b loc_del loc_last fp_live_last fs1
  let rebuild := fastDeleteMoveRebuild n_max b loc_del loc_last st_last fp_cand_last fs1 rebActiveB
    omPair.1
  { fs1 with
    quotArr := qArr'
    valArr := vArr'
    locState := Function.update fs1.locState b
      (Function.update (fs1.locState b) loc_del st_last)
    buf := buf2
    slices := rebuild.slices
    overmarsInsCount := omPair.2
    rebCandSalt := rebuild.salt
    rebScanCursor := rebuild.cursor
    rebInsCount := rebuild.insertions }

/-- Substep 3 of `fastDelete`: clear `loc_last`, decrement `bktCount b`, and release any backyard
slot at `loc_last`. -/
@[expose] def fastDeleteShrink (n_max b loc_last : ℕ) (fs2 : FastState) : FastState :=
  let cf := capFrontWhp n_max
  let freePair :=
    if cf ≤ loc_last then
      (fs2.poolFreeTop + 1,
       Function.update fs2.poolFreeStack fs2.poolFreeTop (fs2.backPtr b (loc_last - cf)))
    else (fs2.poolFreeTop, fs2.poolFreeStack)
  { fs2 with
    locState := Function.update fs2.locState b (Function.update (fs2.locState b) loc_last 0)
    bktCount := Function.update fs2.bktCount b loc_last
    poolFreeTop := freePair.1
    poolFreeStack := freePair.2 }

/-- Fast-mode deletion of `u : Fin U`, relocating `loc_last = bktCount b - 1` into `loc_del` to
maintain dense coordinates `0 .. bktCount b - 1`, followed by `overmarsStep` on bucket `b`. -/
@[expose] def fastDelete (c U n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState)
    (u : Fin U) : FastState :=
  let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
  let fsAfterDel : FastState :=
    match fastFindLoc c U n_max θ fs u with
    | none => fs
    | some loc_del =>
      let loc_last := fs.bktCount b - 1
      let rebActiveB : Bool :=
        decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
          fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
          fs.rebCollision = 0)
      let fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
      let fs2 :=
        if loc_del < loc_last then
          fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB fs1
        else fs1
      fastDeleteShrink n_max b loc_last fs2
  overmarsStep c U n_max θ b fsAfterDel

/-- Backyard pool allocation substep of `fastInsert` at coordinate `(b, X)`. -/
@[expose] def fastInsertAlloc (n_max b X : ℕ) (fs : FastState) : FastState :=
  let cf := capFrontWhp n_max
  let k := X - cf
  let top' := fs.poolFreeTop - 1
  let pSlot := fs.poolFreeStack top'
  { fs with
    backPtr := if cf ≤ X then
      Function.update fs.backPtr b (Function.update (fs.backPtr b) k pSlot)
      else fs.backPtr
    poolFreeTop := if cf ≤ X then top' else fs.poolFreeTop
    poolOwner := if cf ≤ X then
      Function.update fs.poolOwner pSlot (b * capBackWhp n_max + k)
      else fs.poolOwner }

/-- Fresh-key insertion substep of `fastInsert` prior to `overmarsStep`. -/
@[expose] def fastInsertFresh (c n_max b X q_val v rKey fp lIdx : ℕ)
    (hasFpCollision : Bool) (fsAlloc : FastState) : FastState :=
  let p_new := fsAlloc.physSlot n_max b X
  let qArr' := Function.update fsAlloc.quotArr p_new q_val
  let vArr' := Function.update fsAlloc.valArr p_new v
  if hasFpCollision then
    let ep := fsAlloc.curEp
    let tr' := bufInsert (cTabWhp c) (bCharWhp n_max) (fsAlloc.buf ep) rKey b X
    { fsAlloc with
      quotArr := qArr'
      valArr := vArr'
      bktCount := Function.update fsAlloc.bktCount b (X + 1)
      locState := Function.update fsAlloc.locState b
        (Function.update (fsAlloc.locState b) X (2 + ep))
      buf := Function.update fsAlloc.buf ep tr' }
  else
    let sl' := btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (fsAlloc.slices lIdx) fp X
    { fsAlloc with
      quotArr := qArr'
      valArr := vArr'
      bktCount := Function.update fsAlloc.bktCount b (X + 1)
      locState := Function.update fsAlloc.locState b
        (Function.update (fsAlloc.locState b) X 1)
      slices := Function.update fsAlloc.slices lIdx sl'
      liveInsCount := Function.update fsAlloc.liveInsCount b (fsAlloc.liveInsCount b + 1) }

/-- Fast-mode insertion / overwrite of `(u, v)`, returning `none` iff a capacity, backyard-pool,
Stage-1 `rKey` collision, or epoch collision-buffer cap guard fires. -/
@[expose] def fastInsert (c U n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState)
    (u : Fin U) (v : ℕ) : Option FastState :=
  let h1 := bktHash c U n_max θ.bkt
  let b := feistelBucket (bWhp n_max) h1 u.val
  let q_val := keyQuotient (bWhp n_max) u.val
  match fastFindLoc c U n_max θ fs u with
  | some loc =>
    let p := fs.physSlot n_max b loc
    let fs' := { fs with valArr := Function.update fs.valArr p v }
    some (overmarsStep c U n_max θ b fs')
  | none =>
    let X := fs.bktCount b
    let cf := capFrontWhp n_max
    if totalLocalCoordsWhp n_max ≤ X ∨ (cf ≤ X ∧ fs.poolFreeTop = 0) then
      none
    else
      let rKey := fpReducedKey c U n_max θ.fp u
      if (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey).isSome ∨
          (fs.rebStage ≤ 3 ∧
            (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey).isSome) then
        none
      else
        let fp := fpOfSalt c U n_max θ.fp (fs.bktSalt b) u
        let lIdx := fs.liveSliceIdx b
        let hasFpCollision :=
          (btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
            (fs.slices lIdx) fp).isSome
        if hasFpCollision ∧
            !bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey ∧
            2 * sMaxWhp c n_max ≤ (fs.buf fs.curEp).itemAlloc then
          none
        else
          let fsAlloc := fastInsertAlloc n_max b X fs
          let fsInserted :=
            fastInsertFresh c n_max b X q_val v rKey fp lIdx hasFpCollision fsAlloc
          some (overmarsStep c U n_max θ b fsInserted)

/-- Combined fast-branch step (`foreground op` + `epochTick`), returning `none` iff a
fallback guard fires. -/
@[expose] def fastStepPure (c U n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState)
    (op : Dynamic.Op U) : Option (FastState × Option ℕ) :=
  match op with
  | .query u =>
    let res := fastQuery c U n_max θ fs u
    match epochTick c U n_max θ fs with
    | some fs' => some (fs', res)
    | none => none
  | .delete u =>
    let fs1 := fastDelete c U n_max θ fs u
    match epochTick c U n_max θ fs1 with
    | some fs' => some (fs', none)
    | none => none
  | .insert u v =>
    match fastInsert c U n_max θ fs u v with
    | some fs1 =>
      match epochTick c U n_max θ fs1 with
      | some fs' => some (fs', none)
      | none => none
    | none => none

/-! ## Section 3: In-place `fastToCsr`, `csrToFast`, `trySelfHeal`, and `whpStepPure` -/

/-- Prefix sums `0, bktCount 0, bktCount 0 + bktCount 1, …` up to `M`. -/
@[expose] def buildFbStart (M : ℕ) (bktCount : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => buildFbStart M bktCount k + (if k < M then bktCount k else 0)

/-- Whether physical slot `p` of `fs` holds a live item: a front slot `b * cf + loc` with
`loc < bktCount b`, or a pool slot whose owner `(b, k)` points back to it. -/
@[expose] def fastToCsrAct (n_max : ℕ) (fs : FastState) (p : ℕ) : Bool :=
  let M := numBucketsWhp n_max
  let cf := capFrontWhp n_max
  let cb := capBackWhp n_max
  if p < M * cf then
    if 0 < cf then decide (p / cf < M ∧ p % cf < fs.bktCount (p / cf)) else false
  else
    let poolIdx := p - M * cf
    if poolIdx < poolSizeWhp n_max ∧ 0 < cb then
      let enc := fs.poolOwner poolIdx
      decide (enc / cb < M ∧ cf + enc % cb < fs.bktCount (enc / cb) ∧
        fs.backPtr (enc / cb) (enc % cb) = poolIdx)
    else false

/-- CSR index `fbStart b + loc` that `fastToCsr` assigns to the item at physical slot `p` of
coordinate `(b, loc)`. -/
@[expose] def fastToCsrDest (n_max : ℕ) (fs : FastState) (p : ℕ) : ℕ :=
  let M := numBucketsWhp n_max
  let cf := capFrontWhp n_max
  let cb := capBackWhp n_max
  let fb := buildFbStart M fs.bktCount
  if p < M * cf then
    if 0 < cf then fb (p / cf) + p % cf else 0
  else
    let enc := fs.poolOwner (p - M * cf)
    if 0 < cb then fb (enc / cb) + cf + enc % cb else 0

/-- Convert `FastState` in place via `permuteByTarget` into an equivalent `CsrState`. -/
@[expose] def fastToCsr (n_max : ℕ) (fs : FastState) : CsrState :=
  let pv := permuteByTarget n_max (fastToCsrDest n_max fs) (fastToCsrAct n_max fs)
    fs.quotArr fs.valArr
  ⟨buildFbStart (numBucketsWhp n_max) fs.bktCount, pv.1, pv.2⟩

/-- Prefix sums of backyard excesses `∑_{b' < k} ((fbStart (b' + 1) - fbStart b') - capFront)`. -/
@[expose] def buildBackPrefix (M cf : ℕ) (fbStart : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    buildBackPrefix M cf fbStart k + (if k < M then (fbStart (k + 1) - fbStart k) - cf else 0)

/-- Build a fresh `BTreeSlice` for bucket `b` inserting coordinates `0 .. rem - 1` under `salt`. -/
@[expose] def buildBucketSlice (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (quotArr : ℕ → ℕ) (backPtr : ℕ → ℕ → ℕ) (b salt : ℕ) : ℕ → BTreeSlice
  | 0 => zeroBTreeSlice
  | loc + 1 =>
    let prev := buildBucketSlice c U n_max θ quotArr backPtr b salt loc
    let cf := capFrontWhp n_max
    let p := if loc < cf then b * cf + loc else numBucketsWhp n_max * cf + backPtr b (loc - cf)
    let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b (quotArr p)
    let fp :=
      if hs : salt < sMaxWhp c n_max then
        if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
      else 0
    btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) prev fp loc

/-- Convert `CsrState` in place via `permuteByTarget` into a clean `FastState` using verified
collision-free `salts`. -/
@[expose] def csrToFast (c U n_max : ℕ) (θ : SeedWhp c U n_max) (csr : CsrState)
    (salts : ℕ → ℕ) : FastState :=
  let M := numBucketsWhp n_max
  let cf := capFrontWhp n_max
  let cb := capBackWhp n_max
  let N := csr.fbStart M
  let bktCnt : ℕ → ℕ := fun b => if b < M then csr.fbStart (b + 1) - csr.fbStart b else 0
  let bp := buildBackPrefix M cf csr.fbStart
  let totalBack := bp M
  let backPtr : ℕ → ℕ → ℕ := fun b k =>
    if b < M ∧ k < bktCnt b - cf then bp b + k else 0
  let act₀ : ℕ → Bool := fun i => decide (i < N)
  let dest : ℕ → ℕ := fun i =>
    let b := csrBucketOfIdx csr.fbStart i M
    let loc := i - csr.fbStart b
    if loc < cf then b * cf + loc
    else M * cf + backPtr b (loc - cf)
  let pv := permuteByTarget n_max dest act₀ csr.qArr csr.vArr
  let q' := pv.1
  let v' := pv.2
  let findOwner : ℕ → ℕ := fun poolIdx =>
    let b := csrBucketOfIdx bp poolIdx M
    let k := poolIdx - bp b
    if poolIdx < totalBack then b * cb + k else 0
  let freeTop := poolSizeWhp n_max - totalBack
  { quotArr := q'
    valArr := v'
    locState := fun b loc => if b < M ∧ loc < bktCnt b then 1 else 0
    bktCount := bktCnt
    bktSalt := fun b => if b < M then salts b else 0
    liveRole := fun _ => 0
    liveInsCount := bktCnt
    overmarsRole := fun _ => 1
    overmarsActive := fun _ => 0
    overmarsCursor := fun _ => 0
    overmarsInsCount := fun _ => 0
    rebDoneFlag := fun _ => 0
    rebQueued := fun _ => 0
    backPtr := backPtr
    poolFreeTop := freeTop
    poolFreeStack := fun j => if j < freeTop then totalBack + j else 0
    poolOwner := findOwner
    slices := fun sIdx =>
      let b := sIdx / 3
      let role := sIdx % 3
      if b < M ∧ role = 0 then
        buildBucketSlice c U n_max θ q' backPtr b (salts b) (bktCnt b)
      else zeroBTreeSlice
    buf := fun _ => emptyBufTrie
    curEp := 0
    epochClock := 0
    rebStage := 5
    stageCursor := 0
    dirtyCount := 0
    dirtyBuckets := fun _ => 0
    dirtyIdx := 0
    rebCandSalt := 0
    rebScanCursor := 0
    rebInsCount := 0
    rebCollision := 0 }

/-- Execute one operation on `CsrState` (`query`, `delete`, `insert`). -/
@[expose] def csrStepOp (c U n_max : ℕ) (θ₁ : BktSeed c U n_max) (csr : CsrState)
    (op : Dynamic.Op U) : CsrState × Option ℕ :=
  let h1 := bktHash c U n_max θ₁
  let M := numBucketsWhp n_max
  match op with
  | .query u =>
    (csr, csrQuery csr (feistelBucket (bWhp n_max) h1 u.val) (keyQuotient (bWhp n_max) u.val))
  | .delete u =>
    (csrDelete M csr (feistelBucket (bWhp n_max) h1 u.val) (keyQuotient (bWhp n_max) u.val), none)
  | .insert u v =>
    (csrInsert M csr (feistelBucket (bWhp n_max) h1 u.val) (keyQuotient (bWhp n_max) u.val) v, none)

/-- Check `GoodSeedOnState` on `csr`; if `true`, immediately self-heal into `.fast`, else remain in
`.fallback`. -/
@[expose] def trySelfHeal (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (csr : CsrState) : WhpDictState :=
  let (ok, salts) := checkGoodSeedOnState c U n_max θ csr
  if ok then .fast (csrToFast c U n_max θ csr salts)
  else .fallback csr

/-- Initial state of the WHP succinct dynamic dictionary. -/
@[expose] def whpInitPure (c n_max : ℕ) : WhpDictState :=
  if n_max < whpThreshold c then
    .small emptySmallState
  else
    .fast (emptyFastState n_max)

/-- Single-operation deterministic transition of the WHP succinct dynamic dictionary for fixed seed
`θ`. -/
@[expose] def whpStepPure (c U n_max : ℕ) (θ : SeedWhp c U n_max) (st : WhpDictState)
    (op : Dynamic.Op U) : WhpDictState × Option ℕ :=
  match st with
  | .small sm =>
    match op with
    | .query u => (.small sm, smallQuery n_max sm u.val)
    | .delete u => (.small (smallDelete n_max sm u.val), none)
    | .insert u v => (.small (smallInsert n_max sm u.val v), none)
  | .fast fs =>
    match fastStepPure c U n_max θ fs op with
    | some (fs', res) => (.fast fs', res)
    | none =>
      let csr0 := fastToCsr n_max fs
      let (csr1, res) := csrStepOp c U n_max θ.bkt csr0 op
      (trySelfHeal c U n_max θ csr1, res)
  | .fallback csr0 =>
    let (csr1, res) := csrStepOp c U n_max θ.bkt csr0 op
    (trySelfHeal c U n_max θ csr1, res)

/-- Execute a sequence of operations sequentially from pure state `st`. -/
@[expose] def whpRunFrom (c U n_max : ℕ) (θ : SeedWhp c U n_max) :
    WhpDictState → List (Dynamic.Op U) → WhpDictState
  | st, [] => st
  | st, op :: ops => whpRunFrom c U n_max θ (whpStepPure c U n_max θ st op).1 ops

/-- Pure state reached from `whpInitPure c n_max` after running `ops : List (Dynamic.Op U)`. -/
@[expose] def whpRunPure (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (ops : List (Dynamic.Op U)) : WhpDictState :=
  whpRunFrom c U n_max θ (whpInitPure c n_max) ops

theorem whpRunFrom_append (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (st : WhpDictState) (l₁ l₂ : List (Dynamic.Op U)) :
    whpRunFrom c U n_max θ st (l₁ ++ l₂) =
      whpRunFrom c U n_max θ (whpRunFrom c U n_max θ st l₁) l₂ := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons o rest ih => exact ih (whpStepPure c U n_max θ st o).1

/-! ## Section 4: `ValidFastState`, `ValidWhpState`, `whpInitPure_spec`, and `fastQuery_spec` -/

/-- Relational map characterization for a `BTreeSlice` indexing `{loc < X | P loc}` under `f`. -/
@[expose] def SliceMapRel (f : ℕ → ℕ) (P : ℕ → Prop) (X : ℕ) (m : ℕ → Option ℕ) : Prop :=
  (∀ fp, m fp = none ↔ ∀ loc < X, P loc → f loc ≠ fp) ∧
  (∀ fp loc, m fp = some loc ↔ loc < X ∧ P loc ∧ f loc = fp)

/-- Relational map characterization for a `BufTrie` indexing `{b < M, loc < bktCnt b | locSt = tag}`
under `rKeyOf`. -/
@[expose] def BufMapRel (M tag : ℕ) (bktCnt : ℕ → ℕ) (locSt rKeyOf : ℕ → ℕ → ℕ)
    (m : ℕ → Option (ℕ × ℕ)) : Prop :=
  (∀ rk, m rk = none ↔ ∀ b < M, ∀ loc < bktCnt b, locSt b loc = tag → rKeyOf b loc ≠ rk) ∧
  (∀ rk b loc, m rk = some (b, loc) ↔
    b < M ∧ loc < bktCnt b ∧ locSt b loc = tag ∧ rKeyOf b loc = rk)

theorem SliceMapRel.empty_of_not (f : ℕ → ℕ) (P : ℕ → Prop) (X : ℕ)
    (hnone : ∀ loc < X, ¬P loc) :
    SliceMapRel f P X (fun _ => none) :=
  ⟨fun _ => ⟨fun _ loc hlt hp => absurd hp (hnone loc hlt), fun _ => rfl⟩,
    fun _ _ => ⟨nofun, fun ⟨hlt, hp, _⟩ => absurd hp (hnone _ hlt)⟩⟩

theorem BufMapRel.empty_of_not (M tag : ℕ) (bktCnt : ℕ → ℕ) (locSt rKeyOf : ℕ → ℕ → ℕ)
    (hnone : ∀ b < M, ∀ loc < bktCnt b, locSt b loc ≠ tag) :
    BufMapRel M tag bktCnt locSt rKeyOf (fun _ => none) :=
  ⟨fun _ => ⟨fun _ b hb loc hloc hst => absurd hst (hnone b hb loc hloc), fun _ => rfl⟩,
    fun _ b loc => ⟨nofun, fun ⟨hb, hloc, hst, _⟩ => absurd hst (hnone b hb loc hloc)⟩⟩

/-- Global epoch stage invariant across Stages `0 .. 5`. -/
@[expose] def ValidEpochStage (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) : Prop :=
  let M := numBucketsWhp n_max
  let oldEp := fs.oldEp
  let oldTr := fs.buf oldEp
  if fs.rebStage = 0 then
    fs.stageCursor ≤ oldTr.itemAlloc ∧
    ∀ id < fs.stageCursor, ∀ b loc,
      bufCheckSlot oldTr id = some (b, loc) →
        fs.rebQueued b = 0 ∧ fs.rebDoneFlag b = 0
  else if fs.rebStage = 1 then
    fs.stageCursor ≤ oldTr.itemAlloc ∧
    fs.dirtyCount ≤ fs.stageCursor ∧
    (∀ j < fs.dirtyCount,
      fs.dirtyBuckets j < M ∧
      fs.rebQueued (fs.dirtyBuckets j) = 1 ∧
      fs.rebDoneFlag (fs.dirtyBuckets j) = 0) ∧
    (∀ j₁ < fs.dirtyCount, ∀ j₂ < fs.dirtyCount,
      fs.dirtyBuckets j₁ = fs.dirtyBuckets j₂ → j₁ = j₂) ∧
    (∀ id < oldTr.itemAlloc, ∀ b loc,
      bufCheckSlot oldTr id = some (b, loc) →
        (fs.rebQueued b = 0 ∧ fs.rebDoneFlag b = 0) ∨
        ∃ j < fs.dirtyCount, fs.dirtyBuckets j = b) ∧
    (∀ id < fs.stageCursor, ∀ b loc,
      bufCheckSlot oldTr id = some (b, loc) →
        ∃ j < fs.dirtyCount, fs.dirtyBuckets j = b)
  else if fs.rebStage = 2 then
    fs.dirtyCount ≤ 2 * sMaxWhp c n_max ∧
    fs.dirtyIdx < fs.dirtyCount ∧
    (∀ j < fs.dirtyCount, fs.dirtyBuckets j < M) ∧
    (∀ j₁ < fs.dirtyCount, ∀ j₂ < fs.dirtyCount,
      fs.dirtyBuckets j₁ = fs.dirtyBuckets j₂ → j₁ = j₂) ∧
    (∀ j < fs.dirtyCount,
      (j < fs.dirtyIdx → fs.rebDoneFlag (fs.dirtyBuckets j) = 1) ∧
      (fs.dirtyIdx ≤ j → fs.rebDoneFlag (fs.dirtyBuckets j) = 0)) ∧
    (∀ b < M, ∀ loc < fs.bktCount b, fs.locState b loc = 2 + oldEp →
      ∃ j < fs.dirtyCount, fs.dirtyBuckets j = b) ∧
    (fs.rebCandSalt < sMaxWhp c n_max →
      let b_cur := fs.dirtyBuckets fs.dirtyIdx
      ((fs.rebScanCursor = 0 ∧ fs.rebInsCount = 0) ∨
       (16 ≤ fs.rebScanCursor ∧ fs.rebScanCursor < fs.bktCount b_cur ∧
        16 * fs.rebInsCount + 16 ≤ 17 * fs.rebScanCursor)) ∧
      (∀ l₁ < min (fs.bktCount b_cur) fs.rebScanCursor,
       ∀ l₂ < min (fs.bktCount b_cur) fs.rebScanCursor,
        (fs.locState b_cur l₁ = 1 ∨ fs.locState b_cur l₁ = 2 + oldEp) →
        (fs.locState b_cur l₂ = 1 ∨ fs.locState b_cur l₂ = 2 + oldEp) →
        fs.fpAt c U n_max θ fs.rebCandSalt b_cur l₁ =
          fs.fpAt c U n_max θ fs.rebCandSalt b_cur l₂ →
        l₁ = l₂) ∧
      ∃ rebMap,
        ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx b_cur)) rebMap ∧
        SliceMapRel (fs.fpAt c U n_max θ fs.rebCandSalt b_cur)
          (fun loc => fs.locState b_cur loc = 1 ∨ fs.locState b_cur loc = 2 + oldEp)
          (min (fs.bktCount b_cur) fs.rebScanCursor) rebMap)
  else if fs.rebStage = 3 then
    fs.stageCursor ≤ oldTr.itemAlloc ∧
    (∀ id < fs.stageCursor, bufCheckSlot oldTr id = none)
  else
    True

/-- Per-bucket Overmars shadow-rebuild invariant in `ValidFastState`. -/
@[expose] def OvermarsBucketInv (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) (b : ℕ) : Prop :=
  (fs.overmarsActive b = 0 ∧ fs.liveInsCount b < 5 * (slabScale n_max) ^ 12) ∨
  (fs.overmarsActive b = 1 ∧
    16 ≤ fs.overmarsCursor b ∧
    fs.overmarsCursor b < fs.bktCount b ∧
    16 * (fs.liveInsCount b - 5 * (slabScale n_max) ^ 12) ≤ fs.overmarsCursor b ∧
    16 * fs.overmarsInsCount b + 16 ≤ 17 * fs.overmarsCursor b ∧
    ∃ omMap,
      ValidWhpSlice n_max (fs.overmarsInsCount b) (fs.slices (fs.overmarsSliceIdx b)) omMap ∧
      SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
        (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
        (fs.overmarsCursor b) omMap)

/-- Complete deterministic invariant of `FastState` valid for **every** static seed `θ`. -/
structure ValidFastState (c U V n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) (dict : State U) : Prop where
  hth : whpThreshold c ≤ n_max
  curEp_or : fs.curEp = 0 ∨ fs.curEp = 1
  epochClock_lt : fs.epochClock < qEpochWhp n_max
  rebStage_le : fs.rebStage ≤ 5
  rebCollision_zero : fs.rebCollision = 0
  qv_global : ∀ p, fs.quotArr p < 2 ^ quotBitsWhp U n_max ∧ fs.valArr p < max V 1
  bktCount_le : ∀ b < numBucketsWhp n_max, fs.bktCount b ≤ totalLocalCoordsWhp n_max
  bktCount_ge_zero : ∀ b, numBucketsWhp n_max ≤ b → fs.bktCount b = 0
  locState_active : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
    1 ≤ fs.locState b loc ∧ fs.locState b loc ≤ 3
  locState_inactive : ∀ b loc, ¬(b < numBucketsWhp n_max ∧ loc < fs.bktCount b) →
    fs.locState b loc = 0
  active_item : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
    let kv := fs.keyValAt c U n_max θ.bkt b loc
    kv < U ∧
    feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) kv = b ∧
    keyQuotient (bWhp n_max) kv = fs.quotArr (fs.physSlot n_max b loc) ∧
    fs.valArr (fs.physSlot n_max b loc) < V
  quot_inj : ∀ b < numBucketsWhp n_max, ∀ l₁ < fs.bktCount b, ∀ l₂ < fs.bktCount b,
    fs.quotArr (fs.physSlot n_max b l₁) = fs.quotArr (fs.physSlot n_max b l₂) → l₁ = l₂
  dict_map : ∀ u : Fin U,
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let q := keyQuotient (bWhp n_max) u.val
    (dict u = none ↔ ∀ loc < fs.bktCount b, fs.quotArr (fs.physSlot n_max b loc) ≠ q) ∧
    (∀ v, dict u = some v ↔
      ∃ loc < fs.bktCount b,
        fs.quotArr (fs.physSlot n_max b loc) = q ∧
        fs.valArr (fs.physSlot n_max b loc) = v)
  poolFreeTop_le : fs.poolFreeTop ≤ poolSizeWhp n_max
  backPtr_valid : ∀ b < numBucketsWhp n_max, ∀ k < fs.bktCount b - capFrontWhp n_max,
    fs.backPtr b k < poolSizeWhp n_max ∧
    fs.poolOwner (fs.backPtr b k) = b * capBackWhp n_max + k
  freeStack_lt : ∀ j < fs.poolFreeTop, fs.poolFreeStack j < poolSizeWhp n_max
  backPtr_inj : ∀ b₁ < numBucketsWhp n_max, ∀ k₁ < fs.bktCount b₁ - capFrontWhp n_max,
    ∀ b₂ < numBucketsWhp n_max, ∀ k₂ < fs.bktCount b₂ - capFrontWhp n_max,
      fs.backPtr b₁ k₁ = fs.backPtr b₂ k₂ → b₁ = b₂ ∧ k₁ = k₂
  freeStack_inj : ∀ j₁ < fs.poolFreeTop, ∀ j₂ < fs.poolFreeTop,
    fs.poolFreeStack j₁ = fs.poolFreeStack j₂ → j₁ = j₂
  back_free_disj : ∀ b < numBucketsWhp n_max, ∀ k < fs.bktCount b - capFrontWhp n_max,
    ∀ j < fs.poolFreeTop, fs.backPtr b k ≠ fs.poolFreeStack j
  pool_conservation : fs.poolFreeTop +
    ∑ b ∈ range (numBucketsWhp n_max), (fs.bktCount b - capFrontWhp n_max) = poolSizeWhp n_max
  roles_valid : ∀ b < numBucketsWhp n_max,
    fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b
  bktSalt_lt : ∀ b < numBucketsWhp n_max, fs.bktSalt b < sMaxWhp c n_max
  live_fp_inj : ∀ b < numBucketsWhp n_max, ∀ l₁ < fs.bktCount b, ∀ l₂ < fs.bktCount b,
    inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b l₁) = true →
    inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b l₂) = true →
    fs.fpAt c U n_max θ (fs.bktSalt b) b l₁ = fs.fpAt c U n_max θ (fs.bktSalt b) b l₂ →
    l₁ = l₂
  live_valid : ∀ b < numBucketsWhp n_max,
    ∃ liveMap,
      ValidWhpSlice n_max (fs.liveInsCount b) (fs.slices (fs.liveSliceIdx b)) liveMap ∧
      SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
        (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
        (fs.bktCount b) liveMap
  overmars_valid : ∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs b
  rKey_buf_inj : ∀ b₁ < numBucketsWhp n_max, ∀ l₁ < fs.bktCount b₁,
    ∀ b₂ < numBucketsWhp n_max, ∀ l₂ < fs.bktCount b₂,
      2 ≤ fs.locState b₁ l₁ → 2 ≤ fs.locState b₂ l₂ →
      fs.rKeyAt c U n_max θ b₁ l₁ = fs.rKeyAt c U n_max θ b₂ l₂ →
      b₁ = b₂ ∧ l₁ = l₂
  bufCur_valid :
    (fs.buf fs.curEp).itemAlloc ≤ 2 * sMaxWhp c n_max ∧
    (fs.buf fs.curEp).nodeAlloc ≤ 1 + cTabWhp c * (fs.buf fs.curEp).itemAlloc ∧
    ∃ curMap,
      ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) curMap ∧
      BufMapRel (numBucketsWhp n_max) (2 + fs.curEp) fs.bktCount fs.locState
        (fs.rKeyAt c U n_max θ) curMap
  bufOld_valid :
    if fs.rebStage ≤ 3 then
      (fs.buf fs.oldEp).itemAlloc ≤ 2 * sMaxWhp c n_max ∧
      (fs.buf fs.oldEp).nodeAlloc ≤ 1 + cTabWhp c * (fs.buf fs.oldEp).itemAlloc ∧
      ∃ oldMap,
        ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) oldMap ∧
        BufMapRel (numBucketsWhp n_max) (2 + fs.oldEp) fs.bktCount fs.locState
          (fs.rKeyAt c U n_max θ) oldMap
    else if fs.rebStage = 4 then
      (∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b, fs.locState b loc ≠ 2 + fs.oldEp) ∧
      ClearableBufTrie (fs.buf fs.oldEp) ∧
      (fs.buf fs.oldEp).nodeAlloc ≤ 1 + cTabWhp c * (2 * sMaxWhp c n_max)
    else
      (∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b, fs.locState b loc ≠ 2 + fs.oldEp) ∧
      ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) (fun _ => none) ∧
      (fs.buf fs.oldEp).nodeAlloc = 1 ∧
      (fs.buf fs.oldEp).itemAlloc = 0
  stage_valid : ValidEpochStage c U n_max θ fs

/-- Combined representation invariant for `WhpDictState` across all `n_max`. -/
@[expose] def ValidWhpState (c U V n_max : ℕ) (θ : SeedWhp c U n_max)
    (st : WhpDictState) (dict : State U) : Prop :=
  match st with
  | .small sm => n_max < whpThreshold c ∧ ValidSmallState U V n_max sm dict
  | .fast fs => ValidFastState c U V n_max θ fs dict
  | .fallback csr =>
    whpThreshold c ≤ n_max ∧
    ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict ∧
    (∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1)

theorem validFastState_empty {c U V n_max : ℕ} (hth : whpThreshold c ≤ n_max)
    (θ : SeedWhp c U n_max) :
    ValidFastState c U V n_max θ (emptyFastState n_max) (Dictionary.empty U) := by
  have hq_pos : 0 < qEpochWhp n_max := by
    unfold qEpochWhp; have := slabScale_pos n_max; positivity
  refine
    { hth := hth
      curEp_or := Or.inl rfl
      epochClock_lt := hq_pos
      rebStage_le := le_rfl
      rebCollision_zero := rfl
      qv_global := fun _ => ⟨Nat.two_pow_pos _, by positivity⟩
      bktCount_le := fun _ _ => Nat.zero_le _
      bktCount_ge_zero := fun _ _ => rfl
      locState_active := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      locState_inactive := fun _ _ _ => rfl
      active_item := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      quot_inj := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      dict_map := fun u => ⟨by simp [Dictionary.empty, emptyFastState],
        fun v => by simp [Dictionary.empty, emptyFastState]⟩
      poolFreeTop_le := le_rfl
      backPtr_valid := fun _ _ _ h => by simp [emptyFastState] at h
      freeStack_lt := fun j hj => by
        dsimp only [emptyFastState] at hj ⊢; simp [hj]
      backPtr_inj := fun _ _ _ h => by simp [emptyFastState] at h
      freeStack_inj := fun j₁ hj₁ j₂ hj₂ heq => by
        dsimp only [emptyFastState] at hj₁ hj₂ heq
        simpa [hj₁, hj₂] using heq
      back_free_disj := fun _ _ _ h => by simp [emptyFastState] at h
      pool_conservation := by simp [emptyFastState]
      roles_valid := fun _ _ => by simp [emptyFastState]
      bktSalt_lt := fun _ _ => sMaxWhp_pos c n_max
      live_fp_inj := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      live_valid := fun _ _ => ⟨fun _ => none, validWhpSlice_zero _ 0 _,
        SliceMapRel.empty_of_not _ _ 0 fun _ h => absurd h (Nat.not_lt_zero _)⟩
      overmars_valid := fun _ _ => Or.inl ⟨rfl, by
        dsimp only [emptyFastState]; have := slabScale_pos n_max; positivity⟩
      rKey_buf_inj := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      bufCur_valid := ⟨Nat.zero_le _, by simp [emptyFastState, emptyBufTrie],
        fun _ => none, validBufTrie_empty _ _,
        BufMapRel.empty_of_not _ _ _ _ _ fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
      bufOld_valid := by
        simp +decide only [emptyFastState, FastState.oldEp, implies_true, and_true, true_and]
        exact validBufTrie_empty _ _
      stage_valid := by simp [ValidEpochStage, emptyFastState] }

/-- `whpInitPure` satisfies `ValidWhpState` for `Dictionary.empty U`. -/
theorem whpInitPure_spec (c U V n_max : ℕ) (θ : SeedWhp c U n_max) :
    ValidWhpState c U V n_max θ (whpInitPure c n_max) (Dictionary.empty U) := by
  unfold whpInitPure
  split_ifs with hsm
  · exact ⟨hsm, validSmallState_empty U V n_max⟩
  · exact validFastState_empty (Nat.le_of_not_lt hsm) θ

theorem ValidFastState.liveInsCount_le {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict)
    {b : ℕ} (hb : b < numBucketsWhp n_max) :
    fs.liveInsCount b ≤ 8 * (slabScale n_max) ^ 12 := by
  have hcf_le : capFrontWhp n_max ≤ 2 * (slabScale n_max) ^ 12 :=
    (Nat.sub_le _ _).trans (Nat.div_le_of_le_mul
      (by linarith [n_max_le_two_mul_numBuckets_scale_pow12 n_max]))
  have htot_le : totalLocalCoordsWhp n_max ≤ 3 * (slabScale n_max) ^ 12 := by
    have hcb_le : capBackWhp n_max ≤ (slabScale n_max) ^ 12 := by
      calc capBackWhp n_max = 2 * (slabScale n_max) ^ 11 := rfl
        _ ≤ slabScale n_max * (slabScale n_max) ^ 11 :=
          Nat.mul_le_mul_right _ (two_le_slabScale n_max)
        _ = (slabScale n_max) ^ 12 := by ring
    unfold totalLocalCoordsWhp
    omega
  rcases hv.overmars_valid b hb with ⟨_, hlt⟩ | ⟨_, _, hcur_lt, hlin, _⟩
  · omega
  · have := (hcur_lt.le.trans (hv.bktCount_le b hb)).trans htot_le
    omega

/-- Exact soundness and completeness of `fastFindLoc` for **every** seed `θ`:
* If `fastFindLoc` returns `some loc`, then `loc < fs.bktCount b` and `quotArr (physSlot b loc) =
  keyQuotient u.val`;
* If `fastFindLoc` returns `none`, then `dict u = none`. -/
theorem ValidFastState.fastFindLoc_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict) (u : Fin U) :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let q := keyQuotient (bWhp n_max) u.val
    match fastFindLoc c U n_max θ fs u with
    | some loc => loc < fs.bktCount b ∧ fs.quotArr (fs.physSlot n_max b loc) = q
    | none => dict u = none := by
  set h1 := bktHash c U n_max θ.bkt
  set b := feistelBucket (bWhp n_max) h1 u.val
  set q := keyQuotient (bWhp n_max) u.val
  set rKey := fpReducedKey c U n_max θ.fp u with hrk_def
  set fp := fpOfSalt c U n_max θ.fp (fs.bktSalt b) u with hfp_def
  have hb_lt : b < numBucketsWhp n_max := feistelBucket_lt (bWhp n_max) h1 u.val
  have hrk_lt : rKey < 2 ^ (cTabWhp c * bCharWhp n_max) := fpReducedKey_lt c U n_max θ.fp u
  have hs_lt : fs.bktSalt b < sMaxWhp c n_max := hv.bktSalt_lt b hb_lt
  have hfp_lt : fp < 2 ^ fpBitsWhp n_max := fpOfSalt_lt θ.fp _ u
  obtain ⟨_, _, curMap, hcurV, hcurRel⟩ := hv.bufCur_valid
  obtain ⟨liveMap, hliveV, hliveRel⟩ := hv.live_valid b hb_lt
  have hcur_eq := hcurV.lookup_eq hrk_lt
  have hlive_eq := hliveV.lookup_eq hv.hth (hv.liveInsCount_le hb_lt) hfp_lt
  have hmatch_iff : ∀ b' loc,
      fs.matchesKey n_max b q b' loc = true ↔
        b' = b ∧ loc < fs.bktCount b ∧ fs.quotArr (fs.physSlot n_max b loc) = q := by
    intro b' loc
    simp [FastState.matchesKey, Bool.and_eq_true, beq_iff_eq, and_assoc]
  have key_from_quotient (loc : ℕ) (hquot : fs.quotArr (fs.physSlot n_max b loc) = q) :
      fs.keyValAt c U n_max θ.bkt b loc = u.val := by
    rw [FastState.keyValAt, hquot]
    exact feistelReconstruct_feistelBucket (bWhp n_max) h1 u.val
  let checked (entry : Option (ℕ × ℕ)) : Option ℕ := match entry with
    | some (b', loc) => if fs.matchesKey n_max b q b' loc then some loc else none
    | none => none
  let BufferCases (ep : ℕ) (candidate : Option ℕ) : Prop :=
    (∃ loc, candidate = some loc ∧ loc < fs.bktCount b ∧
      fs.quotArr (fs.physSlot n_max b loc) = q) ∨
    (candidate = none ∧ ∀ loc < fs.bktCount b, fs.quotArr (fs.physSlot n_max b loc) = q →
      fs.locState b loc ≠ 2 + ep)
  have check_buffer (ep : ℕ) (m : ℕ → Option (ℕ × ℕ))
      (hm : BufMapRel (numBucketsWhp n_max) (2 + ep) fs.bktCount fs.locState
        (fs.rKeyAt c U n_max θ) m) : BufferCases ep (checked (m rKey)) := by
    have reduced_key (loc : ℕ) (hquot : fs.quotArr (fs.physSlot n_max b loc) = q) :
        fs.rKeyAt c U n_max θ b loc = rKey := by
      simp [FastState.rKeyAt, key_from_quotient loc hquot, u.isLt, rKey]
    unfold BufferCases checked
    rcases hentry : m rKey with _ | ⟨b', loc'⟩
    · exact Or.inr ⟨rfl, fun loc hloc hquot hst =>
        ((hm.1 rKey).mp hentry b hb_lt loc hloc hst) (reduced_key loc hquot)⟩
    · by_cases hmatch : fs.matchesKey n_max b q b' loc' = true
      · exact Or.inl ⟨loc', by simp [hmatch], ((hmatch_iff b' loc').mp hmatch).2⟩
      · refine Or.inr ⟨by simp [hmatch], fun loc hloc hquot hst => ?_⟩
        obtain ⟨hb', hloc', hst', hrk'⟩ := (hm.2 rKey b' loc').mp hentry
        obtain ⟨rfl, rfl⟩ := hv.rKey_buf_inj b' hb' loc' hloc' b hb_lt loc hloc
          (hst' ▸ Nat.le_add_right 2 ep) (hst ▸ Nat.le_add_right 2 ep)
          (hrk'.trans (reduced_key loc hquot).symm)
        exact hmatch ((hmatch_iff b loc').mpr ⟨rfl, hloc, hquot⟩)
  dsimp only [fastFindLoc]
  rw [← hrk_def, hcur_eq]
  have hc1_cases := check_buffer fs.curEp curMap hcurRel
  dsimp only [BufferCases, checked] at hc1_cases
  rcases hc1_cases with ⟨loc, hc1_eq, hlt, hqe⟩ | ⟨hc1_none, hnot_cur⟩
  · rw [hc1_eq]; exact ⟨hlt, hqe⟩
  · rw [hc1_none]
    dsimp only
    have hc2_cases : BufferCases fs.oldEp (if fs.rebStage ≤ 3 then
        checked (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey) else none) := by
      have hold := hv.bufOld_valid
      by_cases hst3 : fs.rebStage ≤ 3
      · simp only [hst3, ↓reduceIte] at hold ⊢
        obtain ⟨_, _, oldMap, holdV, holdRel⟩ := hold
        rw [holdV.lookup_eq hrk_lt]
        exact check_buffer fs.oldEp oldMap holdRel
      · simp only [hst3, ↓reduceIte] at hold ⊢
        refine Or.inr ⟨rfl, fun loc hloc _ => ?_⟩
        split_ifs at hold <;> exact hold.1 b hb_lt loc hloc
    dsimp only [BufferCases, checked] at hc2_cases
    rcases hc2_cases with ⟨loc, hc2_eq, hlt, hqe⟩ | ⟨hc2_none, hnot_old⟩
    · rw [hc2_eq]; exact ⟨hlt, hqe⟩
    · rw [hc2_none]
      dsimp only
      rw [← hfp_def, hlive_eq]
      have live_entry (loc : ℕ) (hloc : loc < fs.bktCount b)
          (hq_eq : fs.quotArr (fs.physSlot n_max b loc) = q) :
          inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true ∧
            fs.fpAt c U n_max θ (fs.bktSalt b) b loc = fp := by
        have hst_bnd := hv.locState_active b hb_lt loc hloc
        have hnc := hnot_cur loc hloc hq_eq
        have hno := hnot_old loc hloc hq_eq
        have hst1 : fs.locState b loc = 1 := by
          rcases hv.curEp_or with hc | hc <;> simp only [FastState.oldEp, hc] at hnc hno <;> omega
        exact ⟨by simp [inLiveTree, hst1],
          by simp [FastState.fpAt, fp, fpOfSalt, hs_lt, key_from_quotient loc hq_eq, u.isLt]⟩
      cases hlm : liveMap fp with
      | none =>
        dsimp only
        refine (hv.dict_map u).1.mpr fun loc hloc hq_eq => ?_
        obtain ⟨hinL, hfp_loc⟩ := live_entry loc hloc hq_eq
        exact (hliveRel.1 fp).mp hlm loc hloc hinL hfp_loc
      | some loc' =>
        dsimp only
        split_ifs with hm_ok
        · exact ((hmatch_iff b loc').mp hm_ok).2
        · obtain ⟨hloc', hinL', hfp'⟩ := (hliveRel.2 fp loc').mp hlm
          refine (hv.dict_map u).1.mpr fun loc hloc hq_eq => ?_
          obtain ⟨hinL, hfp_loc⟩ := live_entry loc hloc hq_eq
          obtain rfl := hv.live_fp_inj b hb_lt loc' hloc' loc hloc hinL' hinL
            (hfp'.trans hfp_loc.symm)
          exact hm_ok ((hmatch_iff b loc').mpr ⟨rfl, hloc, hq_eq⟩)

/-- `fastQuery` returns `dict u` for **every** seed `θ` whenever `ValidFastState` holds. -/
theorem ValidFastState.fastQuery_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict) (u : Fin U) :
    fastQuery c U n_max θ fs u = dict u := by
  have hfl := hv.fastFindLoc_spec u
  unfold fastQuery
  cases h : fastFindLoc c U n_max θ fs u <;> rw [h] at hfl
  · exact hfl.symm
  · exact (((hv.dict_map u).2 _).mpr ⟨_, hfl.1, hfl.2, rfl⟩).symm

/-! ## Section 5: Mode transitions (`fastToCsr_spec`, `csrToFast_spec`, `trySelfHeal_spec`) -/

/-- Recurrence, summation, and monotonicity properties of the bucket-start prefix sums
`buildFbStart`. -/
theorem buildFbStart_spec (M : ℕ) (cnt : ℕ → ℕ) :
    let fb := buildFbStart M cnt
    fb 0 = 0 ∧ (∀ b < M, fb (b + 1) = fb b + cnt b) ∧ (∀ k ≤ M, fb k = ∑ b ∈ range k, cnt b) ∧
    (∀ x y, x ≤ y → y ≤ M → fb x ≤ fb y) := by
  have hadj : ∀ b < M, buildFbStart M cnt (b + 1) = buildFbStart M cnt b + cnt b :=
    fun b hb => by simp [buildFbStart, hb]
  refine ⟨rfl, hadj, fun k hk => ?_, fbStart_mono_of_adj fun b hb => by
    rw [hadj b hb]; exact Nat.le_add_right _ _⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk), hadj k hk]

/-- Recurrence, summation, and monotonicity properties of `buildBackPrefix`: it is `buildFbStart`
of the per-bucket backyard excesses. -/
theorem backPrefix_spec (M cf : ℕ) (fbStart : ℕ → ℕ) :
    let bp := buildBackPrefix M cf fbStart
    bp 0 = 0 ∧
    (∀ b < M, bp (b + 1) = bp b + ((fbStart (b + 1) - fbStart b) - cf)) ∧
    (∀ k ≤ M, bp k = ∑ b ∈ range k, ((fbStart (b + 1) - fbStart b) - cf)) ∧
    (∀ x y, x ≤ y → y ≤ M → bp x ≤ bp y) := by
  have heq : ∀ k, buildBackPrefix M cf fbStart k =
      buildFbStart M (fun b => (fbStart (b + 1) - fbStart b) - cf) k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp only [buildBackPrefix, buildFbStart, ih]
  simp only [heq]
  exact buildFbStart_spec M _

/-- Mixed-radix bound: a digit `l < c` after `b < M` full blocks stays below `M * c`. -/
private theorem mul_add_lt_mul_of_lt {b l c M : ℕ} (hb : b < M) (hl : l < c) :
    b * c + l < M * c :=
  mul_comm c b ▸ Nat.mul_add_lt_mul_of_lt_of_lt hb hl

/-- Mixed-radix decoding: `(b * c + l) / c = b` and `(b * c + l) % c = l` for a digit `l < c`. -/
private theorem mul_add_divmod {b l c : ℕ} (hl : l < c) :
    (b * c + l) / c = b ∧ (b * c + l) % c = l :=
  (Nat.div_mod_unique (by omega)).mpr ⟨by ring, hl⟩

/-- Mixed-radix injectivity: `b * c + l` with `l < c` determines `b` and `l`. -/
private theorem eq_of_mul_add_eq {b₁ b₂ l₁ l₂ c : ℕ} (h₁ : l₁ < c) (h₂ : l₂ < c)
    (h : b₁ * c + l₁ = b₂ * c + l₂) : b₁ = b₂ ∧ l₁ = l₂ := by
  obtain rfl : b₁ = b₂ := by rw [← (mul_add_divmod (b := b₁) h₁).1, h, (mul_add_divmod h₂).1]
  exact ⟨rfl, by omega⟩

private theorem fb_offset_inj {M : ℕ} {fb cnt : ℕ → ℕ}
    (hadj : ∀ b < M, fb (b + 1) = fb b + cnt b)
    {b₁ l₁ b₂ l₂ : ℕ} (hb₁ : b₁ < M) (hl₁ : l₁ < cnt b₁)
    (hb₂ : b₂ < M) (hl₂ : l₂ < cnt b₂)
    (heq : fb b₁ + l₁ = fb b₂ + l₂) :
    b₁ = b₂ ∧ l₁ = l₂ := by
  have hmono : ∀ x y, x ≤ y → y ≤ M → fb x ≤ fb y :=
    fbStart_mono_of_adj fun b hb => by rw [hadj b hb]; exact Nat.le_add_right _ _
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have h1 : fb (b₁ + 1) ≤ fb b₂ := hmono (b₁ + 1) b₂ (by omega) (by omega)
    rw [hadj b₁ hb₁] at h1
    omega
  · exact ⟨rfl, by omega⟩
  · have h1 : fb (b₂ + 1) ≤ fb b₁ := hmono (b₂ + 1) b₁ (by omega) (by omega)
    rw [hadj b₂ hb₂] at h1
    omega

/-- `physSlot` is injective on live coordinates as soon as `backPtr` is injective on live
backyard coordinates: front slots `b * cf + loc` are mixed-radix digits below `M * cf`, and
backyard slots sit above them. -/
private theorem FastState.physSlot_inj {n_max : ℕ} {fs : FastState}
    (hbp : ∀ b₁ < numBucketsWhp n_max, ∀ k₁ < fs.bktCount b₁ - capFrontWhp n_max,
      ∀ b₂ < numBucketsWhp n_max, ∀ k₂ < fs.bktCount b₂ - capFrontWhp n_max,
        fs.backPtr b₁ k₁ = fs.backPtr b₂ k₂ → b₁ = b₂ ∧ k₁ = k₂)
    {b₁ l₁ b₂ l₂ : ℕ} (hb₁ : b₁ < numBucketsWhp n_max) (hl₁ : l₁ < fs.bktCount b₁)
    (hb₂ : b₂ < numBucketsWhp n_max) (hl₂ : l₂ < fs.bktCount b₂)
    (heq : fs.physSlot n_max b₁ l₁ = fs.physSlot n_max b₂ l₂) : b₁ = b₂ ∧ l₁ = l₂ := by
  dsimp only [FastState.physSlot] at heq
  by_cases h1 : l₁ < capFrontWhp n_max <;> by_cases h2 : l₂ < capFrontWhp n_max <;>
    simp only [h1, h2, ↓reduceIte] at heq
  · exact eq_of_mul_add_eq h1 h2 heq
  · have hlt := mul_add_lt_mul_of_lt hb₁ h1
    omega
  · have hlt := mul_add_lt_mul_of_lt hb₂ h2
    omega
  · obtain ⟨rfl, _⟩ := hbp b₁ hb₁ (l₁ - capFrontWhp n_max) (by omega) b₂ hb₂
      (l₂ - capFrontWhp n_max) (by omega) (by omega)
    exact ⟨rfl, by omega⟩

/-- Physical slot `< n_max` and injectivity for any `ValidFastState`. -/
theorem ValidFastState.physSlot_lt_and_inj {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict) :
    (∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
      fs.physSlot n_max b loc < n_max) ∧
    (∀ b₁ < numBucketsWhp n_max, ∀ l₁ < fs.bktCount b₁,
     ∀ b₂ < numBucketsWhp n_max, ∀ l₂ < fs.bktCount b₂,
      fs.physSlot n_max b₁ l₁ = fs.physSlot n_max b₂ l₂ → b₁ = b₂ ∧ l₁ = l₂) := by
  let M := numBucketsWhp n_max
  let cf := capFrontWhp n_max
  have hM_cf : M * cf ≤ n_max :=
    (Nat.mul_le_mul_left M (Nat.sub_le _ _)).trans (Nat.mul_div_le n_max M)
  refine ⟨fun b hb loc hloc => ?_, fun b₁ hb₁ l₁ hl₁ b₂ hb₂ l₂ hl₂ =>
    FastState.physSlot_inj hv.backPtr_inj hb₁ hl₁ hb₂ hl₂⟩
  change (if loc < cf then b * cf + loc else M * cf + fs.backPtr b (loc - cf)) < n_max
  by_cases hlt : loc < cf
  · rw [ite_eq_left hlt]
    exact (mul_add_lt_mul_of_lt hb hlt).trans_le hM_cf
  · rw [ite_eq_right hlt]
    have hbp := (hv.backPtr_valid b hb (loc - cf) (by omega)).1
    unfold poolSizeWhp at hbp
    dsimp only [M, cf] at hM_cf hbp ⊢
    omega

/-- Dictionary-map equivalence between a CSR bucket range `[fb b, fb (b + 1))` and a `FastState`
bucket `[0, fs.bktCount b)` carrying matching `(quotient, value)` pairs. -/
private theorem csr_fast_dict_map_iff {c U n_max : ℕ} {θ₁ : BktSeed c U n_max}
    {dict : State U} {fb qArr vArr : ℕ → ℕ} {fs : FastState}
    (hcnt : ∀ b < numBucketsWhp n_max, fs.bktCount b = fb (b + 1) - fb b)
    (hadj : ∀ b < numBucketsWhp n_max, fb b ≤ fb (b + 1))
    (hqv : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
      fs.quotArr (fs.physSlot n_max b loc) = qArr (fb b + loc) ∧
      fs.valArr (fs.physSlot n_max b loc) = vArr (fb b + loc)) (u : Fin U) :
    (let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ₁) u.val
     let q := keyQuotient (bWhp n_max) u.val
     (dict u = none ↔ ∀ i, fb b ≤ i → i < fb (b + 1) → qArr i ≠ q) ∧
     (∀ v, dict u = some v ↔
       ∃ i, fb b ≤ i ∧ i < fb (b + 1) ∧ qArr i = q ∧ vArr i = v)) ↔
    (let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ₁) u.val
     let q := keyQuotient (bWhp n_max) u.val
     (dict u = none ↔ ∀ loc < fs.bktCount b, fs.quotArr (fs.physSlot n_max b loc) ≠ q) ∧
     (∀ v, dict u = some v ↔
       ∃ loc < fs.bktCount b,
         fs.quotArr (fs.physSlot n_max b loc) = q ∧
         fs.valArr (fs.physSlot n_max b loc) = v)) := by
  dsimp only
  set b := feistelBucket (bWhp n_max) (bktHash c U n_max θ₁) u.val
  have hb : b < numBucketsWhp n_max := feistelBucket_lt (bWhp n_max) _ u.val
  have hbc := hcnt b hb
  have hba := hadj b hb
  have hnone : (∀ i, fb b ≤ i → i < fb (b + 1) → qArr i ≠ keyQuotient (bWhp n_max) u.val) ↔
      (∀ loc < fs.bktCount b,
        fs.quotArr (fs.physSlot n_max b loc) ≠ keyQuotient (bWhp n_max) u.val) :=
    ⟨fun h loc hl => (hqv b hb loc hl).1.symm ▸ h (fb b + loc) (by omega) (by omega),
     fun h i hlo hhi => by
       have := h (i - fb b) (by omega)
       rwa [(hqv b hb (i - fb b) (by omega)).1, Nat.add_sub_of_le hlo] at this⟩
  have hsome (v : ℕ) : (∃ i, fb b ≤ i ∧ i < fb (b + 1) ∧
        qArr i = keyQuotient (bWhp n_max) u.val ∧ vArr i = v) ↔
      (∃ loc < fs.bktCount b,
        fs.quotArr (fs.physSlot n_max b loc) = keyQuotient (bWhp n_max) u.val ∧
        fs.valArr (fs.physSlot n_max b loc) = v) :=
    ⟨fun ⟨i, hlo, hhi, hqe, hve⟩ => ⟨i - fb b, by omega,
      by rw [(hqv b hb _ (by omega)).1, Nat.add_sub_of_le hlo, hqe],
      by rw [(hqv b hb _ (by omega)).2, Nat.add_sub_of_le hlo, hve]⟩,
     fun ⟨loc, hl, hqe, hve⟩ => ⟨fb b + loc, by omega, by omega,
      (hqv b hb loc hl).1.symm.trans hqe, (hqv b hb loc hl).2.symm.trans hve⟩⟩
  simp only [hnone, hsome]

/-- `fastToCsr` converts any `ValidFastState` into a `ValidCsrState` preserving global `(q, v)`
bounds. -/
theorem ValidFastState.fastToCsr_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict) :
    let csr := fastToCsr n_max fs
    ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict ∧
    (∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1) := by
  obtain ⟨hfb0, hfb_adj, hfb_sum, -⟩ := buildFbStart_spec (numBucketsWhp n_max) fs.bktCount
  set fb := buildFbStart (numBucketsWhp n_max) fs.bktCount with hfb_def
  obtain ⟨hp_lt, hp_inj⟩ := hv.physSlot_lt_and_inj
  have hsum_le : fb (numBucketsWhp n_max) ≤ n_max := by
    rw [hfb_sum _ le_rfl]
    let S := (range (numBucketsWhp n_max)).sigma fun b => range (fs.bktCount b)
    have hcard_S : #S = ∑ b ∈ range (numBucketsWhp n_max), fs.bktCount b := by
      simp [S, Finset.card_sigma]
    let fSlot : (b : ℕ) × ℕ → ℕ := fun x => fs.physSlot n_max x.1 x.2
    have hinj_S : Set.InjOn fSlot S := by
      rintro ⟨bx, lx⟩ hx ⟨by_, ly⟩ hy heq
      rw [mem_coe, mem_sigma, mem_range, mem_range] at hx hy
      obtain ⟨rfl, rfl⟩ := hp_inj bx hx.1 lx hx.2 by_ hy.1 ly hy.2 heq
      rfl
    have hsub : S.image fSlot ⊆ range n_max :=
      image_subset_iff.mpr fun x hx =>
        let ⟨hb, hl⟩ := mem_sigma.mp hx
        mem_range.mpr (hp_lt x.1 (mem_range.mp hb) x.2 (mem_range.mp hl))
    calc ∑ b ∈ range (numBucketsWhp n_max), fs.bktCount b = #S := hcard_S.symm
      _ = #(S.image fSlot) := (card_image_of_injOn hinj_S).symm
      _ ≤ #(range n_max) := card_le_card hsub
      _ = n_max := card_range n_max
  -- The physical slot of a live coordinate `(b, loc)` is active and targets `fb b + loc`.
  have hact_fwd : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
      fastToCsrAct n_max fs (fs.physSlot n_max b loc) = true ∧
      fastToCsrDest n_max fs (fs.physSlot n_max b loc) = fb b + loc := by
    intro b hb loc hloc
    dsimp only [FastState.physSlot, fastToCsrAct, fastToCsrDest]
    rw [← hfb_def]
    by_cases hlt : loc < capFrontWhp n_max
    · have hcf_pos : 0 < capFrontWhp n_max := by omega
      obtain ⟨hdiv, hmod⟩ := mul_add_divmod (b := b) hlt
      simp [hlt, mul_add_lt_mul_of_lt hb hlt, hcf_pos, hdiv, hmod, hb, hloc]
    · have hk : loc - capFrontWhp n_max < fs.bktCount b - capFrontWhp n_max := by omega
      obtain ⟨hbp_lt, hown⟩ := hv.backPtr_valid b hb _ hk
      have hk_cb : loc - capFrontWhp n_max < capBackWhp n_max := by
        have := hv.bktCount_le b hb
        unfold totalLocalCoordsWhp at this
        omega
      obtain ⟨hdiv, hmod⟩ := mul_add_divmod (b := b) hk_cb
      simp only [hlt, ↓reduceIte, Nat.add_sub_cancel_left, hbp_lt, hown, hdiv, hmod, hb, true_and,
        and_true, Nat.not_lt.mpr (Nat.le_add_right _ _), show 0 < capBackWhp n_max by omega,
        decide_eq_true_eq]
      omega
  -- Conversely, every active slot is the physical slot of a live coordinate.
  have hact_bwd : ∀ p, fastToCsrAct n_max fs p = true →
      ∃ b < numBucketsWhp n_max, ∃ loc < fs.bktCount b, p = fs.physSlot n_max b loc := by
    intro p hact
    dsimp only [fastToCsrAct] at hact
    split_ifs at hact with hp_ft hcf_pos hcond
    · rw [decide_eq_true_eq] at hact
      refine ⟨_, hact.1, _, hact.2, ?_⟩
      rw [FastState.physSlot, ite_eq_left (Nat.mod_lt p hcf_pos), mul_comm]
      exact (Nat.div_add_mod p _).symm
    · rw [decide_eq_true_eq] at hact
      refine ⟨_, hact.1, _, hact.2.1, ?_⟩
      rw [FastState.physSlot, ite_eq_right (by omega), Nat.add_sub_cancel_left, hact.2.2]
      omega
  have hdest_inj : ∀ s₁ < n_max, ∀ s₂ < n_max, fastToCsrAct n_max fs s₁ = true →
      fastToCsrAct n_max fs s₂ = true →
      fastToCsrDest n_max fs s₁ = fastToCsrDest n_max fs s₂ → s₁ = s₂ := by
    intro s₁ _ s₂ _ ha₁ ha₂ hd_eq
    obtain ⟨b₁, hb₁, l₁, hl₁, rfl⟩ := hact_bwd s₁ ha₁
    obtain ⟨b₂, hb₂, l₂, hl₂, rfl⟩ := hact_bwd s₂ ha₂
    rw [(hact_fwd b₁ hb₁ l₁ hl₁).2, (hact_fwd b₂ hb₂ l₂ hl₂).2] at hd_eq
    obtain ⟨rfl, rfl⟩ := fb_offset_inj hfb_adj hb₁ hl₁ hb₂ hl₂ hd_eq
    rfl
  obtain ⟨hplaced, hqv'⟩ := permuteByTarget_spec hdest_inj hv.qv_global
  dsimp only [fastToCsr]
  rw [← hfb_def]
  set q' := (permuteByTarget n_max (fastToCsrDest n_max fs) (fastToCsrAct n_max fs) fs.quotArr
    fs.valArr).1
  set v' := (permuteByTarget n_max (fastToCsrDest n_max fs) (fastToCsrAct n_max fs) fs.quotArr
    fs.valArr).2
  have hqv_eq : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
      q' (fb b + loc) = fs.quotArr (fs.physSlot n_max b loc) ∧
      v' (fb b + loc) = fs.valArr (fs.physSlot n_max b loc) := fun b hb loc hloc => by
    obtain ⟨ha, hd⟩ := hact_fwd b hb loc hloc
    exact hd ▸ hplaced (fs.physSlot n_max b loc) (hp_lt b hb loc hloc) ha
  dsimp only [ValidCsrState]
  refine ⟨⟨hfb0, fun b hb => by rw [hfb_adj b hb]; exact Nat.le_add_right _ _, hsum_le,
    ?_, ?_, ?_⟩, hqv'⟩
  · intro b hb i hlo hhi
    rw [hfb_adj b hb] at hhi
    obtain ⟨hq_e, hv_e⟩ := hqv_eq b hb (i - fb b) (by omega)
    obtain ⟨hu, hfb_u, hkq_u, hv_lt⟩ := hv.active_item b hb (i - fb b) (by omega)
    dsimp only [FastState.keyValAt] at hu hfb_u hkq_u
    rw [← Nat.add_sub_of_le hlo, hq_e, hv_e]
    exact ⟨hu, hfb_u, hkq_u, (hv.qv_global _).1, hv_lt⟩
  · intro b hb i j hloi hhii hloj hhij hq_eq
    rw [hfb_adj b hb] at hhii hhij
    rw [← Nat.add_sub_of_le hloi, ← Nat.add_sub_of_le hloj,
      (hqv_eq b hb _ (by omega)).1, (hqv_eq b hb _ (by omega)).1] at hq_eq
    have := hv.quot_inj b hb _ (by omega) _ (by omega) hq_eq
    omega
  · intro u
    exact (csr_fast_dict_map_iff (fun b hb => by rw [hfb_adj b hb, Nat.add_sub_cancel_left])
      (fun b hb => by rw [hfb_adj b hb]; exact Nat.le_add_right _ _)
      (fun b hb loc hl => ⟨(hqv_eq b hb loc hl).1.symm, (hqv_eq b hb loc hl).2.symm⟩) u).mpr
      (hv.dict_map u)

theorem totalLocalCoordsWhp_le_three_mul {n_max : ℕ} :
    totalLocalCoordsWhp n_max ≤ 3 * (slabScale n_max) ^ 12 := by
  have hcf_le : capFrontWhp n_max ≤ 2 * (slabScale n_max) ^ 12 :=
    (Nat.sub_le _ _).trans (Nat.div_le_of_le_mul
      (by linarith [n_max_le_two_mul_numBuckets_scale_pow12 n_max]))
  have hcb_le : capBackWhp n_max ≤ (slabScale n_max) ^ 12 := by
    calc capBackWhp n_max = 2 * (slabScale n_max) ^ 11 := rfl
      _ ≤ slabScale n_max * (slabScale n_max) ^ 11 :=
        Nat.mul_le_mul_right _ (two_le_slabScale n_max)
      _ = (slabScale n_max) ^ 12 := by ring
  unfold totalLocalCoordsWhp
  omega

private theorem buildBucketSlice_spec {c U n_max : ℕ} (hth : whpThreshold c ≤ n_max)
    (θ : SeedWhp c U n_max) (quotArr : ℕ → ℕ) (backPtr : ℕ → ℕ → ℕ) (b salt X : ℕ)
    (hX : X ≤ 3 * (slabScale n_max) ^ 12) :
    let fpFn : ℕ → ℕ := fun loc =>
      let cf := capFrontWhp n_max
      let p := if loc < cf then b * cf + loc else numBucketsWhp n_max * cf + backPtr b (loc - cf)
      let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b (quotArr p)
      if hs : salt < sMaxWhp c n_max then
        if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
      else 0
    (∀ l₁ < X, ∀ l₂ < X, fpFn l₁ = fpFn l₂ → l₁ = l₂) →
    ∀ k ≤ X,
      ∃ m,
        ValidWhpSlice n_max k (buildBucketSlice c U n_max θ quotArr backPtr b salt k) m ∧
        SliceMapRel fpFn (fun _ => True) k m := by
  intro fpFn hinj k hk
  induction k with
  | zero =>
    exact ⟨fun _ => none, validWhpSlice_zero _ 0 _,
      SliceMapRel.empty_of_not _ _ 0 fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨m, hvm, hrel⟩ := ih (Nat.le_of_succ_le hk)
    have hk_ins : k ≤ 8 * (slabScale n_max) ^ 12 := by omega
    have hfp_lt : fpFn k < 2 ^ fpBitsWhp n_max := fpOfSaltOpt_lt c U n_max salt _ θ.fp
    have hk_val : k < 2 ^ valLaneBitsWhp n_max := by
      rw [two_pow_valLaneBitsWhp]; omega
    have hins := hvm.insert_spec hth hk_ins hfp_lt hk_val
    refine ⟨Function.update m (fpFn k) (some k), hins.2, ⟨fun fp => ?_, fun fp loc => ?_⟩⟩
    · by_cases hfp : fp = fpFn k
      · simp only [hfp, Function.update_self, reduceCtorEq, false_iff, not_forall, not_not]
        exact ⟨k, Nat.lt_succ_self k, trivial, rfl⟩
      · rw [Function.update_of_ne hfp, hrel.1 fp]
        exact ⟨fun hall loc hlt _ => (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim
            (fun h => hall loc h trivial) fun e => e ▸ Ne.symm hfp,
          fun hall loc hlt _ => hall loc (Nat.lt_succ_of_lt hlt) trivial⟩
    · by_cases hfp : fp = fpFn k
      · simp only [hfp, Function.update_self, Option.some.injEq]
        exact ⟨fun h => ⟨h ▸ Nat.lt_succ_self k, trivial, congrArg fpFn h.symm⟩,
          fun ⟨hlt, _, heq⟩ => (hinj loc (hlt.trans_le hk) k (Nat.lt_of_succ_le hk) heq).symm⟩
      · rw [Function.update_of_ne hfp, hrel.2 fp loc]
        exact ⟨fun ⟨hlt, _, heq⟩ => ⟨Nat.lt_succ_of_lt hlt, trivial, heq⟩,
          fun ⟨hlt, _, heq⟩ => ⟨(Nat.lt_succ_iff_lt_or_eq.mp hlt).resolve_right
            fun e => hfp (heq.symm.trans (congrArg fpFn e)), trivial, heq⟩⟩

/-- Under `GoodSeedOnState`, every bucket's backyard overflow fits within `capBackWhp n_max`, total
bucket load fits within `totalLocalCoordsWhp n_max`, and total backyard occupancy fits within
`poolSizeWhp n_max`. -/
theorem csrToFast_bounds_of_good {c U V n_max : ℕ}
    (hth : whpThreshold c ≤ n_max)
    {θ : SeedWhp c U n_max} {csr : CsrState} {dict : Dictionary.State U}
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict)
    (hgood : GoodSeedOnState c U n_max θ dict) :
    let M := numBucketsWhp n_max
    let cf := capFrontWhp n_max
    let cb := capBackWhp n_max
    let bp := buildBackPrefix M cf csr.fbStart
    (∀ b < M,
      (csr.fbStart (b + 1) - csr.fbStart b) - cf < cb ∧
      csr.fbStart (b + 1) - csr.fbStart b ≤ totalLocalCoordsWhp n_max) ∧
    bp M ≤ poolSizeWhp n_max := by
  obtain ⟨hcard_b, hcard_dom⟩ := hcsr.bucket_and_dom_card
  obtain ⟨_, _, hfbM_le, _, _, _⟩ := hcsr
  obtain ⟨_, _, hbp_sum, _⟩ := backPrefix_spec (numBucketsWhp n_max) (capFrontWhp n_max)
    csr.fbStart
  let X_fin : Fin (numBucketsWhp n_max) → ℕ :=
    fun b => csr.fbStart (b.val + 1) - csr.fbStart b.val
  have hsum_X : ∑ b : Fin (numBucketsWhp n_max), X_fin b = csr.fbStart (numBucketsWhp n_max) := by
    rw [← hcard_dom, card_eq_sum_card_fiberwise (t := univ)
      (f := fun u => (⟨_, feistelBucket_lt (bWhp n_max) (bktHash c U n_max θ.bkt) u.val⟩ :
        Fin (numBucketsWhp n_max))) fun _ _ => mem_univ _]
    exact Fintype.sum_congr _ _ fun b => by simp [X_fin, ← hcard_b b, Fin.ext_iff]
  obtain ⟨hback_lt_cb, _, hpool_le⟩ := sum_sub_capFront_le_poolSize hth X_fin
    (hsum_X.trans_le hfbM_le)
    (fun b => by simpa only [hcard_b b, hcard_dom, ← hsum_X] using (hgood.2.1 b).1)
    (fun b => by simpa only [hcard_b b, hcard_dom, ← hsum_X] using (hgood.2.1 b).2)
  refine ⟨fun b hb => ?_, ?_⟩
  · have hcb := hback_lt_cb ⟨b, hb⟩
    dsimp only [X_fin] at hcb
    exact ⟨hcb, by unfold totalLocalCoordsWhp; omega⟩
  · rwa [hbp_sum _ le_rfl, ← Fin.sum_univ_eq_sum_range (fun b => (csr.fbStart (b + 1) -
      csr.fbStart b) - capFrontWhp n_max)]

/-! ### Field equations of `csrToFast` -/

section CsrToFastFields

variable {c U n_max : ℕ} {θ : SeedWhp c U n_max} {csr : CsrState} {salts : ℕ → ℕ} {b : ℕ}

private theorem csrToFast_locState {loc : ℕ} (hb : b < numBucketsWhp n_max)
    (hloc : loc < (csrToFast c U n_max θ csr salts).bktCount b) :
    (csrToFast c U n_max θ csr salts).locState b loc = 1 :=
  ite_eq_left ⟨hb, hloc⟩

private theorem csrToFast_bktSalt (hb : b < numBucketsWhp n_max) :
    (csrToFast c U n_max θ csr salts).bktSalt b = salts b :=
  ite_eq_left hb

private theorem csrToFast_backPtr {k : ℕ} (hb : b < numBucketsWhp n_max)
    (hk : k < (csrToFast c U n_max θ csr salts).bktCount b - capFrontWhp n_max) :
    (csrToFast c U n_max θ csr salts).backPtr b k =
      buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart b + k :=
  ite_eq_left ⟨hb, hk⟩

private theorem csrToFast_poolFreeStack {j : ℕ}
    (hj : j < (csrToFast c U n_max θ csr salts).poolFreeTop) :
    (csrToFast c U n_max θ csr salts).poolFreeStack j =
      buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart
        (numBucketsWhp n_max) + j :=
  ite_eq_left hj

private theorem csrToFast_liveSlice (hb : b < numBucketsWhp n_max) :
    let fs := csrToFast c U n_max θ csr salts
    fs.slices (fs.liveSliceIdx b) =
      buildBucketSlice c U n_max θ fs.quotArr fs.backPtr b (salts b) (fs.bktCount b) := by
  simp [csrToFast, FastState.liveSliceIdx, hb]

private theorem csrToFast_poolOwner {poolIdx : ℕ}
    (hlt : poolIdx < buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart
      (numBucketsWhp n_max)) :
    let bp := buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart
    let b' := csrBucketOfIdx bp poolIdx (numBucketsWhp n_max)
    (csrToFast c U n_max θ csr salts).poolOwner poolIdx =
      b' * capBackWhp n_max + (poolIdx - bp b') :=
  ite_eq_left hlt

end CsrToFastFields

/-- `trySelfHeal` preserves `ValidWhpState` and, whenever `GoodSeedOnState c U n_max θ dict` holds,
produces a clean `.fast` state (`Buf[0] = emptyBufTrie`, `Buf[1] = emptyBufTrie`, `epochClock = 0`,
`rebStage = 5`). -/
theorem trySelfHeal_spec {c U V n_max : ℕ} (hth : whpThreshold c ≤ n_max)
    {θ : SeedWhp c U n_max} {csr : CsrState} {dict : State U}
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict)
    (hqv : ∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1) :
    let st' := trySelfHeal c U n_max θ csr
    ValidWhpState c U V n_max θ st' dict ∧
    (GoodSeedOnState c U n_max θ dict →
      ∃ fs', st' = .fast fs' ∧
        fs'.buf 0 = emptyBufTrie ∧
        fs'.buf 1 = emptyBufTrie ∧
        fs'.curEp = 0 ∧
        fs'.epochClock = 0 ∧
        fs'.rebStage = 5) := by
  have hchk := checkGoodSeedOnState_spec hcsr
  dsimp only [trySelfHeal]
  rcases hres : checkGoodSeedOnState c U n_max θ csr with ⟨ok, salts⟩
  rw [hres] at hchk
  cases ok
  · exact ⟨⟨hth, hcsr, hqv⟩, fun hgood => absurd (hchk.1.mpr hgood) (by decide)⟩
  refine ⟨?_, fun _ => ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hsalts := hchk.2 rfl
  obtain ⟨hbnd, htotalBack_le⟩ := csrToFast_bounds_of_good hth hcsr (hchk.1.mp rfl)
  obtain ⟨hfb0, hadj, hfbM_le, hvalid_i, hinj_q, hmap⟩ := hcsr
  obtain ⟨hbp0, hbp_adj, hbp_sum, hbp_mono⟩ :=
    backPrefix_spec (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart
  set bp := buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart with hbp_def
  set fs := csrToFast c U n_max θ csr salts
  have hcnt : ∀ b < numBucketsWhp n_max, fs.bktCount b = csr.fbStart (b + 1) - csr.fbStart b :=
    fun _ hb => ite_eq_left hb
  have hbp_lt : ∀ b < numBucketsWhp n_max, ∀ k < fs.bktCount b - capFrontWhp n_max,
      bp b + k < bp (b + 1) ∧ bp (b + 1) ≤ bp (numBucketsWhp n_max) :=
    fun b hb k hk => ⟨by rw [hbp_adj b hb, ← hcnt b hb]; omega, hbp_mono _ _ hb le_rfl⟩
  have hbp_inj : ∀ b₁ < numBucketsWhp n_max, ∀ k₁ < fs.bktCount b₁ - capFrontWhp n_max,
      ∀ b₂ < numBucketsWhp n_max, ∀ k₂ < fs.bktCount b₂ - capFrontWhp n_max,
      fs.backPtr b₁ k₁ = fs.backPtr b₂ k₂ → b₁ = b₂ ∧ k₁ = k₂ := by
    intro b₁ hb₁ k₁ hk₁ b₂ hb₂ k₂ hk₂ heq
    rw [csrToFast_backPtr hb₁ hk₁, csrToFast_backPtr hb₂ hk₂] at heq
    exact fb_offset_inj hbp_adj hb₁ (hcnt _ hb₁ ▸ hk₁) hb₂ (hcnt _ hb₂ ▸ hk₂) heq
  let bktCnt : ℕ → ℕ := fun b =>
    if b < numBucketsWhp n_max then csr.fbStart (b + 1) - csr.fbStart b else 0
  let backPtr : ℕ → ℕ → ℕ := fun b k =>
    if b < numBucketsWhp n_max ∧ k < bktCnt b - capFrontWhp n_max then bp b + k else 0
  let B (i : ℕ) := csrBucketOfIdx csr.fbStart i (numBucketsWhp n_max)
  let dest (i : ℕ) :=
    let loc := i - csr.fbStart (B i)
    if loc < capFrontWhp n_max then B i * capFrontWhp n_max + loc
    else numBucketsWhp n_max * capFrontWhp n_max + backPtr (B i) (loc - capFrontWhp n_max)
  have hdest_eq (i : ℕ) : dest i = fs.physSlot n_max (B i) (i - csr.fbStart (B i)) := rfl
  have hdest_inj : ∀ i₁ < n_max, ∀ i₂ < n_max,
      decide (i₁ < csr.fbStart (numBucketsWhp n_max)) = true →
      decide (i₂ < csr.fbStart (numBucketsWhp n_max)) = true →
      dest i₁ = dest i₂ → i₁ = i₂ := by
    intro i₁ _ i₂ _ ha₁ ha₂ hd_eq
    obtain ⟨hb₁, hlo₁, hhi₁⟩ := csrBucketOfIdx_spec hfb0 hadj _ le_rfl i₁ (of_decide_eq_true ha₁)
    obtain ⟨hb₂, hlo₂, hhi₂⟩ := csrBucketOfIdx_spec hfb0 hadj _ le_rfl i₂ (of_decide_eq_true ha₂)
    obtain ⟨hB, hl⟩ := FastState.physSlot_inj hbp_inj hb₁
      (by dsimp only [B]; rw [hcnt _ hb₁]; omega) hb₂
      (by dsimp only [B]; rw [hcnt _ hb₂]; omega) hd_eq
    dsimp only [B] at hl hB
    rw [hB] at hl hlo₁
    omega
  obtain ⟨hplaced, hqv'⟩ := permuteByTarget_spec hdest_inj hqv
  have hqv_at : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
      fs.quotArr (fs.physSlot n_max b loc) = csr.qArr (csr.fbStart b + loc) ∧
      fs.valArr (fs.physSlot n_max b loc) = csr.vArr (csr.fbStart b + loc) := by
    intro b hb loc hloc
    rw [hcnt b hb] at hloc
    have hi_hi : csr.fbStart b + loc < csr.fbStart (b + 1) := by omega
    have hi_N := hi_hi.trans_le (fbStart_mono_of_adj hadj _ (numBucketsWhp n_max) hb le_rfl)
    have hd : dest (csr.fbStart b + loc) = fs.physSlot n_max b loc := by
      rw [hdest_eq]
      simp only [B, csrBucketOfIdx_eq_of_in_range hfb0 hadj hb (by omega) hi_hi,
        Nat.add_sub_cancel_left]
    exact hd ▸ hplaced _ (hi_N.trans_le hfbM_le) (decide_eq_true hi_N)
  have hX3 : ∀ b < numBucketsWhp n_max, fs.bktCount b ≤ 3 * (slabScale n_max) ^ 12 := fun b hb =>
    (hcnt b hb ▸ (hbnd b hb).2).trans totalLocalCoordsWhp_le_three_mul
  have hfp_inj : ∀ b < numBucketsWhp n_max, ∀ l₁ < fs.bktCount b, ∀ l₂ < fs.bktCount b,
      fs.fpAt c U n_max θ (salts b) b l₁ = fs.fpAt c U n_max θ (salts b) b l₂ → l₁ = l₂ := by
    intro b hb
    obtain ⟨hs_b, hinj_b⟩ := hsalts ⟨b, hb⟩
    have hkey : ∀ l < fs.bktCount b, ∃ u ∈ (Dictionary.dom dict).filter
        (fun u => feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b),
        fs.fpAt c U n_max θ (salts b) b l = fpHash c U n_max θ.fp ⟨salts b, hs_b⟩ u ∧
        keyQuotient (bWhp n_max) u.val = csr.qArr (csr.fbStart b + l) := fun l hl => by
      have hp := hvalid_i b hb (csr.fbStart b + l) (by omega) (by rw [hcnt b hb] at hl; omega)
      let u : Fin U := ⟨feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b
        (csr.qArr (csr.fbStart b + l)), hp.1⟩
      have hkv : fs.keyValAt c U n_max θ.bkt b l = u.val := by
        rw [FastState.keyValAt, (hqv_at b hb l hl).1]
      refine ⟨u, mem_filter.mpr ⟨Dictionary.mem_dom_iff.mpr ⟨_, ((hmap u).2 _).mpr
        ⟨csr.fbStart b + l, by rw [hp.2.1]; omega,
         by rw [hp.2.1]; rw [hcnt b hb] at hl; omega, hp.2.2.1.symm, rfl⟩⟩, hp.2.1⟩,
        by simp only [FastState.fpAt, hs_b, hkv, u.isLt, ↓reduceDIte], hp.2.2.1⟩
    intro l₁ hl₁ l₂ hl₂ hfp_eq
    obtain ⟨u₁, hm₁, hf₁, hq₁⟩ := hkey l₁ hl₁
    obtain ⟨u₂, hm₂, hf₂, hq₂⟩ := hkey l₂ hl₂
    obtain rfl := hinj_b hm₁ hm₂ (hf₁.symm.trans (hfp_eq.trans hf₂))
    rw [hcnt b hb] at hl₁ hl₂
    have := hinj_q b hb _ _ (by omega) (by omega) (by omega) (by omega) (hq₁.symm.trans hq₂)
    omega
  have hinL : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
      inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true :=
    fun b hb loc hloc => by rw [csrToFast_locState hb hloc]; rfl
  refine
    { hth := hth
      curEp_or := Or.inl rfl
      epochClock_lt := Nat.pow_pos (slabScale_pos n_max)
      rebStage_le := le_rfl
      rebCollision_zero := rfl
      qv_global := hqv'
      bktCount_le := fun b hb => hcnt b hb ▸ (hbnd b hb).2
      bktCount_ge_zero := fun b hb => ite_eq_right (Nat.not_lt.mpr hb)
      locState_active := fun b hb loc hloc => by
        rw [csrToFast_locState hb hloc]
        exact ⟨le_rfl, by decide⟩
      locState_inactive := fun b loc hnot => ite_eq_right hnot
      active_item := fun b hb loc hloc => by
        obtain ⟨hq_e, hv_e⟩ := hqv_at b hb loc hloc
        have hp := hvalid_i b hb (csr.fbStart b + loc) (by omega) (by rw [hcnt b hb] at hloc; omega)
        dsimp only [FastState.keyValAt]
        rw [hq_e, hv_e]
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩
      quot_inj := fun b hb l₁ hl₁ l₂ hl₂ hqe => by
        rw [(hqv_at b hb l₁ hl₁).1, (hqv_at b hb l₂ hl₂).1] at hqe
        rw [hcnt b hb] at hl₁ hl₂
        have := hinj_q b hb _ _ (by omega) (by omega) (by omega) (by omega) hqe
        omega
      dict_map := fun u => (csr_fast_dict_map_iff hcnt hadj hqv_at u).mp (hmap u)
      poolFreeTop_le := Nat.sub_le _ _
      backPtr_valid := fun b hb k hk => by
        obtain ⟨hhi, hle⟩ := hbp_lt b hb k hk
        have hb_idx := csrBucketOfIdx_eq_of_in_range hbp0
          (fun x hx => hbp_mono _ _ (Nat.le_succ x) hx) hb (Nat.le_add_right _ _) hhi
        rw [csrToFast_backPtr hb hk, ← hbp_def, csrToFast_poolOwner (hhi.trans_le hle)]
        rw [hb_idx, Nat.add_sub_cancel_left]
        exact ⟨by omega, rfl⟩
      freeStack_lt := fun j hj => by
        rw [csrToFast_poolFreeStack hj, ← hbp_def]
        exact Nat.add_lt_of_lt_sub' hj
      backPtr_inj := hbp_inj
      freeStack_inj := fun j₁ hj₁ j₂ hj₂ heq => by
        rw [csrToFast_poolFreeStack hj₁, csrToFast_poolFreeStack hj₂] at heq
        exact Nat.add_left_cancel heq
      back_free_disj := fun b hb k hk j hj => by
        rw [csrToFast_backPtr hb hk, csrToFast_poolFreeStack hj, ← hbp_def]
        have := hbp_lt b hb k hk
        omega
      pool_conservation := by
        rw [Finset.sum_congr rfl fun b hb => by rw [hcnt b (mem_range.mp hb)],
          ← hbp_sum (numBucketsWhp n_max) le_rfl]
        exact Nat.sub_add_cancel htotalBack_le
      roles_valid := fun _ _ => ⟨Nat.zero_lt_succ 2, Nat.one_lt_succ_succ 1, Nat.zero_ne_one⟩
      bktSalt_lt := fun b hb => csrToFast_bktSalt hb ▸ (hsalts ⟨b, hb⟩).1
      live_fp_inj := fun b hb l₁ hl₁ l₂ hl₂ _ _ hfp_eq =>
        hfp_inj b hb l₁ hl₁ l₂ hl₂ (by rwa [csrToFast_bktSalt hb] at hfp_eq)
      live_valid := fun b hb => by
        obtain ⟨m, hvm, hrel⟩ := buildBucketSlice_spec hth θ fs.quotArr fs.backPtr b (salts b)
          (fs.bktCount b) (hX3 b hb) (hfp_inj b hb) (fs.bktCount b) le_rfl
        rw [csrToFast_liveSlice hb, csrToFast_bktSalt hb]
        exact ⟨m, hvm, ⟨fun fp => (hrel.1 fp).trans ⟨fun hall loc hloc _ => hall loc hloc trivial,
            fun hall loc hloc _ => hall loc hloc (hinL b hb loc hloc)⟩,
          fun fp loc => (hrel.2 fp loc).trans
            ⟨fun ⟨hloc, _, heq⟩ => ⟨hloc, hinL b hb loc hloc, heq⟩,
             fun ⟨hloc, _, heq⟩ => ⟨hloc, trivial, heq⟩⟩⟩⟩
      overmars_valid := fun b hb => Or.inl ⟨rfl,
        (hX3 b hb).trans_lt (Nat.mul_lt_mul_of_pos_right (by decide)
          (Nat.pow_pos (slabScale_pos n_max)))⟩
      rKey_buf_inj := fun b₁ hb₁ l₁ hl₁ _ _ _ _ h2 _ => by
        rw [csrToFast_locState hb₁ hl₁] at h2
        exact absurd h2 (by decide)
      bufCur_valid := ⟨Nat.zero_le _, Nat.le_add_right 1 _,
        fun _ => none, validBufTrie_empty _ _,
        BufMapRel.empty_of_not _ _ _ _ _ fun b hb loc hloc => by
          rw [csrToFast_locState hb hloc]
          exact show 1 ≠ 2 + 0 by decide⟩
      bufOld_valid := ⟨fun b hb loc hloc => by
          rw [csrToFast_locState hb hloc]
          exact show 1 ≠ 2 + 1 by decide,
        validBufTrie_empty _ _, rfl, rfl⟩
      stage_valid := trivial }

/-- Convert dependent `op.Result` into homogeneous `Option ℕ` (`some`/`none` for `.query`, `none`
for updates). -/
@[expose] def opResultOpt {U : ℕ} : (op : Dynamic.Op U) → op.Result → Option ℕ
  | .query _, r => r
  | .delete _, _ => none
  | .insert _ _, _ => none

/-- `csrStepOp` preserves `ValidCsrState` and global `(q, v)` bounds while refining
`Dynamic.step`. -/
theorem csrStepOp_spec {c U V n_max : ℕ} (hnU : n_max ≤ U) (θ₁ : BktSeed c U n_max)
    {csr : CsrState} {dict : State U}
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ₁) csr dict)
    (hqv : ∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1)
    {op : Dynamic.Op U} (hvalid : Dynamic.valid V n_max dict op) :
    let (csr', res) := csrStepOp c U n_max θ₁ csr op
    ValidCsrState U V n_max (bktHash c U n_max θ₁) csr' (Dynamic.step dict op).1 ∧
    res = opResultOpt op (Dynamic.step dict op).2 ∧
    (∀ p, csr'.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr'.vArr p < max V 1) := by
  cases op with
  | query u =>
    exact ⟨hcsr, csrQuery_spec hcsr u, hqv⟩
  | delete u =>
    refine ⟨csrDelete_spec hcsr u, rfl, fun p => ?_⟩
    dsimp only [csrStepOp, csrDelete]
    split_ifs with hfnz
    · dsimp only
      rw [(csrShiftDown_apply _ _ _ _ p).1, (csrShiftDown_apply _ _ _ _ p).2]
      split_ifs <;> exact hqv _
    · exact hqv p
  | insert u v =>
    refine ⟨csrInsert_spec hnU hcsr hvalid, rfl, fun p => ?_⟩
    dsimp only [csrStepOp, csrInsert]
    set b := feistelBucket (bWhp n_max) (bktHash c U n_max θ₁) u.val
    split_ifs with hfnz
    · dsimp only
      by_cases hp : p = csrScanRange csr.qArr (csr.fbStart b) (keyQuotient (bWhp n_max) u.val)
          (csr.fbStart (b + 1) - csr.fbStart b) - 1
      · subst hp; simp [(hqv _).1, hvalid.2.trans_le (le_max_left V 1)]
      · simp [hp, (hqv p).1, (hqv p).2]
    · dsimp only
      set hi := csr.fbStart (feistelBucket (bWhp n_max) (bktHash c U n_max θ₁) u.val + 1)
      by_cases hp : p = hi
      · subst hp
        simp only [Function.update_self]
        refine ⟨?_, hvalid.2.trans_le (le_max_left V 1)⟩
        unfold keyQuotient
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, quotBitsWhp_add_bWhp hnU]
        exact u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
      · simp only [Function.update_of_ne hp]
        have hmono := fbStart_mono_of_adj hcsr.2.1
        have hhi_le : hi ≤ csr.fbStart (numBucketsWhp n_max) :=
          hmono _ _ (Nat.succ_le_of_lt (feistelBucket_lt _ _ _)) le_rfl
        have hcnt_le : csr.fbStart (numBucketsWhp n_max) - hi ≤
            csr.fbStart (numBucketsWhp n_max) := Nat.sub_le _ _
        rw [(csrShiftUp_apply _ _ hcnt_le _ _ p).1, (csrShiftUp_apply _ _ hcnt_le _ _ p).2]
        split_ifs <;> exact hqv _

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
