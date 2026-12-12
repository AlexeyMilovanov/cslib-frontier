/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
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
# Pure Deamortized WHP Succinct Dynamic Dictionary: State and Fast Transitions

This module defines `FastState`, `WhpDictState`, `emptyFastState`, `whpInitPure`, and the pure
fast-mode lookup, update, Overmars background rebuild, and global `epochTick` transitions of the
with-high-probability succinct dynamic dictionary.

## Main definitions

* `Cslib.DataStructure.Dictionary.SuccinctWhp.FastState`, `WhpDictState`, `emptyFastState`,
  `whpInitPure`: state types and initial states.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.fastQuery`, `fastDelete`, `fastInsert`,
  `overmarsStep`, `epochTick`, `fastStepPure`: pure fast-branch operations and background ticks.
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

/-- `rebScanSteps` preserves `epochClock`, `curEp`, `buf`, `rebStage`, dirty-queue metadata,
`rebCandSalt`, and `bktCount`. -/
theorem rebScanSteps_meta (c U n_max b : ℕ) (θ : SeedWhp c U n_max) :
    ∀ (k : ℕ) (s : FastState),
      (rebScanSteps c U n_max θ b k s).epochClock = s.epochClock ∧
      (rebScanSteps c U n_max θ b k s).curEp = s.curEp ∧
      (rebScanSteps c U n_max θ b k s).buf = s.buf ∧
      (rebScanSteps c U n_max θ b k s).rebStage = s.rebStage ∧
      (rebScanSteps c U n_max θ b k s).dirtyCount = s.dirtyCount ∧
      (rebScanSteps c U n_max θ b k s).dirtyIdx = s.dirtyIdx ∧
      (rebScanSteps c U n_max θ b k s).dirtyBuckets = s.dirtyBuckets ∧
      (rebScanSteps c U n_max θ b k s).rebCandSalt = s.rebCandSalt ∧
      (rebScanSteps c U n_max θ b k s).bktCount = s.bktCount
  | 0, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | k + 1, s => by
    dsimp only [rebScanSteps]
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (s.slices (s.rebSliceIdx b)) (s.fpAt c U n_max θ s.rebCandSalt b s.rebScanCursor) <;>
        exact rebScanSteps_meta c U n_max b θ k _
    · exact rebScanSteps_meta c U n_max b θ k _

/-- `epochTickStage` preserves `curEp` and `epochClock`, and reaches `rebStage = 5` iff `fs` was
already in Stage 5 or in Stage 4 with `≤ 8` trie nodes left to clear. -/
theorem epochTickStage_clk_and_stage5 (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    {fs : FastState} (hst_le : fs.rebStage ≤ 5) :
    let fs1 := epochTickStage c U n_max θ fs
    fs1.curEp = fs.curEp ∧
    fs1.epochClock = fs.epochClock ∧
    (fs1.rebStage = 5 ↔
      fs.rebStage = 5 ∨ (fs.rebStage = 4 ∧ (fs.buf fs.oldEp).nodeAlloc ≤ 8)) := by
  dsimp only [epochTickStage]
  split_ifs with hs0 hs1 hs2 hs3 hs4
  · dsimp only [epochTickStage0]
    by_cases hlt : fs.stageCursor < (fs.buf fs.oldEp).itemAlloc
    · cases bufCheckSlot (fs.buf fs.oldEp) fs.stageCursor <;> simp [hlt, hs0] <;>
        split_ifs <;> simp
    · simp [hlt, hs0]
  · have hfin (s0 : FastState) (h1 : s0.curEp = fs.curEp) (h2 : s0.epochClock = fs.epochClock) :
        (epochTickStage1Finish s0).curEp = fs.curEp ∧
        (epochTickStage1Finish s0).epochClock = fs.epochClock ∧
        ((epochTickStage1Finish s0).rebStage = 5 ↔
          fs.rebStage = 5 ∨ (fs.rebStage = 4 ∧ (fs.buf fs.oldEp).nodeAlloc ≤ 8)) := by
      dsimp only [epochTickStage1Finish]
      split_ifs <;> simp [h1, h2, hs1]
    dsimp only [epochTickStage1]
    by_cases hlt : fs.stageCursor < (fs.buf fs.oldEp).itemAlloc
    · simp only [hlt, ↓reduceIte]
      cases bufCheckSlot (fs.buf fs.oldEp) fs.stageCursor <;> dsimp only <;>
        split_ifs <;> first | exact hfin _ rfl rfl | simp [hs1]
    · simp only [hlt, ↓reduceIte]
      exact hfin fs rfl rfl
  · dsimp only [epochTickStage2]
    split_ifs
    · have ⟨h2, h1, _, h3, _⟩ := rebScanSteps_meta c U n_max (fs.dirtyBuckets fs.dirtyIdx) θ 16 fs
      unfold epochTickStage2PostScan epochTickStage2AfterSwap epochTickStage2Swap
      split_ifs <;> simp [h1, h2, h3, hs2]
    · simp [hs2]
    · simp [hs2]
  · dsimp only [epochTickStage3]
    by_cases hlt : fs.stageCursor < (fs.buf fs.oldEp).itemAlloc
    · cases bufCheckSlot (fs.buf fs.oldEp) fs.stageCursor <;> simp [hlt, hs3] <;>
        split_ifs <;> simp
    · simp [hlt, hs3]
  · dsimp only [epochTickStage4]
    by_cases h8 : (fs.buf fs.oldEp).nodeAlloc ≤ 8 <;> simp [hs4, h8]
  · exact ⟨rfl, rfl, by simp [show fs.rebStage = 5 by omega]⟩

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

/-- Initial state of the WHP succinct dynamic dictionary. -/
@[expose] def whpInitPure (c n_max : ℕ) : WhpDictState :=
  if n_max < whpThreshold c then
    .small emptySmallState
  else
    .fast (emptyFastState n_max)


/-- Total local coordinate slots per bucket are bounded by `3 * (slabScale n_max) ^ 12`. -/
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


end Cslib.DataStructure.Dictionary.SuccinctWhp
