/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctProg
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# `LocalMeta` Doubly-Linked List Views and `Memory.Prog` Accessors

This module defines the functional views (`lmHead`, `lmPrev`, `lmNext`) of the 9 bit-packed
sub-arrays of `LocalMeta`, their `O(1)` `Memory.Prog` read/write accessors with `Realizes .exact`
certificates, the `LocalMeta`-only frame predicate `LmFrame`, and pure state-effect lemmas isolating
each updated `(b, m)` or `(b, j)` entry.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmHead`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmPrev`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmNext`: functional views of the 9 `LocalMeta`
  sub-arrays (sub-array `0` holds per-micro-bucket heads; sub-arrays `1..4` hold `prev` pointers
  indexed by `j % 4`; sub-arrays `5..8` hold `next` pointers indexed by `j % 4`).
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.readLMHeadProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeLMHeadProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.readLMPrevProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeLMPrevProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.readLMNextProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeLMNextProg`: constant-time `Memory.Prog`
  accessors and their parameter-free `*GenProg` counterparts.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.LmFrame`: frame predicate asserting that a run
  modifies only `[base + offLM, base + offGM)` and preserves `s.frontier`, `quotAt`, `valAt`, and
  `gmAt`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_readLMHeadGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_writeLMHeadGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_readLMPrevGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_writeLMPrevGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_readLMNextGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_writeLMNextGen`: `Realizes .exact`
  certificates for all `LocalMeta` accessors.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeLMHeadProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeLMMod4Prog_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeLMPrevProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.writeLMNextProg_effect`: pure state effects and
  disjoint-field frame lemmas for every `LocalMeta` write primitive.

## Implementation notes

* `lmPrev` and `lmNext` stripe the `effBucketCap n_max = 4 * numMicroPerBucket n_max` local slots of
  each bucket across four sub-arrays (`c_base + j % 4`) at row index `b * numMicroPerBucket n_max +
  j / 4`. Factoring both through `readLMMod4GenProg` / `writeLMMod4GenProg` shares the 4-way
  `j % 4` dispatch and its `Realizes .exact` proof.
* `LmFrame` mirrors `GmFrame` from `SuccinctProg.lean`, letting composite operations
  (`lmPrependProg`, `lmUnlinkProg`) chain frames across multiple writes via `LmFrame.trans`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.ExactLog Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Functional views `lmHead`, `lmPrev`, `lmNext` and index bounds -/

/-- 1-based head pointer (`0` = empty, `j + 1` = local slot `j < effBucketCap n_max`) of
micro-bucket `(b, m)` in `lm : ℕ × ℕ → ℕ`. -/
@[expose]
def lmHead (n_max : ℕ) (lm : ℕ × ℕ → ℕ) (b m : ℕ) : ℕ :=
  lm (0, b * numMicroPerBucket n_max + m)

/-- 1-based previous pointer (`0` = head of chain, `j_prev + 1` = predecessor `j_prev`) of local
slot `j < effBucketCap n_max` in bucket `b`. -/
@[expose]
def lmPrev (n_max : ℕ) (lm : ℕ × ℕ → ℕ) (b j : ℕ) : ℕ :=
  lm (1 + j % 4, b * numMicroPerBucket n_max + j / 4)

/-- 1-based next pointer (`0` = tail of chain, `j_next + 1` = successor `j_next`) of local slot
`j < effBucketCap n_max` in bucket `b`. -/
@[expose]
def lmNext (n_max : ℕ) (lm : ℕ × ℕ → ℕ) (b j : ℕ) : ℕ :=
  lm (5 + j % 4, b * numMicroPerBucket n_max + j / 4)

theorem lmHeadIdx_lt {n_max b m : ℕ}
    (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max) :
    b * numMicroPerBucket n_max + m < totalMicroBuckets n_max := by
  stride_omega [totalMicroBuckets_eq_mul n_max]

theorem lmSlotIdx_lt {n_max b j : ℕ} (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    b * numMicroPerBucket n_max + j / 4 < totalMicroBuckets n_max :=
  lmHeadIdx_lt hb (Nat.div_lt_of_lt_mul hj)

theorem fits_of_le_totalMicroBuckets {U V w₀ n_max h_space w base x : ℕ}
    (h : DictEnvGen w (mkDictParams U V w₀ n_max h_space) base)
    (hx : x ≤ totalMicroBuckets n_max) : Fits w x :=
  fits_of_le_max_n_one h (hx.trans (totalMicroBuckets_le n_max))

theorem numMicroPerBucket_le_totalMicroBuckets (n_max : ℕ) :
    numMicroPerBucket n_max ≤ totalMicroBuckets n_max := by
  rw [totalMicroBuckets_eq_mul]
  exact Nat.le_mul_of_pos_left _ (numBuckets_pos n_max)

/-! ## Section 2: Input tuple projections and `Memory.Prog` accessors -/

/-- Base address `base` in a four-field `LocalMeta` entry/query input
`(((base, b), idx), val)`. -/
abbrev lmEntryBase (d : ((ℕ × ℕ) × ℕ) × ℕ) : ℕ := d.1.1.1

/-- Bucket index `b` in a four-field `LocalMeta` entry/query input
`(((base, b), idx), val)`. -/
abbrev lmEntryBucket (d : ((ℕ × ℕ) × ℕ) × ℕ) : ℕ := d.1.1.2

/-- Slot, micro-bucket, or quotient field `idx` in `(((base, b), idx), val)`. -/
abbrev lmEntryIdx (d : ((ℕ × ℕ) × ℕ) × ℕ) : ℕ := d.1.2

/-- Base address `base` in a `LocalMeta` read input `(dp, ((base, b), idx))`. -/
abbrev lmReadBase (d : DictParams × ((ℕ × ℕ) × ℕ)) : ℕ := d.2.1.1

/-- Bucket index `b` in a `LocalMeta` read input `(dp, ((base, b), idx))`. -/
abbrev lmReadBucket (d : DictParams × ((ℕ × ℕ) × ℕ)) : ℕ := d.2.1.2

/-- Micro-bucket or slot index `idx` in a `LocalMeta` read input `(dp, ((base, b), idx))`. -/
abbrev lmReadIdx (d : DictParams × ((ℕ × ℕ) × ℕ)) : ℕ := d.2.2

/-- Base address `base` in a `LocalMeta` write/chain input `(dp, (((base, b), idx), val))`. -/
abbrev lmWriteBase (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : ℕ := d.2.1.1.1

/-- Bucket index `b` in a `LocalMeta` write/chain input `(dp, (((base, b), idx), val))`. -/
abbrev lmWriteBucket (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : ℕ := d.2.1.1.2

/-- Micro-bucket, slot index, or target quotient `idx` in a `LocalMeta` write/chain input
`(dp, (((base, b), idx), val))`. -/
abbrev lmWriteIdx (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : ℕ := d.2.1.2

/-- Payload/trailing value `val` in a `LocalMeta` write/chain input
`(dp, (((base, b), idx), val))`. -/
abbrev lmWriteVal (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : ℕ := d.2.2

/-- Bucket location `(base, b)` in a `LocalMeta` write/chain input
`(dp, (((base, b), idx), val))`. -/
abbrev lmWriteLoc (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : ℕ × ℕ := d.2.1.1

/-- Three-field head/query prefix `((base, b), idx)` in a `LocalMeta` write/chain input
`(dp, (((base, b), idx), val))`. -/
abbrev lmWriteHeadArg (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : (ℕ × ℕ) × ℕ := d.2.1

/-- Parameter-free `Memory.Prog` operation reading `lmHead n_max lm b m` at
`d = (dp, ((base, b), m))`. -/
@[expose]
def readLMHeadGenProg (d : DictParams × ((ℕ × ℕ) × ℕ)) : Memory.Prog ℕ :=
  readLMGenProg ⟨0, by decide⟩ (d.1, (lmReadBase d, lmReadBucket d * dpNumMicro d.1 + lmReadIdx d))

/-- Read `lmHead n_max lm b m` at `d = ((base, b), m)` in `Memory.Prog`. -/
@[expose]
def readLMHeadProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  readLMHeadGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem readLMHeadGenProg_mk (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) :
    readLMHeadGenProg (mkDictParams U V w n_max h_space, d) =
      readLMHeadProg U V w n_max h_space d :=
  rfl

/-- Parameter-free `Memory.Prog` operation writing `val = lmWriteVal d` to `lmHead n_max lm b m` at
`d = (dp, (((base, b), m), val))`. -/
@[expose]
def writeLMHeadGenProg (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : Memory.Prog Unit :=
  writeLMGenProg ⟨0, by decide⟩
    (d.1, ((lmWriteBase d, lmWriteBucket d * dpNumMicro d.1 + lmWriteIdx d), lmWriteVal d))

/-- Write `val = d.2` to `lmHead n_max lm b m` at `d = (((base, b), m), val)` in `Memory.Prog`. -/
@[expose]
def writeLMHeadProg (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit :=
  writeLMHeadGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem writeLMHeadGenProg_mk (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) :
    writeLMHeadGenProg (mkDictParams U V w n_max h_space, d) =
      writeLMHeadProg U V w n_max h_space d :=
  rfl

theorem clientState_readLMHeadProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readLMHeadProg U V w n_max h_space d) = s :=
  rfl

@[simp]
theorem memoryCost_readLMHeadProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readLMHeadProg U V w n_max h_space d) s = 2 :=
  rfl

@[simp]
theorem memoryCost_writeLMHeadProg (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ)
    (s : Memory.State) :
    memoryCost (writeLMHeadProg U V w n_max h_space d) s = 4 :=
  rfl

theorem clientResult_readLMHeadProg {U V w n_max h_space base b m : ℕ} (s : Memory.State)
    (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max) :
    (Memory.spec 0).clientResult s (readLMHeadProg U V w n_max h_space ((base, b), m)) =
      lmHead n_max (lmAt base U V w n_max h_space s.mem) b m := by
  simp only [readLMHeadProg, readLMHeadGenProg, p_numMicro_mk, readLMGenProg_mk]
  exact clientResult_readLMProg s (by decide) (lmHeadIdx_lt hb hm)

theorem realizes_readLMHeadGen :
    Realizes .exact readLMHeadGenProg
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w d _ => DictEnvGen w d.1 (lmReadBase d) ∧
        lmReadBucket d < numBuckets (dpNMax d.1) ∧
        lmReadIdx d < numMicroPerBucket (dpNMax d.1))
      (fun _ _ => 0) := by
  realizeDictWith [p_w_mk, lmReadBase, lmReadBucket, lmReadIdx] using
    [realizes_readLMGen ⟨0, by decide⟩]
  · obtain ⟨henv, hb, hm⟩ := h
    exact fits_of_le_totalMicroBuckets henv (le_of_lt (lmHeadIdx_lt hb hm))
  · exact h.1
  · obtain ⟨_, hb, hm⟩ := h
    exact lmHeadIdx_lt hb hm

theorem realizes_writeLMHeadGen :
    Realizes .exact writeLMHeadGenProg
      (WordEncoding.encode (α := DictParams × (((ℕ × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => DictEnvGen w d.1 (lmWriteBase d) ∧
        lmWriteBucket d < numBuckets (dpNMax d.1) ∧
        lmWriteIdx d < numMicroPerBucket (dpNMax d.1))
      (fun _ _ => 0) := by
  realizeDictWith [p_w_mk, lmWriteBase, lmWriteBucket, lmWriteIdx] using
    [realizes_writeLMGen ⟨0, by decide⟩]
  · obtain ⟨henv, hb, hm⟩ := h
    exact fits_of_le_totalMicroBuckets henv (le_of_lt (lmHeadIdx_lt hb hm))
  · exact h.1
  · obtain ⟨_, hb, hm⟩ := h
    exact lmHeadIdx_lt hb hm

/-- Parameter-free `Memory.Prog` operation reading
`lmAt (c_base + j % 4, b * numMicroPerBucket n_max + j / 4)` at `d = (dp, ((base, b), j))`. -/
@[expose]
def readLMMod4GenProg (c_base : ℕ) (hc : c_base + 3 < 9)
    (d : DictParams × ((ℕ × ℕ) × ℕ)) : Memory.Prog ℕ := do
  let idx ← pure (lmReadBucket d * dpNumMicro d.1 + lmReadIdx d / 4)
  let r ← pure (lmReadIdx d % 4)
  if r = 0 then
    readLMGenProg ⟨c_base, by omega⟩ (d.1, (lmReadBase d, idx))
  else if r = 1 then
    readLMGenProg ⟨c_base + 1, by omega⟩ (d.1, (lmReadBase d, idx))
  else if r = 2 then
    readLMGenProg ⟨c_base + 2, by omega⟩ (d.1, (lmReadBase d, idx))
  else
    readLMGenProg ⟨c_base + 3, by omega⟩ (d.1, (lmReadBase d, idx))

/-- Read `lmAt (c_base + j % 4, b * numMicroPerBucket n_max + j / 4)` at `d = ((base, b), j)`. -/
@[expose]
def readLMMod4Prog (U V w n_max h_space c_base : ℕ) (hc : c_base + 3 < 9)
    (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  readLMMod4GenProg c_base hc (mkDictParams U V w n_max h_space, d)

@[simp]
theorem readLMMod4GenProg_mk (U V w n_max h_space c_base : ℕ) (hc : c_base + 3 < 9)
    (d : (ℕ × ℕ) × ℕ) :
    readLMMod4GenProg c_base hc (mkDictParams U V w n_max h_space, d) =
      readLMMod4Prog U V w n_max h_space c_base hc d :=
  rfl

/-- Parameter-free `Memory.Prog` operation writing `val = lmWriteVal d` to
`lmAt (c_base + j % 4, b * numMicroPerBucket n_max + j / 4)` at
`d = (dp, (((base, b), j), val))`. -/
@[expose]
def writeLMMod4GenProg (c_base : ℕ) (hc : c_base + 3 < 9)
    (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : Memory.Prog Unit := do
  let idx ← pure (lmWriteBucket d * dpNumMicro d.1 + lmWriteIdx d / 4)
  let r ← pure (lmWriteIdx d % 4)
  if r = 0 then
    writeLMGenProg ⟨c_base, by omega⟩ (d.1, ((lmWriteBase d, idx), lmWriteVal d))
  else if r = 1 then
    writeLMGenProg ⟨c_base + 1, by omega⟩ (d.1, ((lmWriteBase d, idx), lmWriteVal d))
  else if r = 2 then
    writeLMGenProg ⟨c_base + 2, by omega⟩ (d.1, ((lmWriteBase d, idx), lmWriteVal d))
  else
    writeLMGenProg ⟨c_base + 3, by omega⟩ (d.1, ((lmWriteBase d, idx), lmWriteVal d))

/-- Write `val = d.2` to `lmAt (c_base + j % 4, b * numMicroPerBucket n_max + j / 4)` at
`d = (((base, b), j), val)`. -/
@[expose]
def writeLMMod4Prog (U V w n_max h_space c_base : ℕ) (hc : c_base + 3 < 9)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit :=
  writeLMMod4GenProg c_base hc (mkDictParams U V w n_max h_space, d)

@[simp]
theorem writeLMMod4GenProg_mk (U V w n_max h_space c_base : ℕ) (hc : c_base + 3 < 9)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) :
    writeLMMod4GenProg c_base hc (mkDictParams U V w n_max h_space, d) =
      writeLMMod4Prog U V w n_max h_space c_base hc d :=
  rfl

/-- Parameter-free `Memory.Prog` operation reading `lmPrev n_max lm b j` at
`d = (dp, ((base, b), j))`. -/
@[expose]
def readLMPrevGenProg (d : DictParams × ((ℕ × ℕ) × ℕ)) : Memory.Prog ℕ :=
  readLMMod4GenProg 1 (by decide) d

/-- Read `lmPrev n_max lm b j` at `d = ((base, b), j)`. -/
@[expose]
def readLMPrevProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  readLMPrevGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem readLMPrevGenProg_mk (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) :
    readLMPrevGenProg (mkDictParams U V w n_max h_space, d) =
      readLMPrevProg U V w n_max h_space d :=
  rfl

/-- Parameter-free `Memory.Prog` operation writing `val = lmWriteVal d` to `lmPrev n_max lm b j` at
`d = (dp, (((base, b), j), val))`. -/
@[expose]
def writeLMPrevGenProg (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : Memory.Prog Unit :=
  writeLMMod4GenProg 1 (by decide) d

/-- Write `val = d.2` to `lmPrev n_max lm b j` at `d = (((base, b), j), val)`. -/
@[expose]
def writeLMPrevProg (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit :=
  writeLMPrevGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem writeLMPrevGenProg_mk (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) :
    writeLMPrevGenProg (mkDictParams U V w n_max h_space, d) =
      writeLMPrevProg U V w n_max h_space d :=
  rfl

/-- Parameter-free `Memory.Prog` operation reading `lmNext n_max lm b j` at
`d = (dp, ((base, b), j))`. -/
@[expose]
def readLMNextGenProg (d : DictParams × ((ℕ × ℕ) × ℕ)) : Memory.Prog ℕ :=
  readLMMod4GenProg 5 (by decide) d

/-- Read `lmNext n_max lm b j` at `d = ((base, b), j)`. -/
@[expose]
def readLMNextProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  readLMNextGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem readLMNextGenProg_mk (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) :
    readLMNextGenProg (mkDictParams U V w n_max h_space, d) =
      readLMNextProg U V w n_max h_space d :=
  rfl

/-- Parameter-free `Memory.Prog` operation writing `val = lmWriteVal d` to `lmNext n_max lm b j` at
`d = (dp, (((base, b), j), val))`. -/
@[expose]
def writeLMNextGenProg (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : Memory.Prog Unit :=
  writeLMMod4GenProg 5 (by decide) d

/-- Write `val = d.2` to `lmNext n_max lm b j` at `d = (((base, b), j), val)`. -/
@[expose]
def writeLMNextProg (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit :=
  writeLMNextGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem writeLMNextGenProg_mk (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) :
    writeLMNextGenProg (mkDictParams U V w n_max h_space, d) =
      writeLMNextProg U V w n_max h_space d :=
  rfl

theorem clientState_readLMMod4Prog (U V w n_max h_space c_base : ℕ) (hc : c_base + 3 < 9)
    (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readLMMod4Prog U V w n_max h_space c_base hc d) = s := by
  simp only [readLMMod4Prog, readLMMod4GenProg, pure_bind]
  split_ifs <;> rfl

theorem clientState_readLMPrevProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readLMPrevProg U V w n_max h_space d) = s :=
  clientState_readLMMod4Prog U V w n_max h_space 1 (by decide) d s

theorem clientState_readLMNextProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readLMNextProg U V w n_max h_space d) = s :=
  clientState_readLMMod4Prog U V w n_max h_space 5 (by decide) d s

@[simp]
theorem memoryCost_readLMMod4Prog (U V w n_max h_space c_base : ℕ) (hc : c_base + 3 < 9)
    (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readLMMod4Prog U V w n_max h_space c_base hc d) s = 2 := by
  simp only [readLMMod4Prog, readLMMod4GenProg, pure_bind]
  split_ifs <;> rfl

@[simp]
theorem memoryCost_readLMPrevProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readLMPrevProg U V w n_max h_space d) s = 2 :=
  memoryCost_readLMMod4Prog U V w n_max h_space 1 (by decide) d s

@[simp]
theorem memoryCost_readLMNextProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readLMNextProg U V w n_max h_space d) s = 2 :=
  memoryCost_readLMMod4Prog U V w n_max h_space 5 (by decide) d s

@[simp]
theorem memoryCost_writeLMMod4Prog (U V w n_max h_space c_base : ℕ) (hc : c_base + 3 < 9)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writeLMMod4Prog U V w n_max h_space c_base hc d) s = 4 := by
  simp only [writeLMMod4Prog, writeLMMod4GenProg, pure_bind]
  split_ifs <;> rfl

@[simp]
theorem memoryCost_writeLMPrevProg (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ)
    (s : Memory.State) :
    memoryCost (writeLMPrevProg U V w n_max h_space d) s = 4 :=
  memoryCost_writeLMMod4Prog U V w n_max h_space 1 (by decide) d s

@[simp]
theorem memoryCost_writeLMNextProg (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ)
    (s : Memory.State) :
    memoryCost (writeLMNextProg U V w n_max h_space d) s = 4 :=
  memoryCost_writeLMMod4Prog U V w n_max h_space 5 (by decide) d s

theorem clientResult_readLMMod4Prog {U V w n_max h_space c_base base b j : ℕ} (s : Memory.State)
    (hc : c_base + 3 < 9) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    (Memory.spec 0).clientResult s
      (readLMMod4Prog U V w n_max h_space c_base hc ((base, b), j)) =
      lmAt base U V w n_max h_space s.mem
        (c_base + j % 4, b * numMicroPerBucket n_max + j / 4) := by
  have hidx := lmSlotIdx_lt hb hj
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h | h | h | h
  all_goals
    simp only [readLMMod4Prog, readLMMod4GenProg, lmReadBase, lmReadBucket, lmReadIdx,
      p_numMicro_mk, readLMGenProg_mk, pure_bind, h, Nat.reduceEqDiff, ↓reduceIte, Nat.add_zero]
    exact clientResult_readLMProg s (by omega) hidx

theorem clientResult_readLMPrevProg {U V w n_max h_space base b j : ℕ} (s : Memory.State)
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    (Memory.spec 0).clientResult s (readLMPrevProg U V w n_max h_space ((base, b), j)) =
      lmPrev n_max (lmAt base U V w n_max h_space s.mem) b j :=
  clientResult_readLMMod4Prog s (by decide) hb hj

theorem clientResult_readLMNextProg {U V w n_max h_space base b j : ℕ} (s : Memory.State)
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    (Memory.spec 0).clientResult s (readLMNextProg U V w n_max h_space ((base, b), j)) =
      lmNext n_max (lmAt base U V w n_max h_space s.mem) b j :=
  clientResult_readLMMod4Prog s (by decide) hb hj

local macro "lmMod4Side" "[" certificates:term,* "]" : tactic => `(tactic| (
  realizeDictWith [p_w_mk, lmReadBase, lmReadBucket, lmReadIdx,
    lmWriteBase, lmWriteBucket, lmWriteIdx] using [$certificates,*]
  all_goals
    obtain ⟨henv, hb, hj⟩ : DictEnvGen _ _ _ ∧ _ < numBuckets _ ∧ _ < effBucketCap _ := ‹_›
    first
    | decide
    | exact henv
    | exact lmSlotIdx_lt hb hj
    | exact fits_of_le_totalMicroBuckets henv (le_of_lt (lmSlotIdx_lt hb hj))
    | exact fits_const_of_dictEnv henv (by decide)))

theorem realizes_readLMMod4Gen {c_base : ℕ} (hc : c_base + 3 < 9) :
    Realizes .exact (readLMMod4GenProg c_base hc)
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w d _ => DictEnvGen w d.1 (lmReadBase d) ∧
        lmReadBucket d < numBuckets (dpNMax d.1) ∧ lmReadIdx d < effBucketCap (dpNMax d.1))
      (fun _ _ => 0) := by
  lmMod4Side [realizes_readLMGen ⟨c_base, by omega⟩, realizes_readLMGen ⟨c_base + 1, by omega⟩,
    realizes_readLMGen ⟨c_base + 2, by omega⟩, realizes_readLMGen ⟨c_base + 3, by omega⟩]

theorem realizes_writeLMMod4Gen {c_base : ℕ} (hc : c_base + 3 < 9) :
    Realizes .exact (writeLMMod4GenProg c_base hc)
      (WordEncoding.encode (α := DictParams × (((ℕ × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => DictEnvGen w d.1 (lmWriteBase d) ∧
        lmWriteBucket d < numBuckets (dpNMax d.1) ∧ lmWriteIdx d < effBucketCap (dpNMax d.1))
      (fun _ _ => 0) := by
  lmMod4Side [realizes_writeLMGen ⟨c_base, by omega⟩, realizes_writeLMGen ⟨c_base + 1, by omega⟩,
    realizes_writeLMGen ⟨c_base + 2, by omega⟩, realizes_writeLMGen ⟨c_base + 3, by omega⟩]

theorem realizes_readLMPrevGen :
    Realizes .exact readLMPrevGenProg
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w d _ => DictEnvGen w d.1 (lmReadBase d) ∧
        lmReadBucket d < numBuckets (dpNMax d.1) ∧ lmReadIdx d < effBucketCap (dpNMax d.1))
      (fun _ _ => 0) :=
  realizes_readLMMod4Gen (by decide)

theorem realizes_writeLMPrevGen :
    Realizes .exact writeLMPrevGenProg
      (WordEncoding.encode (α := DictParams × (((ℕ × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => DictEnvGen w d.1 (lmWriteBase d) ∧
        lmWriteBucket d < numBuckets (dpNMax d.1) ∧ lmWriteIdx d < effBucketCap (dpNMax d.1))
      (fun _ _ => 0) :=
  realizes_writeLMMod4Gen (by decide)

theorem realizes_readLMNextGen :
    Realizes .exact readLMNextGenProg
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w d _ => DictEnvGen w d.1 (lmReadBase d) ∧
        lmReadBucket d < numBuckets (dpNMax d.1) ∧ lmReadIdx d < effBucketCap (dpNMax d.1))
      (fun _ _ => 0) :=
  realizes_readLMMod4Gen (by decide)

theorem realizes_writeLMNextGen :
    Realizes .exact writeLMNextGenProg
      (WordEncoding.encode (α := DictParams × (((ℕ × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => DictEnvGen w d.1 (lmWriteBase d) ∧
        lmWriteBucket d < numBuckets (dpNMax d.1) ∧ lmWriteIdx d < effBucketCap (dpNMax d.1))
      (fun _ _ => 0) :=
  realizes_writeLMMod4Gen (by decide)

/-! ## Section 3: `LocalMeta`-only frames and pure state effects -/

/-- Frame of a run that writes only the `LocalMeta` region of the dictionary at `base`: the
frontier, all memory outside `[base + offLM U V w n_max h_space, base + offGM U V w n_max
h_space)`, and the `Quotients`, `Values`, and `GlobalMeta` views are unchanged. -/
structure LmFrame (U V w n_max h_space base : ℕ) (s s' : Memory.State) : Prop where
  /-- The frontier is unchanged. -/
  frontier : s'.frontier = s.frontier
  /-- Memory outside the `LocalMeta` region is unchanged. -/
  outside : ∀ a, ¬(base + offLM U V w n_max h_space ≤ a ∧
    a < base + offGM U V w n_max h_space) → s'.mem a = s.mem a
  /-- `Quotients` is unchanged. -/
  quotAt_eq : quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem
  /-- `Values` is unchanged. -/
  valAt_eq : valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem
  /-- `GlobalMeta` is unchanged. -/
  gmAt_eq : gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem

namespace LmFrame

variable {U V w n_max h_space base : ℕ} {s s₁ s₂ : Memory.State}

theorem refl (s : Memory.State) : LmFrame U V w n_max h_space base s s :=
  ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem trans (h₁ : LmFrame U V w n_max h_space base s s₁)
    (h₂ : LmFrame U V w n_max h_space base s₁ s₂) : LmFrame U V w n_max h_space base s s₂ :=
  ⟨h₂.frontier.trans h₁.frontier, fun a ha => (h₂.outside a ha).trans (h₁.outside a ha),
    h₂.quotAt_eq.trans h₁.quotAt_eq, h₂.valAt_eq.trans h₁.valAt_eq, h₂.gmAt_eq.trans h₁.gmAt_eq⟩

end LmFrame

private theorem mul_numMicro_add_inj {n_max b₁ m₁ b₂ m₂ : ℕ}
    (hm₁ : m₁ < numMicroPerBucket n_max) (hm₂ : m₂ < numMicroPerBucket n_max)
    (heq : b₁ * numMicroPerBucket n_max + m₁ = b₂ * numMicroPerBucket n_max + m₂) :
    b₁ = b₂ ∧ m₁ = m₂ := by
  stride_omega

private theorem slot_mod4_div4_inj {n_max b₁ j₁ b₂ j₂ c : ℕ}
    (hj₁ : j₁ < effBucketCap n_max) (hj₂ : j₂ < effBucketCap n_max)
    (heq : (c + j₁ % 4, b₁ * numMicroPerBucket n_max + j₁ / 4) =
      (c + j₂ % 4, b₂ * numMicroPerBucket n_max + j₂ / 4)) :
    b₁ = b₂ ∧ j₁ = j₂ := by
  injection heq with hmod hdiv
  have hq₁ : j₁ / 4 < numMicroPerBucket n_max := Nat.div_lt_of_lt_mul hj₁
  have hq₂ : j₂ / 4 < numMicroPerBucket n_max := Nat.div_lt_of_lt_mul hj₂
  obtain ⟨hb, hq⟩ := mul_numMicro_add_inj hq₁ hq₂ hdiv
  exact ⟨hb, by omega⟩

private theorem lmSlot_update_ite {n_max c_base b j val b' j' : ℕ} {lm lm' : ℕ × ℕ → ℕ}
    (hj : j < effBucketCap n_max) (hj' : j' < effBucketCap n_max)
    (hlm : lm' = Function.update lm (c_base + j % 4, b * numMicroPerBucket n_max + j / 4) val) :
    lm' (c_base + j' % 4, b' * numMicroPerBucket n_max + j' / 4) =
      if b' = b then
        Function.update (fun x => lm (c_base + x % 4, b * numMicroPerBucket n_max + x / 4)) j val j'
      else lm (c_base + j' % 4, b' * numMicroPerBucket n_max + j' / 4) := by
  subst hlm
  by_cases hbj : b' = b ∧ j' = j
  · rcases hbj with ⟨rfl, rfl⟩
    simp
  · rw [Function.update_of_ne fun heq => hbj (slot_mod4_div4_inj hj' hj heq)]
    by_cases hb_eq : b' = b
    · subst hb_eq
      rw [ite_eq_left rfl, Function.update_of_ne fun hj_eq => hbj ⟨rfl, hj_eq⟩]
    · rw [ite_eq_right hb_eq]

/-- Pure state effect of `writeLMMod4Prog`. -/
theorem writeLMMod4Prog_effect {U V w n_max h_space c_base base b j val : ℕ}
    (hw : 0 < w) (hc : c_base + 3 < 9) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s
      (writeLMMod4Prog U V w n_max h_space c_base hc (((base, b), j), val))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offLM U V w n_max h_space ≤ a ∧ a < base + offGM U V w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s'.mem =
      Function.update (lmAt base U V w n_max h_space s.mem)
        (c_base + j % 4, b * numMicroPerBucket n_max + j / 4) val ∧
    gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem := by
  have hidx := lmSlotIdx_lt hb hj
  change let s' := (Memory.spec 0).clientState s _
    s'.frontier = _ ∧ _
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h | h | h | h
  all_goals
    simp only [writeLMMod4Prog, writeLMMod4GenProg, lmWriteBase, lmWriteBucket, lmWriteIdx,
      lmWriteVal, p_numMicro_mk, writeLMGenProg_mk, pure_bind,
      h, Nat.reduceEqDiff, ↓reduceIte, Nat.add_zero]
    exact writeLMProg_effect hw (by omega) hidx hval_lt s

private theorem writeLMHead_raw {U V w n_max h_space base b m val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    let s' :=
      (Memory.spec 0).clientState s (writeLMHeadProg U V w n_max h_space (((base, b), m), val))
    LmFrame U V w n_max h_space base s s' ∧
    lmAt base U V w n_max h_space s'.mem =
      Function.update (lmAt base U V w n_max h_space s.mem)
        (0, b * numMicroPerBucket n_max + m) val := by
  obtain ⟨hf, hout, hq, hv, hlm, hgm⟩ := writeLMProg_effect (U := U) (V := V) (w := w)
    (n_max := n_max) (h_space := h_space) (c := 0) (base := base)
    (idx := b * numMicroPerBucket n_max + m) (val := val) hw (by decide) (lmHeadIdx_lt hb hm)
    hval_lt s
  exact ⟨⟨hf, hout, hq, hv, hgm⟩, hlm⟩

private theorem writeLMMod4_raw {U V w n_max h_space c_base base b j val : ℕ}
    (hw : 0 < w) (hc : c_base + 3 < 9) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s
      (writeLMMod4Prog U V w n_max h_space c_base hc (((base, b), j), val))
    LmFrame U V w n_max h_space base s s' ∧
    lmAt base U V w n_max h_space s'.mem =
      Function.update (lmAt base U V w n_max h_space s.mem)
        (c_base + j % 4, b * numMicroPerBucket n_max + j / 4) val := by
  obtain ⟨hf, hout, hq, hv, hlm, hgm⟩ := writeLMMod4Prog_effect hw hc hb hj hval_lt s
  exact ⟨⟨hf, hout, hq, hv, hgm⟩, hlm⟩

theorem lmFrame_writeLMHeadProg {U V w n_max h_space base b m val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    LmFrame U V w n_max h_space base s
      ((Memory.spec 0).clientState s
        (writeLMHeadProg U V w n_max h_space (((base, b), m), val))) :=
  (writeLMHead_raw hw hb hm hval_lt s).1

theorem lmHead_writeLMHeadProg {U V w n_max h_space base b m val b' m' : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State)
    (hm' : m' < numMicroPerBucket n_max) :
    lmHead n_max
        (lmAt base U V w n_max h_space
          ((Memory.spec 0).clientState s
            (writeLMHeadProg U V w n_max h_space (((base, b), m), val))).mem) b' m' =
      if b' = b ∧ m' = m then val
      else lmHead n_max (lmAt base U V w n_max h_space s.mem) b' m' := by
  unfold lmHead
  rw [(writeLMHead_raw hw hb hm hval_lt s).2]
  by_cases hbm : b' = b ∧ m' = m
  · rcases hbm with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right hbm, Function.update_of_ne]
    intro heq
    injection heq with _ hidx
    exact hbm (mul_numMicro_add_inj hm' hm hidx)

theorem lmPrev_writeLMHeadProg {U V w n_max h_space base b m val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    lmPrev n_max
        (lmAt base U V w n_max h_space
          ((Memory.spec 0).clientState s
            (writeLMHeadProg U V w n_max h_space (((base, b), m), val))).mem) =
      lmPrev n_max (lmAt base U V w n_max h_space s.mem) := by
  funext b' j'
  unfold lmPrev
  rw [(writeLMHead_raw hw hb hm hval_lt s).2, Function.update_of_ne (by simp)]

theorem lmNext_writeLMHeadProg {U V w n_max h_space base b m val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    lmNext n_max
        (lmAt base U V w n_max h_space
          ((Memory.spec 0).clientState s
            (writeLMHeadProg U V w n_max h_space (((base, b), m), val))).mem) =
      lmNext n_max (lmAt base U V w n_max h_space s.mem) := by
  funext b' j'
  unfold lmNext
  rw [(writeLMHead_raw hw hb hm hval_lt s).2, Function.update_of_ne (by simp)]

/-- Pure state effect of `writeLMHeadProg`. -/
theorem writeLMHeadProg_effect {U V w n_max h_space base b m val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    let s' :=
      (Memory.spec 0).clientState s (writeLMHeadProg U V w n_max h_space (((base, b), m), val))
    let lm := lmAt base U V w n_max h_space s.mem
    let lm' := lmAt base U V w n_max h_space s'.mem
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offLM U V w n_max h_space ≤ a ∧ a < base + offGM U V w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem ∧
    lmHead n_max lm' b m = val ∧
    (∀ b' < numBuckets n_max, ∀ m' < numMicroPerBucket n_max,
      (b' ≠ b ∨ m' ≠ m) → lmHead n_max lm' b' m' = lmHead n_max lm b' m') ∧
    lmPrev n_max lm' = lmPrev n_max lm ∧
    lmNext n_max lm' = lmNext n_max lm := by
  have hfr := lmFrame_writeLMHeadProg (U := U) (V := V) (w := w) (n_max := n_max)
    (h_space := h_space) (base := base) (b := b) (m := m) (val := val) hw hb hm hval_lt s
  refine ⟨hfr.frontier, hfr.outside, hfr.quotAt_eq, hfr.valAt_eq, hfr.gmAt_eq,
    by simpa using lmHead_writeLMHeadProg (b' := b) (m' := m) hw hb hm hval_lt s hm,
    fun b' _ m' hm' hne => by
      rw [lmHead_writeLMHeadProg hw hb hm hval_lt s hm', ite_eq_right (not_and_or.mpr hne)],
    lmPrev_writeLMHeadProg hw hb hm hval_lt s, lmNext_writeLMHeadProg hw hb hm hval_lt s⟩

theorem lmFrame_writeLMPrevProg {U V w n_max h_space base b j val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    LmFrame U V w n_max h_space base s
      ((Memory.spec 0).clientState s
        (writeLMPrevProg U V w n_max h_space (((base, b), j), val))) :=
  (writeLMMod4_raw (c_base := 1) hw (by decide) hb hj hval_lt s).1

theorem lmHead_writeLMPrevProg {U V w n_max h_space base b j val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    lmHead n_max
        (lmAt base U V w n_max h_space
          ((Memory.spec 0).clientState s
            (writeLMPrevProg U V w n_max h_space (((base, b), j), val))).mem) =
      lmHead n_max (lmAt base U V w n_max h_space s.mem) := by
  funext b' m'
  change lmAt base U V w n_max h_space ((Memory.spec 0).clientState s
    (writeLMMod4Prog U V w n_max h_space 1 (by decide) (((base, b), j), val))).mem _ = _
  rw [(writeLMMod4_raw (c_base := 1) hw (by decide) hb hj hval_lt s).2,
    Function.update_of_ne fun h => absurd (congrArg Prod.fst h) (by omega)]
  rfl

theorem lmPrev_writeLMPrevProg {U V w n_max h_space base b j val b' j' : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State)
    (hj' : j' < effBucketCap n_max) :
    lmPrev n_max
        (lmAt base U V w n_max h_space
          ((Memory.spec 0).clientState s
            (writeLMPrevProg U V w n_max h_space (((base, b), j), val))).mem) b' j' =
      if b' = b then Function.update (lmPrev n_max (lmAt base U V w n_max h_space s.mem) b) j val j'
      else lmPrev n_max (lmAt base U V w n_max h_space s.mem) b' j' :=
  lmSlot_update_ite hj hj' (writeLMMod4_raw (c_base := 1) hw (by decide) hb hj hval_lt s).2

theorem lmNext_writeLMPrevProg {U V w n_max h_space base b j val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    lmNext n_max
        (lmAt base U V w n_max h_space
          ((Memory.spec 0).clientState s
            (writeLMPrevProg U V w n_max h_space (((base, b), j), val))).mem) =
      lmNext n_max (lmAt base U V w n_max h_space s.mem) := by
  funext b' j'
  change lmAt base U V w n_max h_space ((Memory.spec 0).clientState s
    (writeLMMod4Prog U V w n_max h_space 1 (by decide) (((base, b), j), val))).mem _ = _
  rw [(writeLMMod4_raw (c_base := 1) hw (by decide) hb hj hval_lt s).2, Function.update_of_ne]
  · rfl
  · intro heq
    injection heq
    omega

/-- Pure state effect of `writeLMPrevProg`. -/
theorem writeLMPrevProg_effect {U V w n_max h_space base b j val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    let s' :=
      (Memory.spec 0).clientState s (writeLMPrevProg U V w n_max h_space (((base, b), j), val))
    let lm := lmAt base U V w n_max h_space s.mem
    let lm' := lmAt base U V w n_max h_space s'.mem
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offLM U V w n_max h_space ≤ a ∧ a < base + offGM U V w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem ∧
    lmHead n_max lm' = lmHead n_max lm ∧
    lmPrev n_max lm' b j = val ∧
    (∀ b' < numBuckets n_max, ∀ j' < effBucketCap n_max,
      (b' ≠ b ∨ j' ≠ j) → lmPrev n_max lm' b' j' = lmPrev n_max lm b' j') ∧
    lmNext n_max lm' = lmNext n_max lm := by
  have hfr := lmFrame_writeLMPrevProg (U := U) (V := V) (w := w) (n_max := n_max)
    (h_space := h_space) (base := base) (b := b) (j := j) (val := val) hw hb hj hval_lt s
  refine ⟨hfr.frontier, hfr.outside, hfr.quotAt_eq, hfr.valAt_eq, hfr.gmAt_eq,
    lmHead_writeLMPrevProg hw hb hj hval_lt s,
    by simpa using lmPrev_writeLMPrevProg (b' := b) (j' := j) hw hb hj hval_lt s hj,
    fun b' _ j' hj' hne => by
      rw [lmPrev_writeLMPrevProg hw hb hj hval_lt s hj']
      split_ifs with hb_eq
      · rw [hb_eq, Function.update_of_ne (hne.resolve_left (not_not.mpr hb_eq))]
      · rfl,
    lmNext_writeLMPrevProg hw hb hj hval_lt s⟩

theorem lmFrame_writeLMNextProg {U V w n_max h_space base b j val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    LmFrame U V w n_max h_space base s
      ((Memory.spec 0).clientState s
        (writeLMNextProg U V w n_max h_space (((base, b), j), val))) :=
  (writeLMMod4_raw (c_base := 5) hw (by decide) hb hj hval_lt s).1

theorem lmHead_writeLMNextProg {U V w n_max h_space base b j val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    lmHead n_max
        (lmAt base U V w n_max h_space
          ((Memory.spec 0).clientState s
            (writeLMNextProg U V w n_max h_space (((base, b), j), val))).mem) =
      lmHead n_max (lmAt base U V w n_max h_space s.mem) := by
  funext b' m'
  change lmAt base U V w n_max h_space ((Memory.spec 0).clientState s
    (writeLMMod4Prog U V w n_max h_space 5 (by decide) (((base, b), j), val))).mem _ = _
  rw [(writeLMMod4_raw (c_base := 5) hw (by decide) hb hj hval_lt s).2,
    Function.update_of_ne fun h => absurd (congrArg Prod.fst h) (by omega)]
  rfl

theorem lmPrev_writeLMNextProg {U V w n_max h_space base b j val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    lmPrev n_max
        (lmAt base U V w n_max h_space
          ((Memory.spec 0).clientState s
            (writeLMNextProg U V w n_max h_space (((base, b), j), val))).mem) =
      lmPrev n_max (lmAt base U V w n_max h_space s.mem) := by
  funext b' j'
  change lmAt base U V w n_max h_space ((Memory.spec 0).clientState s
    (writeLMMod4Prog U V w n_max h_space 5 (by decide) (((base, b), j), val))).mem _ = _
  rw [(writeLMMod4_raw (c_base := 5) hw (by decide) hb hj hval_lt s).2, Function.update_of_ne]
  · rfl
  · intro heq
    injection heq
    omega

theorem lmNext_writeLMNextProg {U V w n_max h_space base b j val b' j' : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State)
    (hj' : j' < effBucketCap n_max) :
    lmNext n_max
        (lmAt base U V w n_max h_space
          ((Memory.spec 0).clientState s
            (writeLMNextProg U V w n_max h_space (((base, b), j), val))).mem) b' j' =
      if b' = b then Function.update (lmNext n_max (lmAt base U V w n_max h_space s.mem) b) j val j'
      else lmNext n_max (lmAt base U V w n_max h_space s.mem) b' j' :=
  lmSlot_update_ite hj hj' (writeLMMod4_raw (c_base := 5) hw (by decide) hb hj hval_lt s).2

/-- Pure state effect of `writeLMNextProg`. -/
theorem writeLMNextProg_effect {U V w n_max h_space base b j val : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max)
    (hval_lt : val < 2 ^ effBucketPosBits n_max) (s : Memory.State) :
    let s' :=
      (Memory.spec 0).clientState s (writeLMNextProg U V w n_max h_space (((base, b), j), val))
    let lm := lmAt base U V w n_max h_space s.mem
    let lm' := lmAt base U V w n_max h_space s'.mem
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offLM U V w n_max h_space ≤ a ∧ a < base + offGM U V w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem ∧
    lmHead n_max lm' = lmHead n_max lm ∧
    lmPrev n_max lm' = lmPrev n_max lm ∧
    lmNext n_max lm' b j = val ∧
    (∀ b' < numBuckets n_max, ∀ j' < effBucketCap n_max,
      (b' ≠ b ∨ j' ≠ j) → lmNext n_max lm' b' j' = lmNext n_max lm b' j') := by
  have hfr := lmFrame_writeLMNextProg (U := U) (V := V) (w := w) (n_max := n_max)
    (h_space := h_space) (base := base) (b := b) (j := j) (val := val) hw hb hj hval_lt s
  refine ⟨hfr.frontier, hfr.outside, hfr.quotAt_eq, hfr.valAt_eq, hfr.gmAt_eq,
    lmHead_writeLMNextProg hw hb hj hval_lt s, lmPrev_writeLMNextProg hw hb hj hval_lt s,
    by simpa using lmNext_writeLMNextProg (b' := b) (j' := j) hw hb hj hval_lt s hj,
    fun b' _ j' hj' hne => by
      rw [lmNext_writeLMNextProg hw hb hj hval_lt s hj']
      split_ifs with hb_eq
      · rw [hb_eq, Function.update_of_ne (hne.resolve_left (not_not.mpr hb_eq))]
      · rfl⟩

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
