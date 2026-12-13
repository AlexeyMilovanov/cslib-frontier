/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctMicroChain.Access
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# `O(1)` Micro-Chain Prepend and Unlink Operations in `Memory.Prog`

This module implements and verifies the `O(1)` doubly-linked list mutation operations on
`LocalMeta`:
* `lmPrependProg`: prepends a local slot `j_new` to micro-bucket chain `(b, m)` in at most `18`
  memory operations;
* `lmUnlinkProg`: unlinks a local slot `j_del` from micro-bucket chain `(b, m)` in at most `12`
  memory operations.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmPrependGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmPrependProg`: `Memory.Prog` operation
  prepending a local slot `j_new` to micro-chain `(b, m)`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.LMPrependPre`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.LMPrependGenPre`: named `Prop`-valued
  precondition structure and parameter-free wrapper for `lmPrependProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmUnlinkGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmUnlinkProg`: `Memory.Prog` operation
  unlinking a local slot `j_del` from micro-chain `(b, m)`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.LMUnlinkPre`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.LMUnlinkGenPre`: named `Prop`-valued
  precondition structure and parameter-free wrapper for `lmUnlinkProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_lmPrependGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmPrependProg_effect`: `Realizes .exact`
  certificate and pure state effect for `lmPrependProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_lmUnlinkGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmUnlinkProg_effect`: `Realizes .exact`
  certificate and pure state effect for `lmUnlinkProg`.

## Implementation notes

* Both state-effect proofs compose `LmFrame` across the individual `LocalMeta` writes via
  `LmFrame.trans`, discharging frontier preservation and `quotAt`/`valAt`/`gmAt` invariance in one
  step while tracking `lmHead`, `lmPrev`, and `lmNext` through the atomic lemmas from `Access.lean`.
* `LMPrependPre` and `LMUnlinkPre` are `Prop`-valued structures with named fields so `realize`
  side-goal proofs avoid positional conjunction projections.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket

/-! ## Section 1: `lmPrependProg` -/

/-- Parameter-free `Memory.Prog` operation prepending local slot `j_new = lmWriteVal d` to
micro-bucket chain `(b, m) = (lmWriteBucket d, lmWriteIdx d)` at `base = lmWriteBase d`. -/
@[expose]
def lmPrependGenProg (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : Memory.Prog Unit := do
  let old_h ← readLMHeadGenProg (d.1, lmWriteHeadArg d)
  let z ← pure 0
  let ptr_new ← pure (lmWriteVal d + 1)
  writeLMPrevGenProg (d.1, ((lmWriteLoc d, lmWriteVal d), z))
  writeLMNextGenProg (d.1, ((lmWriteLoc d, lmWriteVal d), old_h))
  if z < old_h then do
    let old_idx ← pure (old_h - 1)
    writeLMPrevGenProg (d.1, ((lmWriteLoc d, old_idx), ptr_new))
    writeLMHeadGenProg (d.1, (lmWriteHeadArg d, ptr_new))
  else
    writeLMHeadGenProg (d.1, (lmWriteHeadArg d, ptr_new))

/-- `Memory.Prog` operation prepending local slot `j_new = d.2` to micro-bucket chain
`(b, m) = (lmEntryBucket d, lmEntryIdx d)` at `base = lmEntryBase d`. -/
@[expose]
def lmPrependProg (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit :=
  lmPrependGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem lmPrependGenProg_mk (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) :
    lmPrependGenProg (mkDictParams U V w n_max h_space, d) =
      lmPrependProg U V w n_max h_space d :=
  rfl

@[simp]
theorem memoryCost_lmPrependProg_le (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ)
    (s : Memory.State) :
    memoryCost (lmPrependProg U V w n_max h_space d) s ≤ 18 := by
  simp only [lmPrependProg, lmPrependGenProg, readLMHeadGenProg_mk, writeLMPrevGenProg_mk,
    writeLMNextGenProg_mk, writeLMHeadGenProg_mk]
  prog_cost [memoryCost_readLMHeadProg, memoryCost_writeLMPrevProg,
    memoryCost_writeLMNextProg, memoryCost_writeLMHeadProg]

/-- Precondition for `lmPrependProg` in `Realizes`. -/
structure LMPrependPre (U V w₀ n_max h_space w : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop where
  /-- The dictionary parameter block and base address satisfy the Word-RAM envelope. -/
  env : DictEnvGen w (mkDictParams U V w₀ n_max h_space) (lmEntryBase d)
  /-- The bucket index is in range. -/
  bucket_lt : lmEntryBucket d < numBuckets n_max
  /-- The micro-bucket index is in range. -/
  micro_lt : lmEntryIdx d < numMicroPerBucket n_max
  /-- The new local slot index is within the indexed bucket prefix. -/
  slot_lt_cap : d.2 < effBucketCap n_max
  /-- The new local slot index fits within `n_max`. -/
  slot_lt_nMax : d.2 < n_max
  /-- The current 1-based head pointer is bounded by `effBucketCap n_max`. -/
  head_le :
    lmHead n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem)
      (lmEntryBucket d) (lmEntryIdx d) ≤ effBucketCap n_max

/-- Parameter-free precondition for `lmPrependGenProg`. -/
@[expose]
def LMPrependGenPre (w : ℕ) (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) (s : Memory.State) : Prop :=
  DictEnvGen w d.1 (lmWriteBase d) ∧
  LMPrependPre (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) (dpHSpace d.1) w d.2 s

@[simp]
theorem lmPrependGenPre_mk (U V w₀ n_max h_space w : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    LMPrependGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      LMPrependPre U V w₀ n_max h_space w d s :=
  ⟨fun h => h.2, fun h => ⟨h.env, h⟩⟩

theorem realizes_lmPrependGen :
    Realizes .exact lmPrependGenProg
      (WordEncoding.encode (α := DictParams × (((ℕ × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      LMPrependGenPre
      (fun _ _ => 0) := by
  realizeDictWith [lmPrependGenPre_mk, readLMHeadGenProg_mk, writeLMHeadGenProg_mk,
    writeLMPrevGenProg_mk, writeLMNextGenProg_mk, lmReadBase, lmReadBucket, lmReadIdx,
    lmWriteBase, lmWriteBucket, lmWriteIdx, lmWriteVal, lmWriteLoc, lmWriteHeadArg,
    lmEntryBase, lmEntryBucket, lmEntryIdx] using
    [realizes_readLMHeadGen, realizes_writeLMHeadGen,
      realizes_writeLMPrevGen, realizes_writeLMNextGen]
  all_goals first
    | exact h.env
    | exact h.bucket_lt
    | exact h.micro_lt
    | exact h.slot_lt_cap
    | exact fits_of_le_max_n_one h.env ((Nat.succ_le_of_lt h.slot_lt_nMax).trans (le_max_left _ _))
    | omega
    | (have hh : (Memory.spec 0).clientResult s (readLMHeadProg U V w₀ n_max h_space d.1) =
           lmHead n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem)
             (lmEntryBucket d) (lmEntryIdx d) :=
         clientResult_readLMHeadProg s h.bucket_lt h.micro_lt
       rw [hh] at hc ⊢
       have := h.head_le
       omega)

/-- Pure state effect of `lmPrependProg`. -/
theorem lmPrependProg_effect {U V w n_max h_space base b m j_new : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hj : j_new < effBucketCap n_max) (hj_n : j_new < n_max)
    {s : Memory.State}
    (hold : lmHead n_max (lmAt base U V w n_max h_space s.mem) b m ≤ effBucketCap n_max) :
    let old_h := lmHead n_max (lmAt base U V w n_max h_space s.mem) b m
    let s' := (Memory.spec 0).clientState s
      (lmPrependProg U V w n_max h_space (((base, b), m), j_new))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offLM U V w n_max h_space ≤ a ∧ a < base + offGM U V w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem ∧
    (∀ b' < numBuckets n_max, ∀ m' < numMicroPerBucket n_max,
      lmHead n_max (lmAt base U V w n_max h_space s'.mem) b' m' =
        if b' = b ∧ m' = m then j_new + 1
        else lmHead n_max (lmAt base U V w n_max h_space s.mem) b' m') ∧
    (∀ b' < numBuckets n_max, ∀ j' < effBucketCap n_max,
      lmNext n_max (lmAt base U V w n_max h_space s'.mem) b' j' =
        if b' = b then
          Function.update (lmNext n_max (lmAt base U V w n_max h_space s.mem) b) j_new old_h j'
        else lmNext n_max (lmAt base U V w n_max h_space s.mem) b' j') ∧
    (∀ b' < numBuckets n_max, ∀ j' < effBucketCap n_max,
      lmPrev n_max (lmAt base U V w n_max h_space s'.mem) b' j' =
        if b' = b then
          (if 0 < old_h then
            Function.update
              (Function.update (lmPrev n_max (lmAt base U V w n_max h_space s.mem) b) j_new 0)
              (old_h - 1) (j_new + 1)
          else
            Function.update (lmPrev n_max (lmAt base U V w n_max h_space s.mem) b) j_new 0) j'
        else lmPrev n_max (lmAt base U V w n_max h_space s.mem) b' j') := by
  intro old_h s'
  have hval_lt : j_new + 1 < 2 ^ effBucketPosBits n_max :=
    (Nat.succ_le_of_lt (lt_min hj_n hj)).trans_lt
      (min_effBucketCap_lt_two_pow_effBucketPosBits n_max)
  have h0_lt : 0 < 2 ^ effBucketPosBits n_max := Nat.two_pow_pos _
  have hold_lt : old_h < 2 ^ effBucketPosBits n_max :=
    lmAt_lt base U V w n_max h_space s.mem (0, b * numMicroPerBucket n_max + m)
  -- Decompose `lmPrependProg` into its four sequential `LocalMeta` writes.
  let s₁ := (Memory.spec 0).clientState s
    (writeLMPrevProg U V w n_max h_space (((base, b), j_new), 0))
  let s₂ := (Memory.spec 0).clientState s₁
    (writeLMNextProg U V w n_max h_space (((base, b), j_new), old_h))
  let s₃ := if 0 < old_h then
      (Memory.spec 0).clientState s₂
        (writeLMPrevProg U V w n_max h_space (((base, b), old_h - 1), j_new + 1))
    else s₂
  have hs'_def : s' = (Memory.spec 0).clientState s₃
      (writeLMHeadProg U V w n_max h_space (((base, b), m), j_new + 1)) := by
    dsimp only [s', s₃, s₂, s₁, old_h]
    simp only [lmPrependProg, lmPrependGenProg, readLMHeadGenProg_mk, writeLMPrevGenProg_mk,
      writeLMNextGenProg_mk, writeLMHeadGenProg_mk, pure_bind]
    rw [StateTransitionSpec.clientState_bind, clientState_readLMHeadProg,
      clientResult_readLMHeadProg _ hb hm,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
    split_ifs
    · rw [StateTransitionSpec.clientState_bind]
    · rfl
  -- Chain `LmFrame` across all four writes.
  have hfr : LmFrame U V w n_max h_space base s
      ((Memory.spec 0).clientState s₃
        (writeLMHeadProg U V w n_max h_space (((base, b), m), j_new + 1))) :=
    (((lmFrame_writeLMPrevProg hw hb hj h0_lt s).trans
      (lmFrame_writeLMNextProg hw hb hj hold_lt s₁)).trans
      (by
        dsimp only [s₃]
        split_ifs with hpos
        · exact lmFrame_writeLMPrevProg hw hb (by omega) hval_lt s₂
        · exact LmFrame.refl _)).trans
      (lmFrame_writeLMHeadProg hw hb hm hval_lt s₃)
  -- Track `lmHead`, `lmNext`, and `lmPrev` across the four writes.
  rw [hs'_def]
  refine ⟨hfr.frontier, hfr.outside, hfr.quotAt_eq, hfr.valAt_eq, hfr.gmAt_eq,
    fun b' _ m' hm' => ?_, fun b' _ j' hj' => ?_, fun b' _ j' hj' => ?_⟩
  · rw [lmHead_writeLMHeadProg hw hb hm hval_lt s₃ hm']
    by_cases hpos : 0 < old_h
    · simp only [s₃, hpos, ↓reduceIte]
      rw [lmHead_writeLMPrevProg hw hb (by omega) hval_lt s₂,
        lmHead_writeLMNextProg hw hb hj hold_lt s₁, lmHead_writeLMPrevProg hw hb hj h0_lt s]
    · simp only [s₃, hpos, ↓reduceIte]
      rw [lmHead_writeLMNextProg hw hb hj hold_lt s₁, lmHead_writeLMPrevProg hw hb hj h0_lt s]
  · rw [lmNext_writeLMHeadProg hw hb hm hval_lt s₃]
    by_cases hpos : 0 < old_h
    · simp only [s₃, hpos, ↓reduceIte]
      rw [lmNext_writeLMPrevProg hw hb (by omega) hval_lt s₂,
        lmNext_writeLMNextProg hw hb hj hold_lt s₁ hj', lmNext_writeLMPrevProg hw hb hj h0_lt s]
    · simp only [s₃, hpos, ↓reduceIte]
      rw [lmNext_writeLMNextProg hw hb hj hold_lt s₁ hj', lmNext_writeLMPrevProg hw hb hj h0_lt s]
  · rw [lmPrev_writeLMHeadProg hw hb hm hval_lt s₃]
    have hprev₂ : lmPrev n_max (lmAt base U V w n_max h_space s₂.mem) b' j' =
        if b' = b then
          Function.update (lmPrev n_max (lmAt base U V w n_max h_space s.mem) b) j_new 0 j'
        else lmPrev n_max (lmAt base U V w n_max h_space s.mem) b' j' := by
      rw [lmPrev_writeLMNextProg hw hb hj hold_lt s₁, lmPrev_writeLMPrevProg hw hb hj h0_lt s hj']
    by_cases hpos : 0 < old_h
    · simp only [s₃, hpos, ↓reduceIte]
      rw [lmPrev_writeLMPrevProg hw hb (by omega) hval_lt s₂ hj']
      by_cases hb_eq : b' = b
      · subst hb_eq
        by_cases hj_old : j' = old_h - 1
        · simp only [hj_old, ↓reduceIte, Function.update_self]
        · simp only [↓reduceIte, Function.update_of_ne hj_old, hprev₂]
      · simp only [hb_eq, ↓reduceIte, hprev₂]
    · simp only [s₃, hpos, ↓reduceIte, hprev₂]

/-! ## Section 2: `lmUnlinkProg` -/

/-- Parameter-free `Memory.Prog` operation unlinking local slot `j_del = lmWriteVal d` from
micro-bucket chain `(b, m) = (lmWriteBucket d, lmWriteIdx d)` at `base = lmWriteBase d`. -/
@[expose]
def lmUnlinkGenProg (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : Memory.Prog Unit := do
  let p ← readLMPrevGenProg (d.1, (lmWriteLoc d, lmWriteVal d))
  let n ← readLMNextGenProg (d.1, (lmWriteLoc d, lmWriteVal d))
  let z ← pure 0
  if z < p then do
    let p_idx ← pure (p - 1)
    writeLMNextGenProg (d.1, ((lmWriteLoc d, p_idx), n))
  else
    writeLMHeadGenProg (d.1, (lmWriteHeadArg d, n))
  if z < n then do
    let n_idx ← pure (n - 1)
    writeLMPrevGenProg (d.1, ((lmWriteLoc d, n_idx), p))
  else
    pure ()

/-- `Memory.Prog` operation unlinking local slot `j_del = d.2` from micro-bucket chain
`(b, m) = (lmEntryBucket d, lmEntryIdx d)` at `base = lmEntryBase d`. -/
@[expose]
def lmUnlinkProg (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog Unit :=
  lmUnlinkGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem lmUnlinkGenProg_mk (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) :
    lmUnlinkGenProg (mkDictParams U V w n_max h_space, d) =
      lmUnlinkProg U V w n_max h_space d :=
  rfl

@[simp]
theorem memoryCost_lmUnlinkProg_le (U V w n_max h_space : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ)
    (s : Memory.State) :
    memoryCost (lmUnlinkProg U V w n_max h_space d) s ≤ 12 := by
  simp only [lmUnlinkProg, lmUnlinkGenProg, readLMPrevGenProg_mk, readLMNextGenProg_mk,
    writeLMNextGenProg_mk, writeLMHeadGenProg_mk, writeLMPrevGenProg_mk]
  prog_cost [memoryCost_readLMPrevProg, memoryCost_readLMNextProg,
    memoryCost_writeLMNextProg, memoryCost_writeLMHeadProg, memoryCost_writeLMPrevProg]

/-- Precondition for `lmUnlinkProg` in `Realizes`. -/
structure LMUnlinkPre (U V w₀ n_max h_space w : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop where
  /-- The dictionary parameter block and base address satisfy the Word-RAM envelope. -/
  env : DictEnvGen w (mkDictParams U V w₀ n_max h_space) (lmEntryBase d)
  /-- The bucket index is in range. -/
  bucket_lt : lmEntryBucket d < numBuckets n_max
  /-- The micro-bucket index is in range. -/
  micro_lt : lmEntryIdx d < numMicroPerBucket n_max
  /-- The slot to unlink is within the indexed bucket prefix. -/
  slot_lt_cap : d.2 < effBucketCap n_max
  /-- The slot's 1-based previous pointer is bounded by `effBucketCap n_max`. -/
  prev_le :
    lmPrev n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem) (lmEntryBucket d) d.2 ≤
      effBucketCap n_max
  /-- The slot's 1-based next pointer is bounded by `effBucketCap n_max`. -/
  next_le :
    lmNext n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem) (lmEntryBucket d) d.2 ≤
      effBucketCap n_max

/-- Parameter-free precondition for `lmUnlinkGenProg`. -/
@[expose]
def LMUnlinkGenPre (w : ℕ) (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) (s : Memory.State) : Prop :=
  DictEnvGen w d.1 (lmWriteBase d) ∧
  LMUnlinkPre (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) (dpHSpace d.1) w d.2 s

@[simp]
theorem lmUnlinkGenPre_mk (U V w₀ n_max h_space w : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    LMUnlinkGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      LMUnlinkPre U V w₀ n_max h_space w d s :=
  ⟨fun h => h.2, fun h => ⟨h.env, h⟩⟩

theorem realizes_lmUnlinkGen :
    Realizes .exact lmUnlinkGenProg
      (WordEncoding.encode (α := DictParams × (((ℕ × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      LMUnlinkGenPre
      (fun _ _ => 0) := by
  realizeDictWith [lmUnlinkGenPre_mk, readLMPrevGenProg_mk, readLMNextGenProg_mk,
    writeLMHeadGenProg_mk, writeLMPrevGenProg_mk, writeLMNextGenProg_mk,
    lmReadBase, lmReadBucket, lmReadIdx, lmWriteBase, lmWriteBucket, lmWriteIdx, lmWriteVal,
    lmWriteLoc, lmWriteHeadArg, lmEntryBase, lmEntryBucket, lmEntryIdx] using
    [realizes_readLMPrevGen, realizes_readLMNextGen, realizes_writeLMHeadGen,
      realizes_writeLMPrevGen, realizes_writeLMNextGen]
  all_goals (
    rcases d with ⟨⟨⟨base, b⟩, m⟩, j⟩
    obtain ⟨hdenv, hb, hm, hj, hp_le, hn_le⟩ := h
    dsimp only [lmEntryBase, lmEntryBucket, lmEntryIdx] at *
  )
  all_goals first
    | exact hdenv
    | exact hb
    | exact hm
    | exact hj
    | omega
    | (have hp :
           (Memory.spec 0).clientResult s (readLMPrevProg U V w₀ n_max h_space ((base, b), j)) =
             lmPrev n_max (lmAt base U V w₀ n_max h_space s.mem) b j :=
         clientResult_readLMPrevProg s hb hj
       rw [hp] at *
       omega)
    | (have hn :
           (Memory.spec 0).clientResult s (readLMNextProg U V w₀ n_max h_space ((base, b), j)) =
             lmNext n_max (lmAt base U V w₀ n_max h_space s.mem) b j :=
         clientResult_readLMNextProg s hb hj
       rw [clientState_readLMPrevProg] at *
       rw [hn] at *
       omega)

/-- Pure state effect of `lmUnlinkProg`. -/
theorem lmUnlinkProg_effect {U V w n_max h_space base b m j_del : ℕ}
    (hw : 0 < w) (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max)
    (hj : j_del < effBucketCap n_max) {s : Memory.State}
    (hp_le : lmPrev n_max (lmAt base U V w n_max h_space s.mem) b j_del ≤ effBucketCap n_max)
    (hn_le : lmNext n_max (lmAt base U V w n_max h_space s.mem) b j_del ≤ effBucketCap n_max) :
    let p := lmPrev n_max (lmAt base U V w n_max h_space s.mem) b j_del
    let n := lmNext n_max (lmAt base U V w n_max h_space s.mem) b j_del
    let s' := (Memory.spec 0).clientState s
      (lmUnlinkProg U V w n_max h_space (((base, b), m), j_del))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offLM U V w n_max h_space ≤ a ∧ a < base + offGM U V w n_max h_space) →
      s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmAt base U V w n_max h_space s.mem ∧
    (∀ b' < numBuckets n_max, ∀ m' < numMicroPerBucket n_max,
      lmHead n_max (lmAt base U V w n_max h_space s'.mem) b' m' =
        if b' = b ∧ m' = m then
          if 0 < p then lmHead n_max (lmAt base U V w n_max h_space s.mem) b m else n
        else lmHead n_max (lmAt base U V w n_max h_space s.mem) b' m') ∧
    (∀ b' < numBuckets n_max, ∀ j' < effBucketCap n_max,
      lmNext n_max (lmAt base U V w n_max h_space s'.mem) b' j' =
        if b' = b then
          (if 0 < p then
            Function.update (lmNext n_max (lmAt base U V w n_max h_space s.mem) b) (p - 1) n
          else lmNext n_max (lmAt base U V w n_max h_space s.mem) b) j'
        else lmNext n_max (lmAt base U V w n_max h_space s.mem) b' j') ∧
    (∀ b' < numBuckets n_max, ∀ j' < effBucketCap n_max,
      lmPrev n_max (lmAt base U V w n_max h_space s'.mem) b' j' =
        if b' = b then
          (if 0 < n then
            Function.update (lmPrev n_max (lmAt base U V w n_max h_space s.mem) b) (n - 1) p
          else lmPrev n_max (lmAt base U V w n_max h_space s.mem) b) j'
        else lmPrev n_max (lmAt base U V w n_max h_space s.mem) b' j') := by
  intro p n s'
  have hp_lt : p < 2 ^ effBucketPosBits n_max :=
    lmAt_lt base U V w n_max h_space s.mem (1 + j_del % 4, b * numMicroPerBucket n_max + j_del / 4)
  have hn_lt : n < 2 ^ effBucketPosBits n_max :=
    lmAt_lt base U V w n_max h_space s.mem (5 + j_del % 4, b * numMicroPerBucket n_max + j_del / 4)
  -- The two `if`s of `lmUnlinkProg` touch disjoint fields: the first relinks the predecessor
  -- (or the micro-bucket head) to `n`, the second relinks the successor to `p`.
  let s₁ := if 0 < p then
      (Memory.spec 0).clientState s (writeLMNextProg U V w n_max h_space (((base, b), p - 1), n))
    else (Memory.spec 0).clientState s (writeLMHeadProg U V w n_max h_space (((base, b), m), n))
  have hs'_def : s' = if 0 < n then
      (Memory.spec 0).clientState s₁ (writeLMPrevProg U V w n_max h_space (((base, b), n - 1), p))
    else s₁ := by
    dsimp only [s', s₁, p, n]
    simp only [lmUnlinkProg, lmUnlinkGenProg, readLMPrevGenProg_mk, readLMNextGenProg_mk,
      writeLMNextGenProg_mk, writeLMHeadGenProg_mk, writeLMPrevGenProg_mk, pure_bind]
    rw [StateTransitionSpec.clientState_bind, clientState_readLMPrevProg,
      clientResult_readLMPrevProg _ hb hj,
      StateTransitionSpec.clientState_bind, clientState_readLMNextProg,
      clientResult_readLMNextProg _ hb hj]
    split_ifs <;> rw [StateTransitionSpec.clientState_bind] <;> rfl
  -- Chain `LmFrame` across both branches.
  have hfr : LmFrame U V w n_max h_space base s s' :=
    (by
      dsimp only [s₁]
      split_ifs with hp_pos
      · exact lmFrame_writeLMNextProg hw hb (by omega) hn_lt s
      · exact lmFrame_writeLMHeadProg hw hb hm hn_lt s :
      LmFrame U V w n_max h_space base s s₁).trans (by
      rw [hs'_def]
      split_ifs with hn_pos
      · exact lmFrame_writeLMPrevProg hw hb (by omega) hp_lt s₁
      · exact LmFrame.refl _)
  -- Track `lmHead`, `lmNext`, and `lmPrev` through `s₁` to `s'`.
  refine ⟨hfr.frontier, hfr.outside, hfr.quotAt_eq, hfr.valAt_eq, hfr.gmAt_eq,
    fun b' _ m' hm' => ?_, fun b' _ j' hj' => ?_, fun b' _ j' hj' => ?_⟩
  · have hhead₂ : lmHead n_max (lmAt base U V w n_max h_space s'.mem) =
        lmHead n_max (lmAt base U V w n_max h_space s₁.mem) := by
      rw [hs'_def]
      split_ifs with hn_pos
      · exact lmHead_writeLMPrevProg hw hb (by omega) hp_lt s₁
      · rfl
    rw [hhead₂]
    by_cases hp_pos : 0 < p
    · simp only [s₁, hp_pos, ↓reduceIte]
      rw [lmHead_writeLMNextProg hw hb (by omega) hn_lt s]
      split_ifs with hbm
      · exact hbm.1 ▸ hbm.2 ▸ rfl
      · rfl
    · simp only [s₁, hp_pos, ↓reduceIte]
      exact lmHead_writeLMHeadProg hw hb hm hn_lt s hm'
  · have hnext₂ : lmNext n_max (lmAt base U V w n_max h_space s'.mem) =
        lmNext n_max (lmAt base U V w n_max h_space s₁.mem) := by
      rw [hs'_def]
      split_ifs with hn_pos
      · exact lmNext_writeLMPrevProg hw hb (by omega) hp_lt s₁
      · rfl
    rw [hnext₂]
    by_cases hp_pos : 0 < p
    · simp only [s₁, hp_pos, ↓reduceIte]
      exact lmNext_writeLMNextProg hw hb (by omega) hn_lt s hj'
    · simp only [s₁, hp_pos, ↓reduceIte]
      rw [lmNext_writeLMHeadProg hw hb hm hn_lt s]
      split_ifs with hb_eq
      · exact hb_eq ▸ rfl
      · rfl
  · have hprev₁ : lmPrev n_max (lmAt base U V w n_max h_space s₁.mem) =
        lmPrev n_max (lmAt base U V w n_max h_space s.mem) := by
      dsimp only [s₁]
      split_ifs with hp_pos
      · exact lmPrev_writeLMNextProg hw hb (by omega) hn_lt s
      · exact lmPrev_writeLMHeadProg hw hb hm hn_lt s
    by_cases hn_pos : 0 < n
    · simp only [hs'_def, hn_pos, ↓reduceIte]
      rw [lmPrev_writeLMPrevProg hw hb (by omega) hp_lt s₁ hj', hprev₁]
    · simp only [hs'_def, hn_pos, ↓reduceIte, hprev₁]
      split_ifs with hb_eq
      · exact hb_eq ▸ rfl
      · rfl

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
