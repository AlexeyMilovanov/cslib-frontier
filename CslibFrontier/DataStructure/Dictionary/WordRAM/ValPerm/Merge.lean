/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Basic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Sorted-Merge Pointer Builder (`buildNextPrevMergeProg`)

Constructs bit-packed `next` and `prev` partial-bijection pointer arrays (`EncPtrs`) by performing
a linear two-pointer merge over two strictly sorted key/index tables (`oldKey`/`oldIdx` and
`newKey`/`newIdx`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.NextPrevMergeEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.encNextPrevMergeEnv`: 14-word layout for the input key
  and index arrays and output `next`/`prev` arrays.
* `Cslib.DataStructure.Dictionary.WordRAM.NextPrevMergeValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.BuildNextPrevMergePre`: memory-layout validity and
  `Prop`-valued realization precondition structures.
* `Cslib.DataStructure.Dictionary.WordRAM.buildNextPrevMergeProg`: `Memory.Prog` sorted merge
  constructing `next` and `prev`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.buildNextPrevMergeProg_framedTriple`: framed triple with
  cost `2 * e.ptrWords + 16 * (e.oldLen + e.newLen)` and frame `e.outReg`.
* `Cslib.DataStructure.Dictionary.WordRAM.realizes_buildNextPrevMergeProg`: uniform exact-basis
  realization of `buildNextPrevMergeProg`.

## Implementation notes

* **Potential function:** `mergeRank e st = (e.oldLen - st.1) + (e.newLen - st.2)`. Each iteration
  strictly advances `st.1`, `st.2`, or both (jumping `st.1 := oldLen` when `st.2` reaches `newLen`
  so the single-comparison guard `st.1 < oldLen` terminates cleanly).
* **Named bound accessors:** Individual frontier-bound lemmas on `NextPrevMergeValid` replace
  nested conjunction projections across the merge framed-triple and realization proofs.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Environment, Regions, Specifications, and Program -/

/-- Environment for building `next`/`prev` relocation pointers by merging two sorted key arrays. -/
structure NextPrevMergeEnv where
  /-- Base address of the strictly sorted old keys. -/
  oldKeyBase : ℕ
  /-- Base address of the old slot indices. -/
  oldIdxBase : ℕ
  /-- Base address of the strictly sorted new keys. -/
  newKeyBase : ℕ
  /-- Base address of the new slot indices. -/
  newIdxBase : ℕ
  /-- Base address of the output `next` pointer array. -/
  nextBase : ℕ
  /-- Base address of the output `prev` pointer array. -/
  prevBase : ℕ
  /-- Word length of each pointer array (`packedWords len ptrBits w`). -/
  ptrWords : ℕ
  /-- Total slot capacity (`oldLen ≤ len`, `newLen ≤ len`, `len < 2 ^ ptrBits`). -/
  len : ℕ
  /-- Number of old entries. -/
  oldLen : ℕ
  /-- Number of new entries. -/
  newLen : ℕ
  /-- Bit-width per key (`≤ w`). -/
  keyBits : ℕ
  /-- Bit-width per slot index (`≤ w`). -/
  idxBits : ℕ
  /-- Bit-width per pointer (`≤ w`). -/
  ptrBits : ℕ
  /-- Machine word width (`> 0`). -/
  w : ℕ
  deriving DecidableEq

/-- Faithful 14-word encoding of `NextPrevMergeEnv`. -/
word_enc_structure encNextPrevMergeEnv : NextPrevMergeEnv where
  oldKeyBase : wordWords,
  oldIdxBase : wordWords,
  newKeyBase : wordWords,
  newIdxBase : wordWords,
  nextBase : wordWords,
  prevBase : wordWords,
  ptrWords : wordWords,
  len : wordWords,
  oldLen : wordWords,
  newLen : wordWords,
  keyBits : wordWords,
  idxBits : wordWords,
  ptrBits : wordWords,
  w : wordWords

instance : WordEncoding NextPrevMergeEnv := ⟨14, encNextPrevMergeEnv⟩

namespace NextPrevMergeEnv

/-- Input word region occupied by active old/new key and index arrays. -/
@[expose, region_simps] def inReg (e : NextPrevMergeEnv) : Set ℕ :=
  (if 0 < e.oldLen then
    Set.Ico e.oldKeyBase (e.oldKeyBase + packedWords e.oldLen e.keyBits e.w) ∪
    Set.Ico e.oldIdxBase (e.oldIdxBase + packedWords e.oldLen e.idxBits e.w)
  else ∅) ∪
  (if 0 < e.newLen then
    Set.Ico e.newKeyBase (e.newKeyBase + packedWords e.newLen e.keyBits e.w) ∪
    Set.Ico e.newIdxBase (e.newIdxBase + packedWords e.newLen e.idxBits e.w)
  else ∅)

/-- Output word region occupied by `nextBase`. -/
@[expose, region_simps] def nextReg (e : NextPrevMergeEnv) : Set ℕ :=
  Set.Ico e.nextBase (e.nextBase + e.ptrWords)

/-- Output word region occupied by `prevBase`. -/
@[expose, region_simps] def prevReg (e : NextPrevMergeEnv) : Set ℕ :=
  Set.Ico e.prevBase (e.prevBase + e.ptrWords)

/-- Combined output word region `nextReg ∪ prevReg`. -/
@[expose, region_simps] def outReg (e : NextPrevMergeEnv) : Set ℕ :=
  e.nextReg ∪ e.prevReg

end NextPrevMergeEnv

/-- Validity predicate for `buildNextPrevMergeProg`. -/
structure NextPrevMergeValid (w : ℕ) (e : NextPrevMergeEnv) (s : Memory.State) : Prop where
  /-- Machine word width matches `w`. -/
  w_eq : e.w = w
  /-- Machine word width is positive. -/
  w_pos : 0 < w
  /-- Key bit-width fits in a machine word. -/
  keyBits_le : e.keyBits ≤ w
  /-- Index bit-width fits in a machine word. -/
  idxBits_le : e.idxBits ≤ w
  /-- Pointer bit-width fits in a machine word. -/
  ptrBits_le : e.ptrBits ≤ w
  /-- Capacity `len` is strictly below `2 ^ ptrBits`. -/
  len_lt : e.len < 2 ^ e.ptrBits
  /-- `oldLen ≤ len`. -/
  oldLen_le : e.oldLen ≤ e.len
  /-- `newLen ≤ len`. -/
  newLen_le : e.newLen ≤ e.len
  /-- `ptrWords` matches `packedWords len ptrBits w`. -/
  ptrWords_eq : e.ptrWords = packedWords e.len e.ptrBits w
  /-- All input and output regions lie below the frontier. -/
  all_lt : ∀ x ∈ e.inReg ∪ e.outReg, x < s.frontier
  /-- `nextReg` and `prevReg` are disjoint. -/
  disj_out : Disjoint e.nextReg e.prevReg
  /-- `outReg` and `inReg` are disjoint. -/
  disj_io : Disjoint e.outReg e.inReg

/-- Exact realization precondition for `buildNextPrevMergeProg`. -/
structure BuildNextPrevMergePre (w : ℕ) (e : NextPrevMergeEnv) (s : Memory.State) : Prop where
  /-- Memory layout and disjointness validity of `e` at `s`. -/
  valid : NextPrevMergeValid w e s
  /-- Every old slot index lies in `[0, e.len)`. -/
  oldIdx_lt : ∀ a < e.oldLen, readPacked e.oldIdxBase e.idxBits w s.mem a < e.len
  /-- Every new slot index lies in `[0, e.len)`. -/
  newIdx_lt : ∀ b < e.newLen, readPacked e.newIdxBase e.idxBits w s.mem b < e.len

private def mergeStepProg (x : NextPrevMergeEnv × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let e := x.1
  let po := x.2.1
  let pn := x.2.2
  let ko ← readPackedGenProg (((e.oldKeyBase, 0), (e.keyBits, e.w)), po)
  let kn ← readPackedGenProg (((e.newKeyBase, 0), (e.keyBits, e.w)), pn)
  if ko < kn then
    pure (po + 1, pn)
  else if kn < ko then
    if pn + 1 = e.newLen then pure (e.oldLen, pn + 1) else pure (po, pn + 1)
  else
    let io ← readPackedGenProg (((e.oldIdxBase, 0), (e.idxBits, e.w)), po)
    let inew ← readPackedGenProg (((e.newIdxBase, 0), (e.idxBits, e.w)), pn)
    writePackedGenProg ((((e.nextBase, 0), (e.ptrBits, e.w)), io), inew + 1)
    writePackedGenProg ((((e.prevBase, 0), (e.ptrBits, e.w)), inew), io + 1)
    if pn + 1 = e.newLen then pure (e.oldLen, pn + 1) else pure (po + 1, pn + 1)

/-- Build bit-packed `next` and `prev` relocation pointer arrays by merging two sorted arrays. -/
def buildNextPrevMergeProg (e : NextPrevMergeEnv) : Memory.Prog Unit := do
  fillConstProg e.nextBase 0 e.ptrWords
  fillConstProg e.prevBase 0 e.ptrWords
  let po0 := if e.newLen = 0 then e.oldLen else 0
  let _ ← boundedWhile (fun e st => st.1 < e.oldLen) mergeStepProg e
    (e.oldLen + e.newLen) (po0, 0)
  pure ()

/-! ## Bounds, Semantic Merge Maps, and Loop Invariant -/

section MergeInternals

section ValidBounds

variable {w : ℕ} {e : NextPrevMergeEnv} {s : Memory.State}

private theorem NextPrevMergeValid.oldKeyBase_add_le (hv : NextPrevMergeValid w e s)
    (ho : 0 < e.oldLen) : e.oldKeyBase + packedWords e.oldLen e.keyBits w ≤ s.frontier :=
  packedWords_add_le_of_subset
    (fun _ ha => Or.inl (Or.inl (by simpa [NextPrevMergeEnv.inReg, ho, hv.w_eq] using Or.inl ha)))
    hv.all_lt

private theorem NextPrevMergeValid.oldIdxBase_add_le (hv : NextPrevMergeValid w e s)
    (ho : 0 < e.oldLen) : e.oldIdxBase + packedWords e.oldLen e.idxBits w ≤ s.frontier :=
  packedWords_add_le_of_subset
    (fun _ ha => Or.inl (Or.inl (by simpa [NextPrevMergeEnv.inReg, ho, hv.w_eq] using Or.inr ha)))
    hv.all_lt

private theorem NextPrevMergeValid.newKeyBase_add_le (hv : NextPrevMergeValid w e s)
    (hn : 0 < e.newLen) : e.newKeyBase + packedWords e.newLen e.keyBits w ≤ s.frontier :=
  packedWords_add_le_of_subset
    (fun _ ha => Or.inl (Or.inr (by simpa [NextPrevMergeEnv.inReg, hn, hv.w_eq] using Or.inl ha)))
    hv.all_lt

private theorem NextPrevMergeValid.newIdxBase_add_le (hv : NextPrevMergeValid w e s)
    (hn : 0 < e.newLen) : e.newIdxBase + packedWords e.newLen e.idxBits w ≤ s.frontier :=
  packedWords_add_le_of_subset
    (fun _ ha => Or.inl (Or.inr (by simpa [NextPrevMergeEnv.inReg, hn, hv.w_eq] using Or.inr ha)))
    hv.all_lt

private theorem NextPrevMergeValid.nextBase_add_le (hv : NextPrevMergeValid w e s) :
    e.nextBase + e.ptrWords ≤ s.frontier :=
  ico_add_le_of_subset (hv.ptrWords_eq ▸ by simp [packedWords])
    (fun _ ha => Or.inr (Or.inl ha)) hv.all_lt

private theorem NextPrevMergeValid.prevBase_add_le (hv : NextPrevMergeValid w e s) :
    e.prevBase + e.ptrWords ≤ s.frontier :=
  ico_add_le_of_subset (hv.ptrWords_eq ▸ by simp [packedWords])
    (fun _ ha => Or.inr (Or.inr ha)) hv.all_lt

private theorem NextPrevMergeValid.of_frontier {t : Memory.State} (hv : NextPrevMergeValid w e s)
    (hfr : t.frontier = s.frontier) : NextPrevMergeValid w e t :=
  { hv with all_lt := fun x hx => hfr ▸ hv.all_lt x hx }

private theorem NextPrevMergeValid.in_preserved {t : Memory.State}
    (hv : NextPrevMergeValid w e s) (hmod : Memory.Modifies e.outReg s t) :
    (∀ a : Fin e.oldLen,
      readPacked e.oldKeyBase e.keyBits w t.mem a.val =
        readPacked e.oldKeyBase e.keyBits w s.mem a.val ∧
      readPacked e.oldIdxBase e.idxBits w t.mem a.val =
        readPacked e.oldIdxBase e.idxBits w s.mem a.val) ∧
    (∀ b : Fin e.newLen,
      readPacked e.newKeyBase e.keyBits w t.mem b.val =
        readPacked e.newKeyBase e.keyBits w s.mem b.val ∧
      readPacked e.newIdxBase e.idxBits w t.mem b.val =
        readPacked e.newIdxBase e.idxBits w s.mem b.val) := by
  have ho_pos : ∀ a : Fin e.oldLen, 0 < e.oldLen := fun a => Nat.zero_lt_of_lt a.isLt
  have hn_pos : ∀ b : Fin e.newLen, 0 < e.newLen := fun b => Nat.zero_lt_of_lt b.isLt
  have hpres (b len bits idx : ℕ) (hidx : idx < len)
      (hsub : Set.Ico b (b + packedWords len bits w) ⊆ e.inReg) :
      readPacked b bits w t.mem idx = readPacked b bits w s.mem idx :=
    readPacked_congr hv.w_pos (fun x hx => hmod.mem_eq_of_disjoint hv.disj_io
      (hv.all_lt x (Or.inl (hsub hx))) (hsub hx)) hidx
  refine ⟨fun a => ⟨hpres _ _ _ a.val a.isLt fun x hx => Or.inl (by
      simp only [ho_pos a, ↓reduceIte, hv.w_eq]
      exact Or.inl hx),
    hpres _ _ _ a.val a.isLt fun x hx => Or.inl (by
      simp only [ho_pos a, ↓reduceIte, hv.w_eq]
      exact Or.inr hx)⟩,
    fun b => ⟨hpres _ _ _ b.val b.isLt fun x hx => Or.inr (by
      simp only [hn_pos b, ↓reduceIte, hv.w_eq]
      exact Or.inl hx),
    hpres _ _ _ b.val b.isLt fun x hx => Or.inr (by
      simp only [hn_pos b, ↓reduceIte, hv.w_eq]
      exact Or.inr hx)⟩⟩

end ValidBounds

private noncomputable def mergeNF {len oldLen newLen : ℕ}
    (oldKey : Fin oldLen → ℕ) (newKey : Fin newLen → ℕ)
    (oldIdx : Fin oldLen → Fin len) (newIdx : Fin newLen → Fin len)
    (po pn : ℕ) (i : Fin len) : Option (Fin len) :=
  letI := Classical.propDecidable
  if h : ∃ a : Fin oldLen, ∃ b : Fin newLen,
      a.val < po ∧ b.val < pn ∧ oldIdx a = i ∧ oldKey a = newKey b
  then some (newIdx h.choose_spec.choose) else none

private noncomputable def mergePF {len oldLen newLen : ℕ}
    (oldKey : Fin oldLen → ℕ) (newKey : Fin newLen → ℕ)
    (oldIdx : Fin oldLen → Fin len) (newIdx : Fin newLen → Fin len)
    (po pn : ℕ) (j : Fin len) : Option (Fin len) :=
  letI := Classical.propDecidable
  if h : ∃ a : Fin oldLen, ∃ b : Fin newLen,
      a.val < po ∧ b.val < pn ∧ newIdx b = j ∧ oldKey a = newKey b
  then some (oldIdx h.choose) else none

private theorem mergeNF_iff {len oldLen newLen : ℕ}
    {oldKey : Fin oldLen → ℕ} {newKey : Fin newLen → ℕ}
    {oldIdx : Fin oldLen → Fin len} {newIdx : Fin newLen → Fin len}
    (hsn : StrictMono newKey) (hio : Function.Injective oldIdx) (po pn : ℕ)
    (i j : Fin len) :
    mergeNF oldKey newKey oldIdx newIdx po pn i = some j ↔
      ∃ a : Fin oldLen, ∃ b : Fin newLen,
        a.val < po ∧ b.val < pn ∧ oldIdx a = i ∧ newIdx b = j ∧ oldKey a = newKey b := by
  classical
  dsimp only [mergeNF]
  split_ifs with h
  · obtain ⟨ha_lt, hb_lt, hia₀, hk₀⟩ := h.choose_spec.choose_spec
    constructor
    · intro hj
      exact ⟨h.choose, h.choose_spec.choose, ha_lt, hb_lt, hia₀, Option.some.inj hj, hk₀⟩
    · rintro ⟨a, b, _, _, hia, hjb, hk⟩
      have ha : h.choose = a := hio (hia₀.trans hia.symm)
      have hb : h.choose_spec.choose = b := hsn.injective (hk₀.symm.trans (by rw [ha, hk]))
      rw [hb, hjb]
  · exact ⟨(fun h' => by cases h'), fun ⟨a, b, ha, hb, hi, _, hk⟩ =>
      absurd ⟨a, b, ha, hb, hi, hk⟩ h⟩

private theorem mergePF_iff {len oldLen newLen : ℕ}
    {oldKey : Fin oldLen → ℕ} {newKey : Fin newLen → ℕ}
    {oldIdx : Fin oldLen → Fin len} {newIdx : Fin newLen → Fin len}
    (hso : StrictMono oldKey) (hin : Function.Injective newIdx) (po pn : ℕ)
    (i j : Fin len) :
    mergePF oldKey newKey oldIdx newIdx po pn j = some i ↔
      ∃ a : Fin oldLen, ∃ b : Fin newLen,
        a.val < po ∧ b.val < pn ∧ oldIdx a = i ∧ newIdx b = j ∧ oldKey a = newKey b := by
  classical
  dsimp only [mergePF]
  split_ifs with h
  · obtain ⟨ha_lt, hb_lt, hjb₀, hk₀⟩ := h.choose_spec.choose_spec
    constructor
    · intro hi
      exact ⟨h.choose, h.choose_spec.choose, ha_lt, hb_lt, Option.some.inj hi, hjb₀, hk₀⟩
    · rintro ⟨a, b, _, _, hia, hjb, hk⟩
      have hb : h.choose_spec.choose = b := hin (hjb₀.trans hjb.symm)
      have ha : h.choose = a := hso.injective (hk₀.trans (by rw [hb, hk]))
      rw [ha, hia]
  · exact ⟨(fun h' => by cases h'), fun ⟨a, b, ha, hb, _, hj, hk⟩ =>
      absurd ⟨a, b, ha, hb, hj, hk⟩ h⟩

private structure MergeInv (w : ℕ) (e : NextPrevMergeEnv) (s₀ : Memory.State)
    (oldKey : Fin e.oldLen → ℕ) (newKey : Fin e.newLen → ℕ)
    (oldIdx : Fin e.oldLen → Fin e.len) (newIdx : Fin e.newLen → Fin e.len)
    (st : ℕ × ℕ) (t : Memory.State) : Prop where
  fr : t.frontier = s₀.frontier
  wf : Memory.WellFormed w t
  mod : Memory.Modifies e.outReg s₀ t
  po_le : st.1 ≤ e.oldLen
  pn_le : st.2 ≤ e.newLen
  new_zero : e.newLen = 0 → st.1 = e.oldLen ∧ st.2 = 0
  pn_lt : 0 < e.newLen → st.1 < e.oldLen → st.2 < e.newLen
  lt_old : ∀ a : Fin e.oldLen, ∀ b : Fin e.newLen,
    a.val < st.1 → st.2 ≤ b.val → oldKey a < newKey b
  lt_new : ∀ a : Fin e.oldLen, ∀ b : Fin e.newLen,
    st.1 ≤ a.val → b.val < st.2 → newKey b < oldKey a
  next_enc : EncPtrs e.nextBase e.ptrBits w e.len (mergeNF oldKey newKey oldIdx newIdx st.1 st.2)
    t.mem
  prev_enc : EncPtrs e.prevBase e.ptrBits w e.len (mergePF oldKey newKey oldIdx newIdx st.1 st.2)
    t.mem

private structure MergeStepSafe (w : ℕ) (x : NextPrevMergeEnv × (ℕ × ℕ)) (s : Memory.State) :
    Prop where
  valid : NextPrevMergeValid w x.1 s
  po_lt : x.2.1 < x.1.oldLen
  pn_lt : x.2.2 < x.1.newLen
  oldIdx_lt : readPacked x.1.oldIdxBase x.1.idxBits w s.mem x.2.1 < x.1.len
  newIdx_lt : readPacked x.1.newIdxBase x.1.idxBits w s.mem x.2.2 < x.1.len

private def mergeRank (e : NextPrevMergeEnv) (st : ℕ × ℕ) : ℕ :=
  (e.oldLen - st.1) + (e.newLen - st.2)

private def mergeNextLtNew (e : NextPrevMergeEnv) (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.2 + 1 = e.newLen then (e.oldLen, st.2 + 1) else (st.1, st.2 + 1)

private def mergeNextEq (e : NextPrevMergeEnv) (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.2 + 1 = e.newLen then (e.oldLen, st.2 + 1) else (st.1 + 1, st.2 + 1)

private def mergeInitPo (e : NextPrevMergeEnv) : ℕ :=
  if e.newLen = 0 then e.oldLen else 0

private def mergeWriteNextState (w : ℕ) (e : NextPrevMergeEnv) (s : Memory.State)
    (idxo idxn : ℕ) : Memory.State :=
  ⟨writePacked e.nextBase e.ptrBits w s.mem idxo (idxn + 1), s.frontier⟩

private def mergeWriteBothState (w : ℕ) (e : NextPrevMergeEnv) (s : Memory.State)
    (idxo idxn : ℕ) : Memory.State :=
  ⟨writePacked e.prevBase e.ptrBits w
    (writePacked e.nextBase e.ptrBits w s.mem idxo (idxn + 1)) idxn (idxo + 1), s.frontier⟩

section MergeStepLemmas

variable {w : ℕ} {s₀ t : Memory.State} {e : NextPrevMergeEnv}
  {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
  {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}

private theorem merge_encPtrs_step
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    {po pn : ℕ}
    (hn_enc : EncPtrs e.nextBase e.ptrBits w e.len
      (mergeNF oldKey newKey oldIdx newIdx po pn) t.mem)
    (hp_enc : EncPtrs e.prevBase e.ptrBits w e.len
      (mergePF oldKey newKey oldIdx newIdx po pn) t.mem)
    (po' pn' : ℕ)
    (hiff : ∀ (a : Fin e.oldLen) (b : Fin e.newLen),
      (a.val < po ∧ b.val < pn ∧ oldKey a = newKey b) ↔
      (a.val < po' ∧ b.val < pn' ∧ oldKey a = newKey b)) :
    EncPtrs e.nextBase e.ptrBits w e.len (mergeNF oldKey newKey oldIdx newIdx po' pn') t.mem ∧
    EncPtrs e.prevBase e.ptrBits w e.len (mergePF oldKey newKey oldIdx newIdx po' pn') t.mem := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [hn_enc i]
    congr 1
    refine Option.ext fun j => ?_
    rw [mergeNF_iff hsn hio, mergeNF_iff hsn hio]
    exact ⟨fun ⟨a, b, ha, hb, hi, hj, hk⟩ =>
        let ⟨ha', hb', hk'⟩ := (hiff a b).mp ⟨ha, hb, hk⟩
        ⟨a, b, ha', hb', hi, hj, hk'⟩,
      fun ⟨a, b, ha, hb, hi, hj, hk⟩ =>
        let ⟨ha', hb', hk'⟩ := (hiff a b).mpr ⟨ha, hb, hk⟩
        ⟨a, b, ha', hb', hi, hj, hk'⟩⟩
  · rw [hp_enc j]
    congr 1
    refine Option.ext fun i => ?_
    rw [mergePF_iff hso hin, mergePF_iff hso hin]
    exact ⟨fun ⟨a, b, ha, hb, hi, hj, hk⟩ =>
        let ⟨ha', hb', hk'⟩ := (hiff a b).mp ⟨ha, hb, hk⟩
        ⟨a, b, ha', hb', hi, hj, hk'⟩,
      fun ⟨a, b, ha, hb, hi, hj, hk⟩ =>
        let ⟨ha', hb', hk'⟩ := (hiff a b).mpr ⟨ha, hb, hk⟩
        ⟨a, b, ha', hb', hi, hj, hk'⟩⟩

private theorem mergeStep_lt_old_spec
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (hlt : oldKey ⟨st.1, hguard⟩ < newKey ⟨st.2, hpn⟩) :
    MergeInv w e s₀ oldKey newKey oldIdx newIdx (st.1 + 1, st.2) t ∧
    mergeRank e (st.1 + 1, st.2) < mergeRank e st := by
  let poF : Fin e.oldLen := ⟨st.1, hguard⟩
  have henc := merge_encPtrs_step hso hsn hio hin hI.next_enc hI.prev_enc (st.1 + 1) st.2
    fun a b => by
    refine ⟨fun ⟨ha, hb, hk⟩ => ⟨Nat.lt_succ_of_lt ha, hb, hk⟩, fun ⟨ha, hb, hk⟩ => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | ha'
    · exact ⟨ha', hb, hk⟩
    · exfalso
      have ha_eq : a = poF := Fin.ext ha'
      subst ha_eq
      exact absurd hk (ne_of_gt (hI.lt_new poF b le_rfl hb))
  refine ⟨⟨hI.fr, hI.wf, hI.mod, hguard, hI.pn_le, fun h => by omega, fun _ _ => hpn,
    fun a b ha hb => ?_, fun a b ha hb => hI.lt_new a b (by omega) hb, henc.1, henc.2⟩,
    by dsimp only [mergeRank]; omega⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | ha'
  · exact hI.lt_old a b ha' hb
  · have ha_eq : a = poF := Fin.ext ha'
    subst ha_eq
    exact hlt.trans_le (hsn.monotone (Fin.mk_le_mk.mpr hb))

private theorem mergeStep_lt_new_end
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (hlt : newKey ⟨st.2, hpn⟩ < oldKey ⟨st.1, hguard⟩) (heq_end : st.2 + 1 = e.newLen) :
    MergeInv w e s₀ oldKey newKey oldIdx newIdx (e.oldLen, st.2 + 1) t := by
  let pnF : Fin e.newLen := ⟨st.2, hpn⟩
  have henc := merge_encPtrs_step hso hsn hio hin hI.next_enc hI.prev_enc e.oldLen (st.2 + 1)
    fun a b => by
    refine ⟨fun ⟨ha, hb, hk⟩ => ⟨ha.trans hguard, by omega, hk⟩, fun ⟨_, hb, hk⟩ => ?_⟩
    by_cases ha_lt : a.val < st.1
    · refine ⟨ha_lt, ?_, hk⟩
      by_contra hb_ge
      have hlt_ab := hI.lt_old a b ha_lt (by omega)
      omega
    · exfalso
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
      · exact absurd hk (ne_of_gt (hI.lt_new a b (by omega) hb'))
      · have hb_eq : b = pnF := Fin.ext hb'
        subst hb_eq
        exact absurd hk (ne_of_gt (hlt.trans_le (hso.monotone (Fin.mk_le_mk.mpr (by omega)))))
  refine ⟨hI.fr, hI.wf, hI.mod, le_rfl, hpn, fun h => by omega,
    fun _ hlt' => absurd hlt' (lt_irrefl _), fun _ _ _ hb => by omega,
    fun a b ha hb => ?_, henc.1, henc.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
  · exact hI.lt_new a b (hguard.le.trans ha) hb'
  · have hb_eq : b = pnF := Fin.ext hb'
    subst hb_eq
    exact hlt.trans_le (hso.monotone (Fin.mk_le_mk.mpr (hguard.le.trans ha)))

private theorem mergeStep_lt_new_spec
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (hlt : newKey ⟨st.2, hpn⟩ < oldKey ⟨st.1, hguard⟩) :
    MergeInv w e s₀ oldKey newKey oldIdx newIdx (mergeNextLtNew e st) t ∧
    mergeRank e (mergeNextLtNew e st) < mergeRank e st := by
  let pnF : Fin e.newLen := ⟨st.2, hpn⟩
  dsimp only [mergeNextLtNew]
  by_cases heq_end : st.2 + 1 = e.newLen
  · rw [ite_eq_left heq_end]
    exact ⟨mergeStep_lt_new_end hso hsn hio hin st hI hguard hpn hlt heq_end,
      by dsimp only [mergeRank]; omega⟩
  · rw [ite_eq_right heq_end]
    have henc := merge_encPtrs_step hso hsn hio hin hI.next_enc hI.prev_enc st.1 (st.2 + 1)
      fun a b => by
      refine ⟨fun ⟨ha, hb, hk⟩ => ⟨ha, by omega, hk⟩, fun ⟨ha, hb, hk⟩ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
      · exact ⟨ha, hb', hk⟩
      · exfalso
        have hb_eq : b = pnF := Fin.ext hb'
        subst hb_eq
        by_cases ha_lt : a.val < st.1
        · exact absurd hk (ne_of_lt (hI.lt_old a pnF ha_lt le_rfl))
        · exact absurd hk (ne_of_gt (hlt.trans_le (hso.monotone (Fin.mk_le_mk.mpr (by omega)))))
    refine ⟨⟨hI.fr, hI.wf, hI.mod, hguard.le, hpn, fun h => by omega, fun _ _ => by omega,
      fun a b ha hb => hI.lt_old a b ha (by omega), fun a b ha hb => ?_, henc.1, henc.2⟩,
      by dsimp only [mergeRank]; omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
    · exact hI.lt_new a b ha hb'
    · have hb_eq : b = pnF := Fin.ext hb'
      subst hb_eq
      exact hlt.trans_le (hso.monotone (Fin.mk_le_mk.mpr ha))

private theorem merge_eq_other_iff
    (hso : StrictMono oldKey)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (heq_k : oldKey ⟨st.1, hguard⟩ = newKey ⟨st.2, hpn⟩) (po' : ℕ)
    (hpo' : st.1 + 1 ≤ po' ∧ (po' ≤ st.1 + 1 ∨ st.2 + 1 = e.newLen))
    {a : Fin e.oldLen} {b : Fin e.newLen} (ha : a.val < po') (hb : b.val < st.2 + 1)
    (hk : oldKey a = newKey b) (hne : a.val ≠ st.1 ∨ b.val ≠ st.2) :
    a.val < st.1 ∧ b.val < st.2 := by
  rcases hne with hne_a | hne_b
  · have ha_lt : a.val < st.1 := by
      rcases hpo'.2 with hle | _
      · omega
      · by_contra hge
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hb' | hb'
        · exact absurd hk (ne_of_gt (hI.lt_new a b (by omega) hb'))
        · have hneq := hso (Fin.mk_lt_mk.mpr (by omega) : ⟨st.1, hguard⟩ < a)
          have hke : oldKey a = newKey ⟨st.2, hpn⟩ := (Fin.ext hb' : b = ⟨st.2, hpn⟩) ▸ hk
          exact absurd (hneq.trans_eq (hke.trans heq_k.symm)) (lt_irrefl _)
    have hb_lt : b.val < st.2 := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hb' | hb'
      · exact hb'
      · exact absurd ((Fin.ext hb' : b = ⟨st.2, hpn⟩) ▸ hk)
          (ne_of_lt (hI.lt_old a ⟨st.2, hpn⟩ ha_lt le_rfl))
    exact ⟨ha_lt, hb_lt⟩
  · have hb_lt : b.val < st.2 := by omega
    have ha_lt : a.val < st.1 := by
      by_contra hge
      exact absurd hk (ne_of_gt (hI.lt_new a b (by omega) hb_lt))
    exact ⟨ha_lt, hb_lt⟩

private theorem merge_eq_step_iff
    (hso : StrictMono oldKey) (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (heq_k : oldKey ⟨st.1, hguard⟩ = newKey ⟨st.2, hpn⟩) (po' : ℕ)
    (hpo' : st.1 + 1 ≤ po' ∧ (po' ≤ st.1 + 1 ∨ st.2 + 1 = e.newLen))
    (P : Fin e.oldLen → Fin e.newLen → Prop)
    (hP : ∀ a b, P a b → a.val ≠ st.1 ∨ b.val ≠ st.2) :
    (∃ a b, a.val < po' ∧ b.val < st.2 + 1 ∧ P a b ∧ oldKey a = newKey b) ↔
    (∃ a b, a.val < st.1 ∧ b.val < st.2 ∧ P a b ∧ oldKey a = newKey b) := by
  refine ⟨fun ⟨a, b, ha, hb, hPab, hk⟩ => ?_,
    fun ⟨a, b, ha, hb, hPab, hk⟩ => ⟨a, b, by omega, by omega, hPab, hk⟩⟩
  have hlt := merge_eq_other_iff hso st hI hguard hpn heq_k po' hpo' ha hb hk (hP a b hPab)
  exact ⟨a, b, hlt.1, hlt.2, hPab, hk⟩

private theorem merge_enc_update_one {base bits len : ℕ} {mem : ℕ → ℕ} (hw : 0 < w)
    (hlen : len < 2 ^ bits) {f f' : Fin len → Option (Fin len)} {k v : Fin len}
    (hprev : EncPtrs base bits w len f mem) (hf_eq : f' k = some v)
    (hf_ne : ∀ x ≠ k, ∀ y, f' x = some y ↔ f x = some y) :
    EncPtrs base bits w len f' (writePacked base bits w mem k.val (v.val + 1)) := fun x => by
  by_cases hx : x = k
  · subst hx
    rw [readPacked_writePacked_self _ _ _ _ _ (by
      have hv_lt := v.isLt
      omega), hf_eq]
    rfl
  · rw [readPacked_writePacked_of_ne hw _ (Fin.val_ne_of_ne hx),
      Option.ext (hf_ne x hx), hprev x]

private theorem mergeStep_eq_enc
    (hv : NextPrevMergeValid w e s₀) (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (heq_k : oldKey ⟨st.1, hguard⟩ = newKey ⟨st.2, hpn⟩) (po' : ℕ)
    (hpo' : st.1 + 1 ≤ po' ∧ (po' ≤ st.1 + 1 ∨ st.2 + 1 = e.newLen)) :
    EncPtrs e.nextBase e.ptrBits w e.len (mergeNF oldKey newKey oldIdx newIdx po' (st.2 + 1))
      (mergeWriteBothState w e t (oldIdx ⟨st.1, hguard⟩).val (newIdx ⟨st.2, hpn⟩).val).mem ∧
    EncPtrs e.prevBase e.ptrBits w e.len (mergePF oldKey newKey oldIdx newIdx po' (st.2 + 1))
      (mergeWriteBothState w e t (oldIdx ⟨st.1, hguard⟩).val (newIdx ⟨st.2, hpn⟩).val).mem := by
  let poF : Fin e.oldLen := ⟨st.1, hguard⟩
  let pnF : Fin e.newLen := ⟨st.2, hpn⟩
  have hnext_disj : Disjoint (Set.Ico e.nextBase (e.nextBase + packedWords e.len e.ptrBits w))
      (Set.Ico e.prevBase (e.prevBase + packedWords e.len e.ptrBits w)) := by
    simpa [NextPrevMergeEnv.nextReg, NextPrevMergeEnv.prevReg, hv.ptrWords_eq] using hv.disj_out
  let t₁ := writePacked e.nextBase e.ptrBits w t.mem (oldIdx poF).val ((newIdx pnF).val + 1)
  have hprev_wr : EncPtrs e.prevBase e.ptrBits w e.len
      (mergePF oldKey newKey oldIdx newIdx st.1 st.2) t₁ := fun j => by
    rw [readPacked_writePacked_ico_disjoint hv.w_pos j.isLt (oldIdx poF).isLt hnext_disj.symm,
      hI.prev_enc j]
  refine ⟨fun i => ?_, merge_enc_update_one hv.w_pos hv.len_lt hprev_wr
    ((mergePF_iff hso hin _ _ (oldIdx poF) (newIdx pnF)).mpr
      ⟨poF, pnF, hpo'.1, Nat.lt_succ_self _, rfl, rfl, heq_k⟩)
    fun x hx i => ?_⟩
  · -- `next` array is untouched by the write to `prev`, and updated at `oldIdx poF`
    dsimp only [mergeWriteBothState]
    rw [readPacked_writePacked_ico_disjoint hv.w_pos i.isLt (newIdx pnF).isLt hnext_disj]
    exact merge_enc_update_one hv.w_pos hv.len_lt hI.next_enc
      ((mergeNF_iff hsn hio _ _ (oldIdx poF) (newIdx pnF)).mpr
        ⟨poF, pnF, hpo'.1, Nat.lt_succ_self _, rfl, rfl, heq_k⟩)
      (fun x hx j => by
        rw [mergeNF_iff hsn hio, mergeNF_iff hsn hio]
        simpa only [and_assoc] using merge_eq_step_iff hso st hI hguard hpn heq_k po' hpo'
          (fun a b => oldIdx a = x ∧ newIdx b = j)
          (fun a _ h =>
            Or.inl (Fin.val_ne_of_ne fun he => hx (h.1.symm.trans (congrArg oldIdx he)))))
      i
  · -- `prev` array is updated at `newIdx pnF`
    rw [mergePF_iff hso hin, mergePF_iff hso hin]
    simpa only [and_assoc] using merge_eq_step_iff hso st hI hguard hpn heq_k po' hpo'
      (fun a b => oldIdx a = i ∧ newIdx b = x)
      (fun _ b h => Or.inr (Fin.val_ne_of_ne fun he => hx (h.2.symm.trans (congrArg newIdx he))))

private theorem mergeStep_eq_spec
    (hv : NextPrevMergeValid w e s₀) (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (heq_k : oldKey ⟨st.1, hguard⟩ = newKey ⟨st.2, hpn⟩)
    (hmod_step : Memory.Modifies e.outReg t
      (mergeWriteBothState w e t (oldIdx ⟨st.1, hguard⟩).val (newIdx ⟨st.2, hpn⟩).val))
    (hwt₂ : Memory.WellFormed w
      (mergeWriteBothState w e t (oldIdx ⟨st.1, hguard⟩).val (newIdx ⟨st.2, hpn⟩).val)) :
    MergeInv w e s₀ oldKey newKey oldIdx newIdx (mergeNextEq e st)
      (mergeWriteBothState w e t (oldIdx ⟨st.1, hguard⟩).val (newIdx ⟨st.2, hpn⟩).val) ∧
    mergeRank e (mergeNextEq e st) < mergeRank e st := by
  let poF : Fin e.oldLen := ⟨st.1, hguard⟩
  let pnF : Fin e.newLen := ⟨st.2, hpn⟩
  dsimp only [mergeNextEq]
  by_cases heq_end : st.2 + 1 = e.newLen
  · rw [ite_eq_left heq_end]
    have henc := mergeStep_eq_enc hv hso hsn hio hin st hI hguard hpn heq_k e.oldLen
      ⟨hguard, Or.inr heq_end⟩
    refine ⟨⟨hI.fr, hwt₂, hI.mod.trans hmod_step, le_rfl, hpn, fun h => by omega,
      fun _ hlt => absurd hlt (lt_irrefl _), fun _ _ _ hb => by omega, fun _ _ ha _ => by omega,
      henc.1, henc.2⟩, by dsimp only [mergeRank]; omega⟩
  · rw [ite_eq_right heq_end]
    have henc := mergeStep_eq_enc hv hso hsn hio hin st hI hguard hpn heq_k (st.1 + 1)
      ⟨le_rfl, Or.inl le_rfl⟩
    refine ⟨⟨hI.fr, hwt₂, hI.mod.trans hmod_step, hguard, hpn, fun h => by omega,
      fun _ _ => by omega, fun a b ha hb => ?_, fun a b ha hb => ?_, henc.1, henc.2⟩,
      by dsimp only [mergeRank]; omega⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | ha'
      · exact hI.lt_old a b ha' (by omega)
      · have ha_eq : a = poF := Fin.ext ha'
        subst ha_eq
        exact heq_k ▸ hsn (Fin.mk_lt_mk.mpr (by omega))
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
      · exact hI.lt_new a b (by omega) hb'
      · have hb_eq : b = pnF := Fin.ext hb'
        subst hb_eq
        exact heq_k ▸ hso (Fin.mk_lt_mk.mpr (by omega))

private theorem mergeStep_read_fts {s : Memory.State} {st : ℕ × ℕ}
    (hv : NextPrevMergeValid w e s) (hpo : st.1 < e.oldLen) (hpn : st.2 < e.newLen) :
    Memory.FramedTriple w s (readPackedGenProg (((e.oldKeyBase, 0), e.keyBits, w), st.1)) 2 ∅
      (fun r t' => r = readPacked e.oldKeyBase e.keyBits w s.mem st.1 ∧ t' = s) ∧
    Memory.FramedTriple w s (readPackedGenProg (((e.newKeyBase, 0), e.keyBits, w), st.2)) 2 ∅
      (fun r t' => r = readPacked e.newKeyBase e.keyBits w s.mem st.2 ∧ t' = s) ∧
    Memory.FramedTriple w s (readPackedGenProg (((e.oldIdxBase, 0), e.idxBits, w), st.1)) 2 ∅
      (fun r t' => r = readPacked e.oldIdxBase e.idxBits w s.mem st.1 ∧ t' = s) ∧
    Memory.FramedTriple w s (readPackedGenProg (((e.newIdxBase, 0), e.idxBits, w), st.2)) 2 ∅
      (fun r t' => r = readPacked e.newIdxBase e.idxBits w s.mem st.2 ∧ t' = s) :=
  have ho_pos : 0 < e.oldLen := Nat.zero_lt_of_lt hpo
  have hn_pos : 0 < e.newLen := Nat.zero_lt_of_lt hpn
  ⟨framedTriple_readPacked0 hv.w_pos hpo (hv.oldKeyBase_add_le ho_pos),
   framedTriple_readPacked0 hv.w_pos hpn (hv.newKeyBase_add_le hn_pos),
   framedTriple_readPacked0 hv.w_pos hpo (hv.oldIdxBase_add_le ho_pos),
   framedTriple_readPacked0 hv.w_pos hpn (hv.newIdxBase_add_le hn_pos)⟩

private theorem mergeStep_write_fts {idxo idxn : ℕ} {s : Memory.State}
    (hv : NextPrevMergeValid w e s) (hwf : Memory.WellFormed w s)
    (hio : idxo < e.len) (hin : idxn < e.len) :
    Memory.FramedTriple w s (writePackedGenProg ((((e.nextBase, 0), e.ptrBits, w), idxo), idxn + 1))
      4 e.outReg (fun r t' => r = () ∧ t' = mergeWriteNextState w e s idxo idxn) ∧
    Memory.FramedTriple w (mergeWriteNextState w e s idxo idxn)
      (writePackedGenProg ((((e.prevBase, 0), e.ptrBits, w), idxn), idxo + 1))
      4 e.outReg (fun r t' => r = () ∧ t' = mergeWriteBothState w e s idxo idxn) := by
  have hws₁ : Memory.WellFormed w (mergeWriteNextState w e s idxo idxn) :=
    ⟨hwf.frontier_fits, writePacked_lt_two_pow hv.ptrBits_le hwf.mem_fits _ _⟩
  exact ⟨(framedTriple_writePacked0 hv.w_pos hv.ptrBits_le hio hwf
      (hv.ptrWords_eq ▸ hv.nextBase_add_le)
      (fun _ ha => Or.inl (by
        simpa [NextPrevMergeEnv.nextReg, hv.ptrWords_eq, hv.w_eq] using ha))).mono le_rfl
      fun _ _ h => ⟨rfl, h.2⟩,
    (framedTriple_writePacked0 hv.w_pos hv.ptrBits_le hin hws₁
      (hv.ptrWords_eq ▸ hv.prevBase_add_le)
      (fun _ ha => Or.inr (by
        simpa [NextPrevMergeEnv.prevReg, hv.ptrWords_eq, hv.w_eq] using ha))).mono le_rfl
      fun _ _ h => ⟨rfl, h.2⟩⟩

private theorem mergeStep_eq_framed
    (hv : NextPrevMergeValid w e s₀) (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) (hpn : st.2 < e.newLen)
    (heq_k : oldKey ⟨st.1, hguard⟩ = newKey ⟨st.2, hpn⟩)
    (hko_eq : readPacked e.oldKeyBase e.keyBits w t.mem st.1 = oldKey ⟨st.1, hguard⟩)
    (hkn_eq : readPacked e.newKeyBase e.keyBits w t.mem st.2 = newKey ⟨st.2, hpn⟩)
    (hio_eq : readPacked e.oldIdxBase e.idxBits w t.mem st.1 = (oldIdx ⟨st.1, hguard⟩).val)
    (hin_eq : readPacked e.newIdxBase e.idxBits w t.mem st.2 = (newIdx ⟨st.2, hpn⟩).val) :
    Memory.FramedTriple w t (mergeStepProg (e, st)) 16 e.outReg fun st' t' =>
      MergeInv w e s₀ oldKey newKey oldIdx newIdx st' t' ∧
      mergeRank e st' < mergeRank e st := by
  let poF : Fin e.oldLen := ⟨st.1, hguard⟩
  let pnF : Fin e.newLen := ⟨st.2, hpn⟩
  obtain ⟨hko_ft, hkn_ft, hio_ft, hin_ft⟩ :=
    mergeStep_read_fts (hv.of_frontier hI.fr) hguard hpn
  obtain ⟨hwn_ft, hwp_ft⟩ :=
    mergeStep_write_fts (hv.of_frontier hI.fr) hI.wf (oldIdx poF).isLt (newIdx pnF).isLt
  have hwt₁ : Memory.WellFormed w (mergeWriteNextState w e t (oldIdx poF).val (newIdx pnF).val) :=
    ⟨hI.wf.frontier_fits, writePacked_lt_two_pow hv.ptrBits_le hI.wf.mem_fits _ _⟩
  have hwt₂ : Memory.WellFormed w (mergeWriteBothState w e t (oldIdx poF).val (newIdx pnF).val) :=
    ⟨hI.wf.frontier_fits, writePacked_lt_two_pow hv.ptrBits_le hwt₁.mem_fits _ _⟩
  have hmod₁ : Memory.Modifies e.outReg t
      (mergeWriteNextState w e t (oldIdx poF).val (newIdx pnF).val) := by
    obtain ⟨_, _, _, _, _, hm, _, heq⟩ := Memory.FramedTriple.exists_eq hwn_ft
    exact heq ▸ hm
  have hmod₂ : Memory.Modifies e.outReg
      (mergeWriteNextState w e t (oldIdx poF).val (newIdx pnF).val)
      (mergeWriteBothState w e t (oldIdx poF).val (newIdx pnF).val) := by
    obtain ⟨_, _, _, _, _, hm, _, heq⟩ := Memory.FramedTriple.exists_eq hwp_ft
    exact heq ▸ hm
  have hspec := mergeStep_eq_spec hv hso hsn hio hin st hI hguard hpn heq_k
    (hmod₁.trans hmod₂) hwt₂
  have hnot_lt : ¬ oldKey ⟨st.1, hguard⟩ < newKey ⟨st.2, hpn⟩ := Nat.not_lt.mpr heq_k.ge
  have hnot_gt : ¬ newKey ⟨st.2, hpn⟩ < oldKey ⟨st.1, hguard⟩ := Nat.not_lt.mpr heq_k.le
  -- Execute the matching-key branch of `mergeStepProg`: read keys/indices and write `next`/`prev`
  unfold mergeStepProg
  dsimp only
  rw [hv.w_eq]
  framed_walk [hko_eq, hkn_eq, hio_eq, hin_eq, hnot_lt, hnot_gt]
  · simpa [mergeNextEq, poF, pnF, *] using hspec
  · simpa [mergeNextEq, poF, pnF, *] using hspec

private theorem mergeStep_spec
    (hv : NextPrevMergeValid w e s₀) (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (ho : ∀ a : Fin e.oldLen,
      readPacked e.oldKeyBase e.keyBits w s₀.mem a.val = oldKey a ∧
      readPacked e.oldIdxBase e.idxBits w s₀.mem a.val = (oldIdx a).val)
    (hn : ∀ b : Fin e.newLen,
      readPacked e.newKeyBase e.keyBits w s₀.mem b.val = newKey b ∧
      readPacked e.newIdxBase e.idxBits w s₀.mem b.val = (newIdx b).val)
    (st : ℕ × ℕ) (hI : MergeInv w e s₀ oldKey newKey oldIdx newIdx st t)
    (hguard : st.1 < e.oldLen) :
    MergeStepSafe w (e, st) t ∧
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (mergeStepProg (e, st))) ∧
    memoryCost (mergeStepProg (e, st)) t ≤ 16 ∧
    Memory.Modifies e.outReg t ((Memory.spec 0).clientState t (mergeStepProg (e, st))) ∧
    MergeInv w e s₀ oldKey newKey oldIdx newIdx
      ((Memory.spec 0).clientResult t (mergeStepProg (e, st)))
      ((Memory.spec 0).clientState t (mergeStepProg (e, st))) ∧
    mergeRank e ((Memory.spec 0).clientResult t (mergeStepProg (e, st))) < mergeRank e st := by
  have hn_pos : 0 < e.newLen :=
    Nat.pos_of_ne_zero fun h0 => lt_irrefl _ ((hI.new_zero h0).1 ▸ hguard)
  have hpn : st.2 < e.newLen := hI.pn_lt hn_pos hguard
  let poF : Fin e.oldLen := ⟨st.1, hguard⟩
  let pnF : Fin e.newLen := ⟨st.2, hpn⟩
  have hin_t := hv.in_preserved hI.mod
  have hko_eq : readPacked e.oldKeyBase e.keyBits w t.mem st.1 = oldKey poF :=
    (hin_t.1 poF).1.trans (ho poF).1
  have hkn_eq : readPacked e.newKeyBase e.keyBits w t.mem st.2 = newKey pnF :=
    (hin_t.2 pnF).1.trans (hn pnF).1
  have hio_eq : readPacked e.oldIdxBase e.idxBits w t.mem st.1 = (oldIdx poF).val :=
    (hin_t.1 poF).2.trans (ho poF).2
  have hin_eq : readPacked e.newIdxBase e.idxBits w t.mem st.2 = (newIdx pnF).val :=
    (hin_t.2 pnF).2.trans (hn pnF).2
  obtain ⟨hko_ft, hkn_ft, _, _⟩ := mergeStep_read_fts (hv.of_frontier hI.fr) hguard hpn
  -- Case split on the three-way key comparison (`ko < kn`, `kn < ko`, `ko = kn`)
  have hft : Memory.FramedTriple w t (mergeStepProg (e, st)) 16 e.outReg fun st' t' =>
      MergeInv w e s₀ oldKey newKey oldIdx newIdx st' t' ∧
      mergeRank e st' < mergeRank e st := by
    by_cases hlt_on : oldKey poF < newKey pnF
    · simp only [mergeStepProg, hv.w_eq]
      framed_walk [hko_eq, hkn_eq, hlt_on]
      exact mergeStep_lt_old_spec hso hsn hio hin st hI hguard hpn hlt_on
    · by_cases hlt_no : newKey pnF < oldKey poF
      · simp only [mergeStepProg, hv.w_eq]
        have hres := mergeStep_lt_new_spec hso hsn hio hin st hI hguard hpn hlt_no
        framed_walk [hko_eq, hkn_eq, hlt_on, hlt_no]
        · simpa [mergeNextLtNew, *] using hres
        · simpa [mergeNextLtNew, *] using hres
      · dsimp only [poF, pnF] at hlt_on hlt_no
        exact mergeStep_eq_framed hv hso hsn hio hin st hI hguard hpn (by omega)
          hko_eq hkn_eq hio_eq hin_eq
  have ⟨hv_h, hc_le, hm_h, hp_h⟩ := framedTriple_iff_realization.mp hft
  exact ⟨⟨hv.of_frontier hI.fr, hguard, hpn, hio_eq ▸ (oldIdx poF).isLt,
    hin_eq ▸ (newIdx pnF).isLt⟩, hv_h, hc_le, hm_h, hp_h⟩

private theorem merge_final_eq {oldLen newLen len : ℕ}
    {oldKey : Fin oldLen → ℕ} {newKey : Fin newLen → ℕ}
    {oldIdx : Fin oldLen → Fin len} {newIdx : Fin newLen → Fin len}
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    {pn : ℕ} (hlt : ∀ (a : Fin oldLen) (b : Fin newLen), pn ≤ b.val → oldKey a < newKey b) :
    mergeNF oldKey newKey oldIdx newIdx oldLen pn =
      mergeNF oldKey newKey oldIdx newIdx oldLen newLen ∧
    mergePF oldKey newKey oldIdx newIdx oldLen pn =
      mergePF oldKey newKey oldIdx newIdx oldLen newLen := by
  refine ⟨funext fun i => Option.ext fun j => ?_, funext fun j => Option.ext fun i => ?_⟩
  · rw [mergeNF_iff hsn hio, mergeNF_iff hsn hio]
    refine ⟨fun ⟨a, b, ha, _, hi, hj, hk⟩ => ⟨a, b, ha, b.isLt, hi, hj, hk⟩,
      fun ⟨a, b, ha, _, hi, hj, hk⟩ => ⟨a, b, ha, ?_, hi, hj, hk⟩⟩
    by_contra hge
    exact absurd hk (ne_of_lt (hlt a b (by omega)))
  · rw [mergePF_iff hso hin, mergePF_iff hso hin]
    refine ⟨fun ⟨a, b, ha, _, hi, hj, hk⟩ => ⟨a, b, ha, b.isLt, hi, hj, hk⟩,
      fun ⟨a, b, ha, _, hi, hj, hk⟩ => ⟨a, b, ha, ?_, hi, hj, hk⟩⟩
    by_contra hge
    exact absurd hk (ne_of_lt (hlt a b (by omega)))

private theorem fill_next_prev_spec {w : ℕ} {e : NextPrevMergeEnv} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : NextPrevMergeValid w e s₀) :
    ∃ s₁ s₂ : Memory.State,
      (Memory.spec 0).clientState s₀ (fillConstProg e.nextBase 0 e.ptrWords) = s₁ ∧
      (Memory.spec 0).clientState s₁ (fillConstProg e.prevBase 0 e.ptrWords) = s₂ ∧
      Memory.FramedTriple w s₀ (fillConstProg e.nextBase 0 e.ptrWords) e.ptrWords e.outReg
        (fun r t => r = () ∧ t = s₁) ∧
      Memory.FramedTriple w s₁ (fillConstProg e.prevBase 0 e.ptrWords) e.ptrWords e.outReg
        (fun r t => r = () ∧ t = s₂) ∧
      s₁.frontier = s₀.frontier ∧ s₂.frontier = s₁.frontier ∧
      Memory.WellFormed w s₂ ∧
      Memory.Modifies e.outReg s₀ s₂ ∧
      Memory.Modifies (Set.Ico e.prevBase (e.prevBase + e.ptrWords)) s₁ s₂ ∧
      (∀ k < e.ptrWords, s₁.mem (e.nextBase + k) = 0) ∧
      (∀ k < e.ptrWords, s₂.mem (e.prevBase + k) = 0) := by
  have hfn := fillConstProg_spec hwf (Nat.two_pow_pos w) (by fits [hv.nextBase_add_le])
    hv.nextBase_add_le
  obtain ⟨_, s₁, _, hs₁, hfn_eq, hmod₁, hfr₁, hwf₁, hzero₁⟩ := Memory.FramedTriple.exists_eq hfn
  have hfp := fillConstProg_spec hwf₁ (Nat.two_pow_pos w)
    (by fits [hv.prevBase_add_le, hfr₁]) (hfr₁ ▸ hv.prevBase_add_le)
  obtain ⟨_, s₂, _, hs₂, hfp_eq, hmod₂, hfr₂, hwf₂, hzero₂⟩ := Memory.FramedTriple.exists_eq hfp
  have hmod₀₂ : Memory.Modifies e.outReg s₀ s₂ :=
    (hmod₁.mono (fun x hx => Or.inl (by simpa [NextPrevMergeEnv.nextReg] using hx))).trans
      (hmod₂.mono (fun x hx => Or.inr (by simpa [NextPrevMergeEnv.prevReg] using hx)))
  exact ⟨s₁, s₂, hs₁, hs₂,
    hfn_eq.weaken (fun _ hx => Or.inl (by simpa [NextPrevMergeEnv.nextReg] using hx))
      fun _ _ h _ => ⟨rfl, h.2⟩,
    hfp_eq.weaken (fun _ hx => Or.inr (by simpa [NextPrevMergeEnv.prevReg] using hx))
      fun _ _ h _ => ⟨rfl, h.2⟩,
    hfr₁, hfr₂, hwf₂, hmod₀₂, hmod₂, hzero₁, hzero₂⟩

private theorem buildNextPrevMerge_init_inv
    (hwf : Memory.WellFormed w s₀) (hv : NextPrevMergeValid w e s₀) :
    Memory.FramedTriple w s₀ (fillConstProg e.nextBase 0 e.ptrWords) e.ptrWords e.outReg
      (fun r t => r = () ∧
        t = (Memory.spec 0).clientState s₀ (fillConstProg e.nextBase 0 e.ptrWords)) ∧
    Memory.FramedTriple w ((Memory.spec 0).clientState s₀ (fillConstProg e.nextBase 0 e.ptrWords))
      (fillConstProg e.prevBase 0 e.ptrWords) e.ptrWords e.outReg
      (fun r t => r = () ∧ t = (Memory.spec 0).clientState
        ((Memory.spec 0).clientState s₀ (fillConstProg e.nextBase 0 e.ptrWords))
        (fillConstProg e.prevBase 0 e.ptrWords)) ∧
    MergeInv w e s₀ oldKey newKey oldIdx newIdx (mergeInitPo e, 0)
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s₀ (fillConstProg e.nextBase 0 e.ptrWords))
        (fillConstProg e.prevBase 0 e.ptrWords)) := by
  -- Zero-fill `next` and `prev` sequentially, preserving well-formedness and disjointness
  obtain ⟨s₁, s₂, hs₁, hs₂, hft₁, hft₂, hfr₁, hfr₂, hwf₂, hmod₀₂, hmod₂, hzero₁, hzero₂⟩ :=
    fill_next_prev_spec hwf hv
  have henc_zero (base : ℕ) (f : Fin e.len → Option (Fin e.len))
      (hnone : ∀ i, f i = none) (hz : ∀ k < e.ptrWords, s₂.mem (base + k) = 0) :
      EncPtrs base e.ptrBits w e.len f s₂.mem := fun i => by
    rw [hnone i, readPacked_eq_zero_of_zero_range hv.w_pos i.isLt fun x hx1 hx2 => by
      have hx_eq : base + (x - base) = x := Nat.add_sub_cancel' hx1
      rw [hv.ptrWords_eq] at hz
      exact hx_eq ▸ hz (x - base) (by omega)]
    rfl
  -- Both `next` and `prev` encode all-`none` at initial cursor `(mergeInitPo e, 0)`
  have hzero_n := henc_zero e.nextBase (mergeNF oldKey newKey oldIdx newIdx (mergeInitPo e) 0)
    (fun i => by
      dsimp only [mergeNF]
      split_ifs with h
      · obtain ⟨_, hb_lt, _, _⟩ := h.choose_spec.choose_spec
        exact absurd hb_lt (Nat.not_lt_zero _)
      · rfl)
    fun k hk =>
      (hmod₂.mem_eq_of_disjoint hv.disj_out.symm
        (hfr₁ ▸ hv.all_lt _ (Or.inr (Or.inl (by simpa [NextPrevMergeEnv.nextReg] using hk))))
        (by simpa [NextPrevMergeEnv.nextReg] using hk)).trans (hzero₁ _ hk)
  have hzero_p := henc_zero e.prevBase (mergePF oldKey newKey oldIdx newIdx (mergeInitPo e) 0)
    (fun i => by
      dsimp only [mergePF]
      split_ifs with h
      · obtain ⟨_, hb_lt, _, _⟩ := h.choose_spec.choose_spec
        exact absurd hb_lt (Nat.not_lt_zero _)
      · rfl)
    hzero₂
  refine ⟨hs₁ ▸ hft₁, hs₁ ▸ hs₂ ▸ hft₂, hs₁ ▸ hs₂ ▸ hfr₂.trans hfr₁, hs₁ ▸ hs₂ ▸ hwf₂,
    hs₁ ▸ hs₂ ▸ hmod₀₂,
    (by
      dsimp [mergeInitPo]
      split_ifs <;> omega),
    Nat.zero_le _,
    fun h => ⟨by simp [mergeInitPo, h], rfl⟩, fun h _ => h,
    fun a b ha _ => by
      dsimp [mergeInitPo] at ha
      split_ifs at ha
      · exact absurd b.isLt (by omega)
      · omega,
    fun _ _ _ hb => absurd hb (Nat.not_lt_zero _), hs₁ ▸ hs₂ ▸ hzero_n, hs₁ ▸ hs₂ ▸ hzero_p⟩

end MergeStepLemmas

end MergeInternals

/-- Framed correctness-and-cost triple for `buildNextPrevMergeProg`. -/
theorem buildNextPrevMergeProg_framedTriple {w : ℕ} {s₀ : Memory.State}
    {e : NextPrevMergeEnv} {oldKey : Fin e.oldLen → ℕ} {newKey : Fin e.newLen → ℕ}
    {oldIdx : Fin e.oldLen → Fin e.len} {newIdx : Fin e.newLen → Fin e.len}
    (hwf : Memory.WellFormed w s₀) (hv : NextPrevMergeValid w e s₀)
    (hso : StrictMono oldKey) (hsn : StrictMono newKey)
    (hio : Function.Injective oldIdx) (hin : Function.Injective newIdx)
    (ho : ∀ a : Fin e.oldLen,
      readPacked e.oldKeyBase e.keyBits w s₀.mem a.val = oldKey a ∧
      readPacked e.oldIdxBase e.idxBits w s₀.mem a.val = (oldIdx a).val)
    (hn : ∀ b : Fin e.newLen,
      readPacked e.newKeyBase e.keyBits w s₀.mem b.val = newKey b ∧
      readPacked e.newIdxBase e.idxBits w s₀.mem b.val = (newIdx b).val) :
    Memory.FramedTriple w s₀ (buildNextPrevMergeProg e)
      (2 * e.ptrWords + 16 * (e.oldLen + e.newLen)) e.outReg fun _ t =>
        (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧
        ∃ nF pF : Fin e.len → Option (Fin e.len), ValPermGraph e.len nF pF ∧
          (∀ i j, nF i = some j ↔
            ∃ a b, oldIdx a = i ∧ newIdx b = j ∧ oldKey a = newKey b) ∧
          EncPtrs e.nextBase e.ptrBits w e.len nF t.mem ∧
          EncPtrs e.prevBase e.ptrBits w e.len pF t.mem := by
  classical
  -- Phase 1: clear `next` and `prev` arrays and establish the initial `MergeInv`
  obtain ⟨hft₁, hft₂, hI0⟩ := buildNextPrevMerge_init_inv (oldKey := oldKey) (newKey := newKey)
    (oldIdx := oldIdx) (newIdx := newIdx) hwf hv
  let s₁ := (Memory.spec 0).clientState s₀ (fillConstProg e.nextBase 0 e.ptrWords)
  let s₂ := (Memory.spec 0).clientState s₁ (fillConstProg e.prevBase 0 e.ptrWords)
  let nF := mergeNF oldKey newKey oldIdx newIdx e.oldLen e.newLen
  let pF := mergePF oldKey newKey oldIdx newIdx e.oldLen e.newLen
  -- Phase 2: apply the potential-bounded loop specification to the two-pointer merge
  have hbw := boundedWhile_potential_spec (fun e st => st.1 < e.oldLen) mergeStepProg MergeStepSafe
    w e 16 (MergeInv w e s₀ oldKey newKey oldIdx newIdx) (fun st _ => mergeRank e st) (fun _ _ => 0)
    e.outReg
    (fun st _ _ hr => by
      dsimp only [mergeRank] at hr
      simp only [Nat.add_eq_zero_iff] at hr
      omega)
    (fun st t hI hg => by
      obtain ⟨hs, hv_s, hc_s, hm_s, hI', hdrop⟩ :=
        mergeStep_spec hv hso hsn hio hin ho hn st hI hg
      exact ⟨hs, hv_s, by omega, hm_s, hI', hdrop⟩)
    (e.oldLen + e.newLen) (mergeInitPo e, 0) s₂ hI0 (by
      dsimp only [mergeRank]
      omega)
  obtain ⟨_, hvw, hstop, hIf, hmodw, hcostw⟩ := hbw
  have hbw_ft : Memory.FramedTriple w s₂
      (boundedWhile (fun e st => st.1 < e.oldLen) mergeStepProg e (e.oldLen + e.newLen)
        (mergeInitPo e, 0))
      (16 * (e.oldLen + e.newLen)) e.outReg fun r t =>
        r = (Memory.spec 0).clientResult s₂
          (boundedWhile (fun e st => st.1 < e.oldLen) mergeStepProg e (e.oldLen + e.newLen)
            (mergeInitPo e, 0)) ∧
        t = (Memory.spec 0).clientState s₂
          (boundedWhile (fun e st => st.1 < e.oldLen) mergeStepProg e (e.oldLen + e.newLen)
            (mergeInitPo e, 0)) :=
    framedTriple_iff_realization.2
      ⟨hvw, hcostw.trans ((Nat.zero_add _).symm ▸ Nat.mul_le_mul_left 16 (by
        dsimp only [mergeRank]
        omega)), hmodw, ⟨rfl, rfl⟩⟩
  -- Phase 3: chain the two zero-fills and the merge loop into `buildNextPrevMergeProg`
  unfold buildNextPrevMergeProg
  dsimp only
  framed_walk
  have hpo_eq : ((Memory.spec 0).clientResult s₂ (boundedWhile (fun e st => st.1 < e.oldLen)
      mergeStepProg e (e.oldLen + e.newLen) (mergeInitPo e, 0))).1 = e.oldLen := by
    have hle := hIf.po_le
    omega
  obtain ⟨hn_eq, hp_eq⟩ := merge_final_eq hso hsn hio hin fun a b hb =>
    hIf.lt_old a b (hpo_eq.symm ▸ a.isLt) hb
  refine ⟨⟨hIf.fr, hIf.wf⟩, nF, pF, ⟨fun i j => ?_⟩, fun i j => ?_, ?_, ?_⟩
  · rw [mergeNF_iff hsn hio, mergePF_iff hso hin]
  · rw [mergeNF_iff hsn hio]
    exact ⟨fun ⟨a, b, _, _, hi, hj, hk⟩ => ⟨a, b, hi, hj, hk⟩,
      fun ⟨a, b, hi, hj, hk⟩ => ⟨a, b, a.isLt, b.isLt, hi, hj, hk⟩⟩
  · simpa [nF, hpo_eq, hn_eq] using hIf.next_enc
  · simpa [pF, hpo_eq, hp_eq] using hIf.prev_enc

/-! ## Realization of `buildNextPrevMergeProg` -/

section MergeRealize

private theorem realizes_mergeStepProg :
    Realizes .exact mergeStepProg WordEncoding.encode WordEncoding.encode MergeStepSafe
      (fun _ _ => 0) := by
  unfold mergeStepProg
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    rcases d with ⟨e, po, pn⟩
    dsimp only at *
    have hv := h.valid
    have hpo := h.po_lt
    have hpn := h.pn_lt
    have hio := h.oldIdx_lt
    have hin := h.newIdx_lt
    have hw := hv.w_eq
    have ho_pos : 0 < e.oldLen := Nat.zero_lt_of_lt hpo
    have hn_pos : 0 < e.newLen := Nat.zero_lt_of_lt hpn
    have hfit_len : Fits w e.len := hv.len_lt.trans_le (Nat.pow_le_pow_right two_pos hv.ptrBits_le)
    have hcs_rw (base off k len idx) (t : Memory.State) :
        (Memory.spec 0).clientState t (readPackedProg base off k len idx) = t := rfl
    simp only [readPackedGenProg, clientResult_readPackedProg, Nat.add_zero] at *
    simp only [hcs_rw] at *
    rw [hw] at *
    first
    | fits [hv.oldLen_le, hv.newLen_le]
    | exact ⟨e.oldLen, rfl, hv.w_pos, hv.keyBits_le, hpo,
        hmem.frontier_fits.of_le (hv.oldKeyBase_add_le ho_pos)⟩
    | exact ⟨e.newLen, rfl, hv.w_pos, hv.keyBits_le, hpn,
        hmem.frontier_fits.of_le (hv.newKeyBase_add_le hn_pos)⟩
    | exact ⟨e.oldLen, rfl, hv.w_pos, hv.idxBits_le, hpo,
        hmem.frontier_fits.of_le (hv.oldIdxBase_add_le ho_pos)⟩
    | exact ⟨e.newLen, rfl, hv.w_pos, hv.idxBits_le, hpn,
        hmem.frontier_fits.of_le (hv.newIdxBase_add_le hn_pos)⟩
    | exact ⟨e.len, rfl, hv.w_pos, hv.ptrBits_le, hin,
        by fits [hv.ptrWords_eq, hv.prevBase_add_le]⟩
    | exact ⟨e.len, rfl, hv.w_pos, hv.ptrBits_le, hio,
        by fits [hv.ptrWords_eq, hv.nextBase_add_le]⟩

private theorem mergeStep_preserves_ft {w : ℕ} {e : NextPrevMergeEnv} {s : Memory.State}
    {st : ℕ × ℕ} (hsafe : MergeStepSafe w (e, st) s) (hwf : Memory.WellFormed w s) :
    Memory.FramedTriple w s (mergeStepProg (e, st)) 16 e.outReg fun st' s' =>
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      st'.1 ≤ e.oldLen ∧ st'.2 ≤ e.newLen ∧ (st'.1 < e.oldLen → st'.2 < e.newLen) ∧
      mergeRank e st' < mergeRank e st := by
  have hv := hsafe.valid
  have hpo := hsafe.po_lt
  have hpn := hsafe.pn_lt
  have hio := hsafe.oldIdx_lt
  have hin := hsafe.newIdx_lt
  dsimp only at hv hpo hpn hio hin
  obtain ⟨hko_ft, hkn_ft, hio_ft, hin_ft⟩ := mergeStep_read_fts hv hpo hpn
  obtain ⟨hwn_ft, hwp_ft⟩ := mergeStep_write_fts hv hwf hio hin
  have hws₁ : Memory.WellFormed w
      (mergeWriteNextState w e s (readPacked e.oldIdxBase e.idxBits w s.mem st.1)
        (readPacked e.newIdxBase e.idxBits w s.mem st.2)) :=
    ⟨hwf.frontier_fits, writePacked_lt_two_pow hv.ptrBits_le hwf.mem_fits _ _⟩
  simp only [mergeStepProg]
  rw [hv.w_eq]
  framed_walk
  · exact ⟨rfl, hwf, by omega, hpn.le, fun _ => hpn, by
      dsimp only [mergeRank]
      omega⟩
  · exact ⟨rfl, hwf, by omega, by omega, fun _ => by omega, by
      dsimp only [mergeRank]
      omega⟩
  · exact ⟨rfl, hwf, by omega, by omega, fun _ => by omega, by
      dsimp only [mergeRank]
      omega⟩
  · exact ⟨rfl, ⟨hwf.frontier_fits, writePacked_lt_two_pow hv.ptrBits_le hws₁.mem_fits _ _⟩,
      by omega, by omega, fun _ => by omega, by
      dsimp only [mergeRank]
      omega⟩
  · exact ⟨rfl, ⟨hwf.frontier_fits, writePacked_lt_two_pow hv.ptrBits_le hws₁.mem_fits _ _⟩,
      by omega, by omega, fun _ => by omega, by
      dsimp only [mergeRank]
      omega⟩

private structure MergeSafeInv (w : ℕ) (e : NextPrevMergeEnv) (st : ℕ × ℕ) (t : Memory.State) :
    Prop where
  valid : NextPrevMergeValid w e t
  wf : Memory.WellFormed w t
  po_le : st.1 ≤ e.oldLen
  pn_le : st.2 ≤ e.newLen
  new_zero : e.newLen = 0 → st.1 = e.oldLen
  pn_lt : 0 < e.newLen → st.1 < e.oldLen → st.2 < e.newLen
  oldIdx_lt : ∀ a < e.oldLen, readPacked e.oldIdxBase e.idxBits w t.mem a < e.len
  newIdx_lt : ∀ b < e.newLen, readPacked e.newIdxBase e.idxBits w t.mem b < e.len

private theorem mergeStep_whileSafe {w : ℕ} {e : NextPrevMergeEnv} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hpre : BuildNextPrevMergePre w e s) :
    whileSafe (fun e st => st.1 < e.oldLen) mergeStepProg MergeStepSafe w e
      (e.oldLen + e.newLen) (mergeInitPo e, 0) s := by
  have hzero : ∀ st t, MergeSafeInv w e st t → mergeRank e st = 0 → ¬ st.1 < e.oldLen :=
    fun st _ _ hr => by dsimp only [mergeRank] at hr; omega
  have hstep : ∀ st t, MergeSafeInv w e st t → st.1 < e.oldLen →
      MergeStepSafe w (e, st) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (mergeStepProg (e, st))) ∧
      memoryCost (mergeStepProg (e, st)) t + 0 ≤ 0 + 16 ∧
      Memory.Modifies e.outReg t ((Memory.spec 0).clientState t (mergeStepProg (e, st))) ∧
      MergeSafeInv w e
        ((Memory.spec 0).clientResult t (mergeStepProg (e, st)))
        ((Memory.spec 0).clientState t (mergeStepProg (e, st))) ∧
      mergeRank e ((Memory.spec 0).clientResult t (mergeStepProg (e, st))) < mergeRank e st := by
    intro st t hI hg
    have hn_pos : 0 < e.newLen := by
      by_contra h0
      exact absurd (hI.new_zero (by omega) ▸ hg) (lt_irrefl _)
    have hpn := hI.pn_lt hn_pos hg
    have hsafe : MergeStepSafe w (e, st) t :=
      ⟨hI.valid, hg, hpn, hI.oldIdx_lt st.1 hg, hI.newIdx_lt st.2 hpn⟩
    obtain ⟨hv_h, hc_le, hmod', hfr', hwt', hpo', hpn', hpos', hdrop⟩ :=
      framedTriple_iff_realization.mp (mergeStep_preserves_ft hsafe hI.wf)
    refine ⟨hsafe, hv_h, by omega, hmod', ⟨hI.valid.of_frontier hfr', hwt', hpo', hpn',
      fun h0 => by omega, fun _ => hpos', fun a ha => ?_, fun b hb => ?_⟩, hdrop⟩
    · have hpres_a := (hI.valid.in_preserved hmod').1 ⟨a, ha⟩
      simpa [hpres_a.2] using hI.oldIdx_lt a ha
    · have hpres_b := (hI.valid.in_preserved hmod').2 ⟨b, hb⟩
      simpa [hpres_b.2] using hI.newIdx_lt b hb
  exact (boundedWhile_potential_spec (fun e st => st.1 < e.oldLen) mergeStepProg MergeStepSafe
    w e 16 (MergeSafeInv w e) (fun st _ => mergeRank e st) (fun _ _ => 0) e.outReg
    hzero hstep (e.oldLen + e.newLen) (mergeInitPo e, 0) s
    ⟨hpre.valid, hwf, by dsimp [mergeInitPo]; split_ifs <;> omega, Nat.zero_le _,
      fun h0 => by simp [mergeInitPo, h0], fun hn0 _ => hn0, hpre.oldIdx_lt, hpre.newIdx_lt⟩
    (by dsimp only [mergeRank]; omega)).1

end MergeRealize

/-- Uniform exact-basis realization of `buildNextPrevMergeProg`. -/
theorem realizes_buildNextPrevMergeProg :
    Realizes .exact buildNextPrevMergeProg WordEncoding.encode WordEncoding.encode
      BuildNextPrevMergePre (fun _ _ => 0) := by
  have hm_pos : ∀ x s, 1 ≤ memoryCost (mergeStepProg x) s := fun x s => by
    unfold mergeStepProg
    simp only [readPackedGenProg, memoryCost_bind', memoryCost_readPackedProg]
    omega
  have hprog_eq : buildNextPrevMergeProg = (fun e => do
      fillConstProg e.nextBase 0 e.ptrWords
      fillConstProg e.prevBase 0 e.ptrWords
      let po0 ← if e.newLen = 0 then (pure (e.oldLen, 0) : Memory.Prog (ℕ × ℕ)) else pure (0, 0)
      let _ ← boundedWhile (fun e st => st.1 < e.oldLen) mergeStepProg e
        (e.oldLen + e.newLen) po0
      pure ()) := by
    funext e
    unfold buildNextPrevMergeProg
    simp only [pure_bind]
    split_ifs <;> rfl
  rw [hprog_eq]
  realize [realizes_fillConstProg, realizes_mergeStepProg]
  all_goals
    have hv := h.valid
    obtain ⟨s₁, s₂, hs₁, hs₂, _, _, hfr₁, hfr₂, hwf₂, hmod₀₂, _, _, _⟩ :=
      fill_next_prev_spec hmem hv
    first
    | exact hv.nextBase_add_le
    | exact hs₁ ▸ hfr₁ ▸ hv.prevBase_add_le
    | (intro _
       rw [hs₁, hs₂]
       simpa [mergeInitPo, *] using mergeStep_whileSafe hwf₂ ⟨hv.of_frontier (hfr₂.trans hfr₁),
         fun a ha => by simpa [(hv.in_preserved hmod₀₂).1 ⟨a, ha⟩ |>.2] using h.oldIdx_lt a ha,
         fun b hb => by simpa [(hv.in_preserved hmod₀₂).2 ⟨b, hb⟩ |>.2] using h.newIdx_lt b hb⟩)

end Cslib.DataStructure.Dictionary.WordRAM

end
