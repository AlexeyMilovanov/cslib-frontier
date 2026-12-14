/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Paged Slab Pool: Pure Model, Layout, and Representation Invariant

This module defines the logical model, memory layout, word encodings, environment bounds, and
representation invariant for the multi-class fixed-page bit-packed slab pool (`PagedSlabPool`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabEntry`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabEntry.setCell`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.classPages`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.swapRemove`: pure slab entries,
  page-count ceiling arithmetic, and O(1)-slot list swap-removal.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolConfig`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.slabPoolConfigWords`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabSlotArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabCellArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabWriteArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabAllocArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabRemoveArgs`: memory layout,
  word encodings, and argument records.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.GeomValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabSlotRep`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolRep`: machine-width fit
  environment, per-class geometry validity, per-slab representation, and full pool invariant.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolConfig.packed_env`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolConfig.packed_footprint_subset`:
  well-formedness and footprint bounds for the contiguous packed layout.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolRep.card_activePages_eq_totalPages`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolRep.congr_mem`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolRep.of_zero`: active-page
  cardinality identity, footprint congruence, and zero-initialized pool representation.

## Implementation notes

The representation predicates `GeomValid`, `SlabSlotRep`, and `SlabPoolRep` are packaged as
`Prop`-valued structures with named fields so operation specifications and downstream clients
access individual invariant obligations by name rather than positional conjunction projections.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Finset

/-! ## Pure Slab Entries, Page Counts, and Swap-Remove -/

/-- Logical contents of a single allocated slab: owner identifier and `sc`-length cell list. -/
structure SlabEntry where
  /-- Owner handle stored alongside the slab. -/
  owner : ℕ
  /-- Cell payload values stored in the slab. -/
  cells : List ℕ
  deriving DecidableEq, Repr

/-- Pure update setting cell `j` of slab entry `e` to `v`. -/
@[expose] def SlabEntry.setCell (e : SlabEntry) (j v : ℕ) : SlabEntry :=
  ⟨e.owner, e.cells.set j v⟩

/-- Number of pages occupied by `cnt` slabs when each page holds `spp` slabs. -/
@[expose] def classPages (cnt spp : ℕ) : ℕ :=
  if cnt = 0 then 0 else (cnt - 1) / spp + 1

/-- Remove element `k` from `xs` in O(1) slots by moving the last element into slot `k`. -/
@[expose] def swapRemove {α : Type} (xs : List α) (k : ℕ) : List α :=
  if h : k + 1 < xs.length then
    (xs.set k (xs[xs.length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos))).dropLast
  else xs.dropLast

theorem classPages_zero (spp : ℕ) : classPages 0 spp = 0 := rfl

private theorem div_pred_of_mod_eq_zero {cnt spp : ℕ} (hspp : 0 < spp) (h0 : cnt ≠ 0)
    (hm : cnt % spp = 0) : (cnt - 1) / spp = cnt / spp - 1 := by
  have hq : cnt = spp * (cnt / spp) := by stride_omega
  have hle : spp ≤ cnt := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mod_eq_zero hm)
  have hsub : cnt - 1 = spp * (cnt / spp - 1) + (spp - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← hq]
    omega
  rw [hsub, Nat.mul_add_div hspp, Nat.div_eq_of_lt (Nat.sub_lt hspp Nat.one_pos), Nat.add_zero]

theorem classPages_succ {cnt spp : ℕ} (hspp : 0 < spp) :
    classPages (cnt + 1) spp =
      if cnt % spp = 0 then classPages cnt spp + 1 else classPages cnt spp := by
  by_cases h0 : cnt = 0
  · subst h0
    simp [classPages]
  · simp only [classPages, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, ite_eq_right h0]
    have hdiv_pred : (cnt - 1) / spp = if cnt % spp = 0 then cnt / spp - 1 else cnt / spp := by
      split_ifs with hm
      · exact div_pred_of_mod_eq_zero hspp h0 hm
      · stride_omega
    rw [hdiv_pred]
    split_ifs with hm
    · have hpos : 0 < cnt / spp :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mod_eq_zero hm)) hspp
      omega
    · rfl

theorem classPages_pred {cnt spp : ℕ} (hspp : 0 < spp) (hcnt : 0 < cnt) :
    classPages cnt spp =
      if (cnt - 1) % spp = 0 then classPages (cnt - 1) spp + 1
      else classPages (cnt - 1) spp := by
  have h := classPages_succ (cnt := cnt - 1) hspp
  rwa [Nat.sub_add_cancel hcnt] at h

/-- Any valid slab index `k < cnt` lies on a page strictly below `classPages cnt spp`. -/
theorem div_lt_classPages {k cnt spp : ℕ} (hk : k < cnt) :
    k / spp < classPages cnt spp := by
  have hcnt : cnt ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k) hk)
  simp only [classPages, ite_eq_right hcnt]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_pred_of_lt hk))

/-- When `cnt` is a multiple of `spp`, the exact quotient equals `classPages cnt spp`. -/
theorem div_eq_classPages_of_mod_eq_zero {cnt spp : ℕ} (hspp : 0 < spp)
    (hmod : cnt % spp = 0) : cnt / spp = classPages cnt spp := by
  by_cases h0 : cnt = 0
  · subst h0
    simp [classPages]
  · have hpos : 0 < cnt / spp :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mod_eq_zero hmod)) hspp
    simp only [classPages, ite_eq_right h0, div_pred_of_mod_eq_zero hspp h0 hmod]
    omega

/-- When `cnt` is not a multiple of `spp`, its quotient lies strictly below `classPages cnt spp`. -/
theorem div_lt_classPages_of_mod_ne_zero {cnt spp : ℕ} (hspp : 0 < spp)
    (hmod : cnt % spp ≠ 0) : cnt / spp < classPages cnt spp := by
  have h0 : cnt ≠ 0 := by
    intro h
    subst h
    exact hmod (Nat.zero_mod spp)
  simp only [classPages, ite_eq_right h0]
  stride_omega

theorem swapRemove_length {α : Type} {xs : List α} {k : ℕ} :
    (swapRemove xs k).length = xs.length - 1 := by
  dsimp only [swapRemove]
  split_ifs with h <;> simp only [List.length_dropLast, List.length_set]

theorem swapRemove_getElem_self {α : Type} {xs : List α} {k : ℕ}
    (h : k + 1 < xs.length) (hi : k < (swapRemove xs k).length) :
    (swapRemove xs k)[k] = xs[xs.length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos) := by
  revert hi
  dsimp only [swapRemove]
  rw [dite_eq_left h]
  intro hi
  rw [List.getElem_dropLast hi, List.getElem_set_self (by
    rw [List.length_dropLast, List.length_set] at hi
    rw [List.length_set]
    omega)]

theorem swapRemove_getElem_ne {α : Type} {xs : List α} {k i : ℕ}
    (hi : i < (swapRemove xs k).length) (hne : i ≠ k) :
    (swapRemove xs k)[i] = xs[i]'(hi.trans_le (swapRemove_length.trans_le (Nat.sub_le _ _))) := by
  revert hi
  dsimp only [swapRemove]
  split_ifs with h
  · intro hi
    rw [List.getElem_dropLast hi, List.getElem_set_ne (Ne.symm hne)]
  · intro hi
    exact List.getElem_dropLast hi

/-! ## Slab Pool Configuration, Argument Encodings, and Environment -/

/-- Memory layout and dimensions for a multi-class paged slab pool. -/
structure SlabPoolConfig where
  /-- Base address of the slab pool in Word-RAM memory. -/
  base : ℕ
  /-- Machine word width in bits. -/
  w : ℕ
  /-- Bit-width of page indices, 1-based pointers, and slab counts. -/
  ptrBits : ℕ
  /-- Bit-width of per-slab owner fields. -/
  ownerBits : ℕ
  /-- Bit-width of arena cells. -/
  cellBits : ℕ
  /-- Number of slab size classes. -/
  numClasses : ℕ
  /-- Maximum number of simultaneously active pages. -/
  maxPages : ℕ
  /-- Total number of `cellBits`-bit cells per page. -/
  pageCells : ℕ
  /-- Maximum slabs per page across all size classes. -/
  maxSlabsPerPage : ℕ
  /-- Word offset of the free-page list head pointer. -/
  freeHeadOff : ℕ
  /-- Word offset of the page bump allocator pointer. -/
  bumpOff : ℕ
  /-- Word offset of the packed free-page successor array (`maxPages` entries). -/
  freeNextOff : ℕ
  /-- Word offset of the packed per-class slab count array (`numClasses` entries). -/
  clsCountOff : ℕ
  /-- Word offset of the packed class-to-page table (`numClasses * maxPages` entries). -/
  clsPageOff : ℕ
  /-- Word offset of the packed per-slab owner array (`maxPages * maxSlabsPerPage` entries). -/
  ownerOff : ℕ
  /-- Word offset of the packed cell arena (`maxPages * pageCells` entries). -/
  arenaOff : ℕ
  deriving DecidableEq, Repr

/-- Explicit 16-word encoding of `SlabPoolConfig`. -/
@[expose] def slabPoolConfigWords : SlabPoolConfig ↪ (Fin 16 → ℕ) where
  toFun c := ![c.base, c.w, c.ptrBits, c.ownerBits, c.cellBits, c.numClasses,
    c.maxPages, c.pageCells, c.maxSlabsPerPage, c.freeHeadOff, c.bumpOff, c.freeNextOff,
    c.clsCountOff, c.clsPageOff, c.ownerOff, c.arenaOff]
  inj' c₁ c₂ h := by
    cases c₁
    cases c₂
    simp only [SlabPoolConfig.mk.injEq]
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1,
      by simpa using congrFun h 2, by simpa using congrFun h 3,
      by simpa using congrFun h 4, by simpa using congrFun h 5,
      by simpa using congrFun h 6, by simpa using congrFun h 7,
      by simpa using congrFun h 8, by simpa using congrFun h 9,
      by simpa using congrFun h 10, by simpa using congrFun h 11,
      by simpa using congrFun h 12, by simpa using congrFun h 13,
      by simpa using congrFun h 14, by simpa using congrFun h 15⟩

/-- Arguments for slab owner lookup (`readOwnerProg`). -/
structure SlabSlotArgs where
  /-- Pool configuration. -/
  cfg : SlabPoolConfig
  /-- Size class index. -/
  cl : ℕ
  /-- Slabs per page for class `cl`. -/
  spp : ℕ
  /-- Slab index within class `cl`. -/
  k : ℕ
  deriving DecidableEq, Repr

/-- Explicit 19-word encoding of `SlabSlotArgs`. -/
word_enc_structure slabSlotArgsWords : SlabSlotArgs where
  cfg : slabPoolConfigWords,
  cl : wordWords,
  spp : wordWords,
  k : wordWords

/-- Arguments for reading a cell inside a slab (`readCellProg`). -/
structure SlabCellArgs where
  /-- Pool configuration. -/
  cfg : SlabPoolConfig
  /-- Size class index. -/
  cl : ℕ
  /-- Slabs per page for class `cl`. -/
  spp : ℕ
  /-- Cells per slab for class `cl`. -/
  sc : ℕ
  /-- Slab index within class `cl`. -/
  k : ℕ
  /-- Cell index within slab `k`. -/
  j : ℕ
  deriving DecidableEq, Repr

/-- Explicit 21-word encoding of `SlabCellArgs`. -/
word_enc_structure slabCellArgsWords : SlabCellArgs where
  cfg : slabPoolConfigWords,
  cl : wordWords,
  spp : wordWords,
  sc : wordWords,
  k : wordWords,
  j : wordWords

/-- Arguments for writing a cell inside a slab (`writeCellProg`). -/
structure SlabWriteArgs where
  /-- Pool configuration. -/
  cfg : SlabPoolConfig
  /-- Size class index. -/
  cl : ℕ
  /-- Slabs per page for class `cl`. -/
  spp : ℕ
  /-- Cells per slab for class `cl`. -/
  sc : ℕ
  /-- Slab index within class `cl`. -/
  k : ℕ
  /-- Cell index within slab `k`. -/
  j : ℕ
  /-- Value to write (`< 2 ^ cfg.cellBits`). -/
  v : ℕ
  deriving DecidableEq, Repr

/-- Explicit 22-word encoding of `SlabWriteArgs`. -/
word_enc_structure slabWriteArgsWords : SlabWriteArgs where
  cfg : slabPoolConfigWords,
  cl : wordWords,
  spp : wordWords,
  sc : wordWords,
  k : wordWords,
  j : wordWords,
  v : wordWords

/-- Arguments for allocating a slab (`allocSlabProg`). -/
structure SlabAllocArgs where
  /-- Pool configuration. -/
  cfg : SlabPoolConfig
  /-- Size class index. -/
  cl : ℕ
  /-- Slabs per page for class `cl`. -/
  spp : ℕ
  /-- Owner handle to record in the newly allocated slab. -/
  owner : ℕ
  deriving DecidableEq, Repr

/-- Explicit 19-word encoding of `SlabAllocArgs`. -/
word_enc_structure slabAllocArgsWords : SlabAllocArgs where
  cfg : slabPoolConfigWords,
  cl : wordWords,
  spp : wordWords,
  owner : wordWords

/-- Arguments for swap-removing a slab (`swapRemoveSlabProg`). -/
structure SlabRemoveArgs where
  /-- Pool configuration. -/
  cfg : SlabPoolConfig
  /-- Size class index. -/
  cl : ℕ
  /-- Slabs per page for class `cl`. -/
  spp : ℕ
  /-- Cells per slab for class `cl`. -/
  sc : ℕ
  /-- Slab index within class `cl` to remove. -/
  k : ℕ
  deriving DecidableEq, Repr

/-- Explicit 20-word encoding of `SlabRemoveArgs`. -/
word_enc_structure slabRemoveArgsWords : SlabRemoveArgs where
  cfg : slabPoolConfigWords,
  cl : wordWords,
  spp : wordWords,
  sc : wordWords,
  k : wordWords

/-- Half-open word interval `[lo, hi)` for each of the 7 arrays/scalars of `SlabPoolConfig`. -/
@[expose] def SlabPoolConfig.region (c : SlabPoolConfig) (i : Fin 7) : ℕ × ℕ :=
  let p := match i with
    | 0 => (c.freeHeadOff, 1)
    | 1 => (c.bumpOff, 1)
    | 2 => (c.freeNextOff, packedWords c.maxPages c.ptrBits c.w)
    | 3 => (c.clsCountOff, packedWords c.numClasses c.ptrBits c.w)
    | 4 => (c.clsPageOff, packedWords (c.numClasses * c.maxPages) c.ptrBits c.w)
    | 5 => (c.ownerOff, packedWords (c.maxPages * c.maxSlabsPerPage) c.ownerBits c.w)
    | 6 => (c.arenaOff, packedWords (c.maxPages * c.pageCells) c.cellBits c.w)
  (c.base + p.1, c.base + p.1 + p.2)

/-- Union of all word intervals owned by `c`. -/
@[expose] def SlabPoolConfig.footprint (c : SlabPoolConfig) : Set ℕ :=
  regionsFootprint c.region

/-- Every slab-pool region lies below `s.frontier`. -/
@[expose] def SlabPoolConfig.Allocated (c : SlabPoolConfig) (s : Memory.State) : Prop :=
  RegionsAllocated c.region s

/-- Total word footprint of a contiguous packed `SlabPoolConfig`. -/
@[expose] def SlabPoolConfig.packedWordsTotal (nc mp pc mspp pb ob cb w : ℕ) : ℕ :=
  2 + packedWords mp pb w + packedWords nc pb w + packedWords (nc * mp) pb w +
    packedWords (mp * mspp) ob w + packedWords (mp * pc) cb w

/-- Standard contiguous packed layout for `SlabPoolConfig` starting at `b`. -/
@[expose] def SlabPoolConfig.packed (b w pb ob cb nc mp pc mspp : ℕ) : SlabPoolConfig :=
  let o2 := 2
  let o3 := o2 + packedWords mp pb w
  let o4 := o3 + packedWords nc pb w
  let o5 := o4 + packedWords (nc * mp) pb w
  let o6 := o5 + packedWords (mp * mspp) ob w
  ⟨b, w, pb, ob, cb, nc, mp, pc, mspp, 0, 1, o2, o3, o4, o5, o6⟩

/-- Well-formedness and fit environment for executing `PagedSlabPool` operations at width `w`. -/
structure SlabPoolEnv (w : ℕ) (c : SlabPoolConfig) : Prop where
  /-- Config width matches the machine width `w`. -/
  w_eq : c.w = w
  /-- Machine width is positive. -/
  w_pos : 0 < w
  /-- Pointer bit-width fits in a machine word. -/
  ptrBits_le : c.ptrBits ≤ w
  /-- Owner bit-width fits in a machine word. -/
  ownerBits_le : c.ownerBits ≤ w
  /-- Cell bit-width fits in a machine word. -/
  cellBits_le : c.cellBits ≤ w
  /-- Maximum page count fits in `c.ptrBits` bits (`c.maxPages < 2 ^ c.ptrBits`). -/
  maxPages_lt : c.maxPages < 2 ^ c.ptrBits
  /-- Maximum total slabs fits in `c.ptrBits` bits. -/
  maxSlabs_lt : c.maxPages * c.maxSlabsPerPage < 2 ^ c.ptrBits
  /-- Class-page table capacity fits in `w` bits. -/
  clsPageCap_fits : Fits w (c.numClasses * c.maxPages)
  /-- Total arena cell capacity fits in `w` bits. -/
  arenaCap_fits : Fits w (c.maxPages * c.pageCells)
  /-- The 7 pool regions are pairwise disjoint. -/
  disjoint : RegionsDisjoint c.region
  /-- Upper bounds of all 7 pool regions fit in `w` bits. -/
  fits : RegionsFit w c.region

theorem SlabPoolConfig.packed_env {w b pb ob cb nc mp pc mspp : ℕ}
    (hw : 0 < w) (hpb : pb ≤ w) (hob : ob ≤ w) (hcb : cb ≤ w)
    (hmp : mp < 2 ^ pb) (hms : mp * mspp < 2 ^ pb)
    (hcp : Fits w (nc * mp)) (har : Fits w (mp * pc))
    (hfit : Fits w (b + SlabPoolConfig.packedWordsTotal nc mp pc mspp pb ob cb w)) :
    SlabPoolEnv w (SlabPoolConfig.packed b w pb ob cb nc mp pc mspp) := by
  refine ⟨rfl, hw, hpb, hob, hcb, hmp, hms, hcp, har, ?_, fun i => ?_⟩
  · refine RegionsDisjoint.abutting
      (SlabPoolConfig.packed b w pb ob cb nc mp pc mspp).region fun i j hij => ?_
    fin_cases i <;> fin_cases j <;>
      simp [SlabPoolConfig.packed, SlabPoolConfig.region] at hij ⊢ <;> omega
  · refine hfit.of_le ?_
    fin_cases i <;>
      simp [SlabPoolConfig.packed, SlabPoolConfig.region, SlabPoolConfig.packedWordsTotal] <;>
      omega

theorem SlabPoolConfig.packed_footprint_subset (b w pb ob cb nc mp pc mspp : ℕ) :
    (SlabPoolConfig.packed b w pb ob cb nc mp pc mspp).footprint ⊆
      Set.Ico b (b + SlabPoolConfig.packedWordsTotal nc mp pc mspp pb ob cb w) := by
  intro a ha
  rcases Set.mem_iUnion.mp ha with ⟨i, ha⟩
  simp only [Set.mem_Ico] at ha ⊢
  fin_cases i <;>
    simp [SlabPoolConfig.packed, SlabPoolConfig.region,
      SlabPoolConfig.packedWordsTotal] at ha ⊢ <;>
    omega

/-! ## Geometry Validity and Pool Representation Invariant -/

/-- Per-class geometry `(spp, sc)` validity: positive `spp ≤ c.maxSlabsPerPage` and
`spp * sc ≤ c.pageCells`. -/
structure GeomValid (c : SlabPoolConfig) (g : ℕ → ℕ × ℕ) : Prop where
  /-- Every valid class places at least one slab on each page. -/
  spp_pos : ∀ cl < c.numClasses, 0 < (g cl).1
  /-- Every valid class respects `c.maxSlabsPerPage`. -/
  spp_le : ∀ cl < c.numClasses, (g cl).1 ≤ c.maxSlabsPerPage
  /-- Every valid class's slabs fit within `c.pageCells` cells per page. -/
  cells_le : ∀ cl < c.numClasses, (g cl).1 * (g cl).2 ≤ c.pageCells

theorem GeomValid.sc_le_div {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    (hgeom : GeomValid c g) {cl : ℕ} (hcl : cl < c.numClasses) :
    (g cl).2 ≤ c.pageCells / (g cl).1 :=
  (Nat.le_div_iff_mul_le (hgeom.spp_pos cl hcl)).mpr
    (Nat.mul_comm _ _ ▸ hgeom.cells_le cl hcl)

/-- Total pages allocated across size classes `0 .. n - 1`. -/
@[expose] def totalPages (n : ℕ) (g : ℕ → ℕ × ℕ) (sl : ℕ → List SlabEntry) : ℕ :=
  ∑ cl ∈ Finset.range n, classPages (sl cl).length (g cl).1

/-- Finset of physical page indices currently owned by active classes. -/
@[expose] def activePages (c : SlabPoolConfig) (g : ℕ → ℕ × ℕ) (sl : ℕ → List SlabEntry)
    (m : ℕ → ℕ) : Finset ℕ :=
  (Finset.range c.numClasses).biUnion fun cl =>
    (Finset.range (classPages (sl cl).length (g cl).1)).image fun p =>
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl * c.maxPages + p)

/-- Representation invariant for a single allocated slab `e` stored at slot `s` of physical page
`pg` with `sc` cells per slab, viewed through packed owner array `ow` and cell arena `ar`. -/
structure SlabSlotRep (c : SlabPoolConfig) (ow ar : ℕ → ℕ)
    (pg s sc : ℕ) (e : SlabEntry) : Prop where
  /-- The slab's owner handle fits in `c.ownerBits` bits. -/
  owner_lt : e.owner < 2 ^ c.ownerBits
  /-- The slab carries exactly `sc` cells. -/
  cells_length : e.cells.length = sc
  /-- The packed owner array matches `e.owner`. -/
  owner_eq : ow (pg * c.maxSlabsPerPage + s) = e.owner
  /-- Every logical cell fits in `c.cellBits` bits. -/
  cell_lt : ∀ (j : ℕ) (hj : j < e.cells.length), e.cells[j] < 2 ^ c.cellBits
  /-- Every packed arena entry matches the corresponding logical cell. -/
  cell_eq : ∀ (j : ℕ) (hj : j < e.cells.length), ar (pg * c.pageCells + s * sc + j) = e.cells[j]

/-- Representation invariant relating logical per-class slab lists `sl` to Word-RAM memory `m`. -/
structure SlabPoolRep (c : SlabPoolConfig) (g : ℕ → ℕ × ℕ) (sl : ℕ → List SlabEntry)
    (m : ℕ → ℕ) : Prop where
  /-- The page allocator satisfies `PoolInv` over `activePages c g sl m`. -/
  poolInv : PoolInv c.maxPages (activePages c g sl m)
    (m (c.base + c.freeHeadOff)) (m (c.base + c.bumpOff))
    (readPacked (c.base + c.freeNextOff) c.ptrBits c.w m)
  /-- Packed per-class slab counts agree with `(sl cl).length`. -/
  clsCount_eq : ∀ cl < c.numClasses,
    readPacked (c.base + c.clsCountOff) c.ptrBits c.w m cl = (sl cl).length
  /-- Active `(class, page-index)` pairs map injectively to physical page numbers. -/
  clsPage_inj : ∀ cl₁ < c.numClasses, ∀ cl₂ < c.numClasses,
    ∀ p₁ < classPages (sl cl₁).length (g cl₁).1,
    ∀ p₂ < classPages (sl cl₂).length (g cl₂).1,
    readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl₁ * c.maxPages + p₁) =
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl₂ * c.maxPages + p₂) →
      cl₁ = cl₂ ∧ p₁ = p₂
  /-- Every live slab `(cl, k)` matches its owner and cell values in packed memory. -/
  slot_rep : ∀ cl < c.numClasses, ∀ (k : ℕ) (hk : k < (sl cl).length),
    SlabSlotRep c
      (readPacked (c.base + c.ownerOff) c.ownerBits c.w m)
      (readPacked (c.base + c.arenaOff) c.cellBits c.w m)
      (readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl * c.maxPages + k / (g cl).1))
      (k % (g cl).1) (g cl).2 (sl cl)[k]

section RepresentationProperties

variable {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ} {sl : ℕ → List SlabEntry} {m m₁ m₂ : ℕ → ℕ}

theorem SlabPoolRep.card_activePages_eq_totalPages (hrep : SlabPoolRep c g sl m) :
    #(activePages c g sl m) = totalPages c.numClasses g sl := by
  dsimp only [activePages, totalPages]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun cl hcl => ?_
    simp only [Finset.mem_range] at hcl
    have hinj_cl : Set.InjOn (fun p => readPacked (c.base + c.clsPageOff) c.ptrBits c.w m
        (cl * c.maxPages + p)) (Finset.range (classPages (sl cl).length (g cl).1)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.coe_range, Set.mem_Iio] at hp₁ hp₂
      exact (hrep.clsPage_inj cl hcl cl hcl p₁ hp₁ p₂ hp₂ heq).2
    rw [Finset.card_image_of_injOn hinj_cl, Finset.card_range]
  · intro cl₁ hcl₁ cl₂ hcl₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pg hp1 hp2
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_coe] at hp1 hp2 hcl₁ hcl₂
    rcases hp1 with ⟨p₁, hp₁, rfl⟩
    rcases hp2 with ⟨p₂, hp₂, heq⟩
    exact hne (hrep.clsPage_inj cl₂ hcl₂ cl₁ hcl₁ p₂ hp₂ p₁ hp₁ heq).1.symm

/-- Every valid class uses at most `c.maxPages` active pages. -/
theorem SlabPoolRep.classPages_le_maxPages (hrep : SlabPoolRep c g sl m)
    {cl : ℕ} (hcl : cl < c.numClasses) :
    classPages (sl cl).length (g cl).1 ≤ c.maxPages := by
  have hcard : #(activePages c g sl m) ≤ c.maxPages :=
    hrep.poolInv.card_le.trans hrep.poolInv.bp_le
  rw [hrep.card_activePages_eq_totalPages] at hcard
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcl)).trans hcard

private theorem activePages_congr
    (hcp : ∀ cl < c.numClasses, ∀ p < classPages (sl cl).length (g cl).1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁ (cl * c.maxPages + p) =
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₂ (cl * c.maxPages + p)) :
    activePages c g sl m₁ = activePages c g sl m₂ := by
  ext pg
  simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor <;> rintro ⟨cl, hcl, p, hp, rfl⟩ <;> exact ⟨cl, hcl, p, hp, by
    first | exact (hcp cl hcl p hp).symm | exact hcp cl hcl p hp⟩

/-- Region-by-region agreement of two memory snapshots across all 7 regions of `c`. -/
private structure FootprintAgree (c : SlabPoolConfig) (m₁ m₂ : ℕ → ℕ) : Prop where
  fh_eq : m₁ (c.base + c.freeHeadOff) = m₂ (c.base + c.freeHeadOff)
  bp_eq : m₁ (c.base + c.bumpOff) = m₂ (c.base + c.bumpOff)
  fn_eq : ∀ x < c.maxPages, readPacked (c.base + c.freeNextOff) c.ptrBits c.w m₁ x =
    readPacked (c.base + c.freeNextOff) c.ptrBits c.w m₂ x
  cc_eq : ∀ cl < c.numClasses, readPacked (c.base + c.clsCountOff) c.ptrBits c.w m₁ cl =
    readPacked (c.base + c.clsCountOff) c.ptrBits c.w m₂ cl
  cp_eq : ∀ i < c.numClasses * c.maxPages,
    readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁ i =
    readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₂ i
  ow_eq : ∀ i < c.maxPages * c.maxSlabsPerPage,
    readPacked (c.base + c.ownerOff) c.ownerBits c.w m₁ i =
    readPacked (c.base + c.ownerOff) c.ownerBits c.w m₂ i
  ar_eq : ∀ i < c.maxPages * c.pageCells,
    readPacked (c.base + c.arenaOff) c.cellBits c.w m₁ i =
    readPacked (c.base + c.arenaOff) c.cellBits c.w m₂ i

private theorem footprintAgree_of_mem_eq (hw : 0 < c.w)
    (hmem : ∀ a ∈ c.footprint, m₁ a = m₂ a) : FootprintAgree c m₁ m₂ := by
  have hr (i : Fin 7) {a : ℕ} (ha : (c.region i).1 ≤ a ∧ a < (c.region i).2) : m₁ a = m₂ a :=
    hmem a (region_subset_regionsFootprint c.region i ha)
  exact ⟨hr 0 ⟨le_rfl, Nat.lt_succ_self _⟩, hr 1 ⟨le_rfl, Nat.lt_succ_self _⟩,
    fun _ hx => readPacked_congr hw (fun _ ha => hr 2 ha) hx,
    fun _ hcl => readPacked_congr hw (fun _ ha => hr 3 ha) hcl,
    fun _ hi => readPacked_congr hw (fun _ ha => hr 4 ha) hi,
    fun _ hi => readPacked_congr hw (fun _ ha => hr 5 ha) hi,
    fun _ hi => readPacked_congr hw (fun _ ha => hr 6 ha) hi⟩

theorem SlabPoolRep.congr_mem (hw : 0 < c.w) (hgeom : GeomValid c g)
    (hmem : ∀ a ∈ c.footprint, m₁ a = m₂ a) (hrep : SlabPoolRep c g sl m₁) :
    SlabPoolRep c g sl m₂ := by
  have hag := footprintAgree_of_mem_eq hw hmem
  have hcp_eq : ∀ cl < c.numClasses, ∀ p < classPages (sl cl).length (g cl).1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁ (cl * c.maxPages + p) =
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₂ (cl * c.maxPages + p) := by
    intro cl hcl p hp
    have hpm : p < c.maxPages := lt_of_lt_of_le hp (hrep.classPages_le_maxPages hcl)
    exact hag.cp_eq (cl * c.maxPages + p) (by nlinarith)
  have hact_eq := activePages_congr hcp_eq
  -- Reconstruct the 4 invariant fields in `m₂`.
  refine ⟨?_, fun cl hcl => (hag.cc_eq cl hcl).symm.trans (hrep.clsCount_eq cl hcl),
    fun cl₁ h1 cl₂ h2 p₁ hp1 p₂ hp2 heq =>
      hrep.clsPage_inj cl₁ h1 cl₂ h2 p₁ hp1 p₂ hp2 (by
        rw [hcp_eq cl₁ h1 p₁ hp1, hcp_eq cl₂ h2 p₂ hp2, heq]),
    fun cl hcl k hk => ?_⟩
  · rw [← hact_eq, ← hag.fh_eq, ← hag.bp_eq]
    exact hrep.poolInv.congr_next (fun x hx _ => hag.fn_eq x (lt_of_lt_of_le hx hrep.poolInv.bp_le))
  · have hslot := hrep.slot_rep cl hcl k hk
    have hspp_pos := hgeom.spp_pos cl hcl
    have hspp_le := hgeom.spp_le cl hcl
    have hmul_le := hgeom.cells_le cl hcl
    have hpg_lt : readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁
        (cl * c.maxPages + k / (g cl).1) < c.maxPages := by
      have hm : readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁
          (cl * c.maxPages + k / (g cl).1) ∈ activePages c g sl m₁ := by
        simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        exact ⟨cl, hcl, k / (g cl).1, div_lt_classPages hk, rfl⟩
      exact hrep.poolInv.mem_lt hm
    have hs_lt : k % (g cl).1 < (g cl).1 := Nat.mod_lt k hspp_pos
    have hown_idx : readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁
        (cl * c.maxPages + k / (g cl).1) * c.maxSlabsPerPage + k % (g cl).1 <
        c.maxPages * c.maxSlabsPerPage := by nlinarith
    rw [← hcp_eq cl hcl (k / (g cl).1) (div_lt_classPages hk)]
    refine ⟨hslot.owner_lt, hslot.cells_length, (hag.ow_eq _ hown_idx).symm.trans hslot.owner_eq,
      hslot.cell_lt, fun j hj => ?_⟩
    have hj_sc : j < (g cl).2 := hslot.cells_length ▸ hj
    have hsc_le : (k % (g cl).1 + 1) * (g cl).2 ≤ (g cl).1 * (g cl).2 :=
      Nat.mul_le_mul_right _ hs_lt
    have har_idx : readPacked (c.base + c.clsPageOff) c.ptrBits c.w m₁
        (cl * c.maxPages + k / (g cl).1) * c.pageCells + k % (g cl).1 * (g cl).2 + j <
        c.maxPages * c.pageCells := by nlinarith
    exact (hag.ar_eq _ har_idx).symm.trans (hslot.cell_eq j hj)

theorem SlabPoolRep.of_zero (hw : 0 < c.w) (hz : ∀ a ∈ c.footprint, m a = 0) :
    SlabPoolRep c g (fun _ => []) m := by
  have hact : activePages c g (fun _ => []) m = ∅ := by
    ext
    simp [activePages, classPages_zero]
  refine ⟨?_, fun cl hcl => region_packed_eq_zero hw hz 3 rfl hcl,
    fun cl₁ _ cl₂ _ p₁ hp1 _ _ => ?_, fun _ _ _ hk => nomatch hk⟩
  · rw [hact, region_word_eq_zero hz 0 rfl, region_word_eq_zero hz 1 rfl]
    exact PoolInv.empty c.maxPages _
  · simp only [List.length_nil, classPages_zero] at hp1
    exact nomatch hp1

end RepresentationProperties

end Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

end
