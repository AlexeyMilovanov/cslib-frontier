/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# Shared Opposite-Ends Slab/Tail Root Value Pool: Layout and Point Operations

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.2, 5.3,
and 5.6, `arXiv:2310.20536v1`, corresponding up to a `V`-independent constant factor in directory
overhead — reverse owner pointers, per-root slab counts, and `< 2 * K` tail capacity absorbed into
`O(R)` downstream — to `BitBudget.lean`'s `allRootTablesBits` and `rootPoolDirBits` accounting).
Compiles the layout descriptor (`RootPoolEnv`), representation
invariant (`RootPoolRep`), directory and slot accessors (`readDirFieldGenProg`,
`writeDirFieldGenProg`, `readPoolSlotGenProg`, `writePoolSlotGenProg`), and `O(1)` worst-case point
read/write operations (`poolReadValGenProg`, `poolWriteValGenProg`) of the shared opposite-ends
slab/tail root value pool into parameter-free (`¬ReadsWidth`) `Memory.Prog` subroutines certified
with `Memory.FramedTriple` (`cost ≤ 8`) and `Realizes .exact`.

Full-slab promotion, tail append/remove, and amortized pop-back with slab demotion are deferred to
subsequent `RootPool` layers.

## Main definitions

* `RootPoolEnv`, `encRootPoolEnv`, `maxRootSlabs`, `maxPoolSlabs`, `tailDirCap`,
  `dirSUsedIdx`, `dirTUsedIdx`, `dirSlabCntOff`, `dirRootSlabOff`, `dirSlabOwnerRootOff`,
  `dirSlabOwnerOrdOff`, `dirRootTailPosOff`, `dirTailOwnerRootOff`, `dirTailOwnerOrdOff`,
  `poolDirFields`, `poolDirBits`, `poolValBits`, `dirSlabCntIdx`, `dirRootSlabIdx`,
  `dirSlabOwnerRootIdx`, `dirSlabOwnerOrdIdx`, `dirRootTailPosIdx`, `dirTailOwnerRootIdx`,
  `dirTailOwnerOrdIdx`, `readDirField`, `readPoolSlot`: `10`-word environment, directory/slot
  layout offsets, and pure bitstream readers.
* `RootPoolEnvValid`, `RootPoolRep`: static validity invariant and opposite-ends slab/tail
  bijection invariant.
* `readDirFieldGenProg`, `ReadDirFieldPre`, `writeDirFieldGenProg`, `WriteDirFieldPre`,
  `readPoolSlotGenProg`, `ReadPoolSlotPre`, `writePoolSlotGenProg`, `WritePoolSlotPre`:
  parameter-free directory and physical-slot Word-RAM primitives.
* `poolSlotOf`, `poolReadValGenProg`, `PoolPointPre`, `poolWriteValGenProg`, `PoolWriteValPre`:
  logical `(u₁, idx)` physical-slot resolver and `O(1)` worst-case value read/update programs.

## Main results

* `RootPoolRep.congr`, `poolSlotOf_spec`: bitstream-slice congruence and slot-resolution injectivity
  for `RootPoolRep`.
* `rootPool_coord_fit`, `dirRootTailPosIdx_inj`, `rootPool_dirFields_lt_pow`, `rootPool_two_lt_pow`,
  `dir_slabCnt_lt_rtOff`, `dir_slabCnt_lt_poolDirFields`: word-encoding, tail-directory injectivity,
  and directory-field bounds for `RootPoolEnv` / `RootPoolEnvValid`.
* `readDirField_framedTriple`, `realizes_readDirFieldGen`, `writeDirField_framedTriple`,
  `realizes_writeDirFieldGen`, `readPoolSlot_framedTriple`, `realizes_readPoolSlotGen`,
  `writePoolSlot_framedTriple`, `realizes_writePoolSlotGen`: `Memory.FramedTriple` and
  `Realizes .exact` certificates for directory and physical-slot primitives.
* `poolReadVal_framedTriple`, `realizes_poolReadValGen`, `poolWriteVal_framedTriple`,
  `realizes_poolWriteValGen`: `Memory.FramedTriple` and `Realizes .exact` certificates for `O(1)`
  worst-case pool point lookups and in-place updates.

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

/-! ## Section 1: `RootPoolEnv`, Layout Offsets, and `RootPoolRep` -/

/-- Runtime environment for the shared opposite-ends slab/tail root value pool (`poolCap` slots of
width `valBits = ⌈log₂ V⌉`, with `0` extra `valBits` slots). -/
structure RootPoolEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of the `V`-independent uniform `ptrBits`-field directory. -/
  dirBitOff : ℕ
  /-- Starting bit offset of the `poolCap * valBits`-bit shared value array. -/
  valPoolBitOff : ℕ
  /-- Number of level-1 roots `N_1`. -/
  numRoots : ℕ
  /-- Per-root capacity upper bound `m_1 = P.tableCap 1`. -/
  tableCap1 : ℕ
  /-- Shared value-pool capacity `C_pool = P.rootValPoolCap`. -/
  poolCap : ℕ
  /-- Slab size `K ≥ 1`. -/
  slabSize : ℕ
  /-- Bit width `ptrBits` of every directory entry. -/
  ptrBits : ℕ
  /-- Bit width `valBits` of every physical value slot (`V ≤ 2 ^ valBits`). -/
  valBits : ℕ
  deriving DecidableEq

/-- Faithful `10`-word register encoding of `RootPoolEnv`. -/
word_enc_structure encRootPoolEnv : RootPoolEnv where
  w : wordWords, streamBase : wordWords, dirBitOff : wordWords, valPoolBitOff : wordWords,
  numRoots : wordWords, tableCap1 : wordWords, poolCap : wordWords, slabSize : wordWords,
  ptrBits : wordWords, valBits : wordWords

instance : WordEncoding RootPoolEnv := ⟨10, encRootPoolEnv⟩

/-- Maximum slabs owned by a single root (`⌊tableCap1 / max slabSize 1⌋ + 1`). -/
@[expose] def maxRootSlabs (e : RootPoolEnv) : ℕ :=
  e.tableCap1 / max e.slabSize 1 + 1

/-- Maximum slabs across the shared pool (`⌊poolCap / max slabSize 1⌋ + 1`). -/
@[expose] def maxPoolSlabs (e : RootPoolEnv) : ℕ :=
  e.poolCap / max e.slabSize 1 + 1

/-- Maximum global tail entries (`2 * numRoots * slabSize + 2`), covering `< 2 * K` tail
entries per root plus transient push headroom. -/
@[expose] def tailDirCap (e : RootPoolEnv) : ℕ :=
  2 * e.numRoots * e.slabSize + 2

/-- Directory field index storing the active full-slab count `sUsed`. -/
@[expose] def dirSUsedIdx : ℕ := 0

/-- Directory field index storing the active tail-slot count `tUsed`. -/
@[expose] def dirTUsedIdx : ℕ := 1

/-- Base directory field index of per-root slab counts `q_b`. -/
@[expose] def dirSlabCntOff : ℕ := 2

/-- Base directory field index of per-root slab pointers `rootSlab b j`. -/
@[expose] def dirRootSlabOff (e : RootPoolEnv) : ℕ := 2 + e.numRoots

/-- Base directory field index of slab-to-root owner pointers `slabOwnerRoot s`. -/
@[expose] def dirSlabOwnerRootOff (e : RootPoolEnv) : ℕ :=
  dirRootSlabOff e + e.numRoots * maxRootSlabs e

/-- Base directory field index of slab-to-ordinal owner pointers `slabOwnerOrd s`. -/
@[expose] def dirSlabOwnerOrdOff (e : RootPoolEnv) : ℕ :=
  dirSlabOwnerRootOff e + maxPoolSlabs e

/-- Base directory field index of per-root tail position pointers `rootTailPos b ord`. -/
@[expose] def dirRootTailPosOff (e : RootPoolEnv) : ℕ :=
  dirSlabOwnerOrdOff e + maxPoolSlabs e

/-- Base directory field index of tail-to-root owner pointers `tailOwnerRoot t`. -/
@[expose] def dirTailOwnerRootOff (e : RootPoolEnv) : ℕ :=
  dirRootTailPosOff e + e.numRoots * (2 * e.slabSize)

/-- Base directory field index of tail-to-ordinal owner pointers `tailOwnerOrd t`. -/
@[expose] def dirTailOwnerOrdOff (e : RootPoolEnv) : ℕ :=
  dirTailOwnerRootOff e + tailDirCap e

/-- Total number of `ptrBits`-wide fields in the shared root-pool directory. -/
@[expose] def poolDirFields (e : RootPoolEnv) : ℕ :=
  dirTailOwnerOrdOff e + tailDirCap e

/-- Total bit width of the shared root-pool directory. -/
@[expose] def poolDirBits (e : RootPoolEnv) : ℕ :=
  poolDirFields e * e.ptrBits

/-- Total bit width of the shared root value array. -/
@[expose] def poolValBits (e : RootPoolEnv) : ℕ :=
  e.poolCap * e.valBits

/-- Directory field index of `q_b` (number of full slabs owned by root `u₁`). -/
@[expose] def dirSlabCntIdx (u₁ : ℕ) : ℕ :=
  dirSlabCntOff + u₁

/-- Directory field index of `rootSlab u₁ j`. -/
@[expose] def dirRootSlabIdx (e : RootPoolEnv) (u₁ j : ℕ) : ℕ :=
  dirRootSlabOff e + u₁ * maxRootSlabs e + j

/-- Directory field index of `slabOwnerRoot s`. -/
@[expose] def dirSlabOwnerRootIdx (e : RootPoolEnv) (s : ℕ) : ℕ :=
  dirSlabOwnerRootOff e + s

/-- Directory field index of `slabOwnerOrd s`. -/
@[expose] def dirSlabOwnerOrdIdx (e : RootPoolEnv) (s : ℕ) : ℕ :=
  dirSlabOwnerOrdOff e + s

/-- Directory field index of `rootTailPos u₁ ord`. -/
@[expose] def dirRootTailPosIdx (e : RootPoolEnv) (u₁ ord : ℕ) : ℕ :=
  dirRootTailPosOff e + u₁ * (2 * e.slabSize) + ord

/-- Directory field index of `tailOwnerRoot t`. -/
@[expose] def dirTailOwnerRootIdx (e : RootPoolEnv) (t : ℕ) : ℕ :=
  dirTailOwnerRootOff e + t

/-- Directory field index of `tailOwnerOrd t`. -/
@[expose] def dirTailOwnerOrdIdx (e : RootPoolEnv) (t : ℕ) : ℕ :=
  dirTailOwnerOrdOff e + t

attribute [local wram_arith] tailDirCap poolDirFields dirTailOwnerOrdOff dirTailOwnerRootOff
  dirRootTailPosOff dirSlabOwnerOrdOff dirSlabOwnerRootOff dirRootSlabOff dirSUsedIdx dirTUsedIdx
  dirSlabCntIdx dirSlabCntOff dirRootSlabIdx dirRootTailPosIdx dirSlabOwnerRootIdx
  dirSlabOwnerOrdIdx dirTailOwnerRootIdx dirTailOwnerOrdIdx maxRootSlabs maxPoolSlabs

/-- Pure read of directory field `idx` (`ptrBits` bits). -/
@[expose] def readDirField (e : RootPoolEnv) (mem : ℕ → ℕ) (idx : ℕ) : ℕ :=
  readBitsAt e.streamBase (e.dirBitOff + idx * e.ptrBits) e.ptrBits e.w mem

/-- Pure read of physical value slot `p` (`valBits` bits). -/
@[expose] def readPoolSlot (e : RootPoolEnv) (mem : ℕ → ℕ) (p : ℕ) : ℕ :=
  readBitsAt e.streamBase (e.valPoolBitOff + p * e.valBits) e.valBits e.w mem

/-- Static layout, bit-width, and bitstream-placement validity for `RootPoolEnv` inside a
`totalBits`-bit bitstream with `totalBits ≤ 2 ^ w`. -/
structure RootPoolEnvValid (w totalBits V : ℕ) (e : RootPoolEnv) : Prop where
  /-- Machine word width matches `w`. -/
  hw : e.w = w
  /-- Slab capacity is positive. -/
  hslab : 1 ≤ e.slabSize
  /-- Directory entry width is positive. -/
  hptr_pos : 1 ≤ e.ptrBits
  /-- Directory entries fit within a machine word. -/
  hptr_w : e.ptrBits ≤ w
  /-- Value universe `V` fits inside `e.valBits`-bit slots. -/
  hV_vb : V ≤ 2 ^ e.valBits
  /-- Value slots fit within a machine word. -/
  hval_w : e.valBits ≤ w
  /-- Directory precedes the value array without overlap. -/
  hdir_val : e.dirBitOff + poolDirBits e ≤ e.valPoolBitOff
  /-- Starting offset of `valPoolBitOff` lies inside `totalBits` (even when `valBits = 0`). -/
  hval_pos : e.valPoolBitOff < totalBits
  /-- Value array fits inside `[0, totalBits]`. -/
  hval_tot : e.valPoolBitOff + poolValBits e ≤ totalBits
  /-- All bit offsets inside `totalBits` fit in `w`-bit registers. -/
  htotal_pow : totalBits ≤ 2 ^ w

/-- Total directory fields fit strictly in a machine word (`poolDirFields e < 2 ^ w`). -/
theorem rootPool_dirFields_lt_pow {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) : poolDirFields e < 2 ^ w := by
  have hdf : poolDirFields e ≤ poolDirBits e := Nat.le_mul_of_pos_right _ hv.hptr_pos
  have := hv.hdir_val
  have := hv.hval_pos
  have := hv.htotal_pow
  omega

/-- Extracting coordinate `k : Fin 10` from a word-encoded `(e, rest)` pair yields a word
fitting in `w` bits. -/
theorem rootPool_coord_fit {w : ℕ} {β : Type} [WordEncoding β] {e : RootPoolEnv}
    {rest : β} (hwords : ∀ i, Fits w (WordEncoding.encode (e, rest) i)) (k : Fin 10) :
    encRootPoolEnv e k < 2 ^ w := by
  have hk := hwords (Fin.castAdd (WordEncoding.width β) k)
  change Fits w (appendWords encRootPoolEnv (WordEncoding.encode (α := β)) (e, rest)
    (Fin.castAdd (WordEncoding.width β) k)) at hk
  rw [appendWords_castAdd] at hk
  exact hk

/-- Extracting coordinate `k : Fin 10` from a left-nested word-encoded `((e, r1), r2)` pair
yields a word fitting in `w` bits. -/
theorem rootPool_coord_fit_left {w : ℕ} {β γ : Type} [WordEncoding β] [WordEncoding γ]
    {e : RootPoolEnv} {r1 : β} {r2 : γ}
    (hwords : ∀ i, Fits w (WordEncoding.encode ((e, r1), r2) i)) (k : Fin 10) :
    encRootPoolEnv e k < 2 ^ w := by
  have hk := hwords (Fin.castAdd (WordEncoding.width γ) (Fin.castAdd (WordEncoding.width β) k))
  change Fits w (appendWords (WordEncoding.encode (α := RootPoolEnv × β))
    (WordEncoding.encode (α := γ)) ((e, r1), r2) _) at hk
  rw [appendWords_castAdd] at hk
  change Fits w (appendWords encRootPoolEnv (WordEncoding.encode (α := β)) (e, r1) _) at hk
  rwa [appendWords_castAdd] at hk

/-- Injectivity of `dirRootTailPosIdx e u ord` in `(u, ord)` when `ord < 2 * e.slabSize`. -/
theorem dirRootTailPosIdx_inj {e : RootPoolEnv} {u₁ o₁ u₂ o₂ : ℕ}
    (ho₁ : o₁ < 2 * e.slabSize) (ho₂ : o₂ < 2 * e.slabSize)
    (heq : dirRootTailPosIdx e u₁ o₁ = dirRootTailPosIdx e u₂ o₂) : u₁ = u₂ ∧ o₁ = o₂ := by
  dsimp only [dirRootTailPosIdx] at heq
  rcases Nat.lt_trichotomy u₁ u₂ with _ | rfl | _ <;> stride_omega

/-- Every valid `RootPoolEnv` has `poolDirFields e ≥ 8` (`2 + 2 * 1 + 2 * 2`), so `2 < 2 ^ w`. -/
theorem rootPool_two_lt_pow {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) : 2 < 2 ^ w := by
  have hpow := rootPool_dirFields_lt_pow hv
  dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
    dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap] at hpow
  omega

/-- For `u < e.numRoots`, `dirSlabCntIdx u` is distinct from `dirTUsedIdx` and lies below
`dirRootTailPosOff e`. -/
theorem dir_slabCnt_lt_rtOff {e : RootPoolEnv} {u : ℕ} (hu : u < e.numRoots) :
    dirSlabCntIdx u ≠ dirTUsedIdx ∧ dirSlabCntIdx u < dirRootTailPosOff e := by
  dsimp only [dirSlabCntIdx, dirSlabCntOff, dirTUsedIdx, dirRootTailPosOff, dirSlabOwnerOrdOff,
    dirSlabOwnerRootOff, dirRootSlabOff]
  omega

/-- For `u < e.numRoots`, `dirSlabCntIdx u < poolDirFields e`. -/
theorem dir_slabCnt_lt_poolDirFields {e : RootPoolEnv} {u : ℕ} (hu : u < e.numRoots) :
    dirSlabCntIdx u < poolDirFields e :=
  (dir_slabCnt_lt_rtOff hu).2.trans (by
    dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
      tailDirCap]
    omega)

private structure DirBounds (w totalBits : ℕ) (e : RootPoolEnv) (idx : ℕ) : Prop where
  fields_le : poolDirFields e ≤ poolDirBits e
  bit_lt : e.dirBitOff + idx * e.ptrBits < totalBits
  end_le : e.dirBitOff + (idx + 1) * e.ptrBits ≤ e.valPoolBitOff
  bit_fit : e.dirBitOff + idx * e.ptrBits < 2 ^ w

private structure SlotBounds (w totalBits : ℕ) (e : RootPoolEnv) (p : ℕ) : Prop where
  bit_lt : e.valPoolBitOff + p * e.valBits < totalBits
  end_le : e.valPoolBitOff + (p + 1) * e.valBits ≤ totalBits
  bit_fit : e.valPoolBitOff + p * e.valBits < 2 ^ w

private theorem rootPool_w_pos {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) : 0 < w :=
  lt_of_lt_of_le hv.hptr_pos hv.hptr_w

private theorem rootPool_dir_bounds {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) {idx : ℕ} (hidx : idx < poolDirFields e) :
    DirBounds w totalBits e idx := by
  have hdf : poolDirFields e ≤ poolDirBits e := Nat.le_mul_of_pos_right _ hv.hptr_pos
  have hmul : (idx + 1) * e.ptrBits ≤ poolDirBits e := Nat.mul_le_mul_right e.ptrBits hidx
  have hlt : e.dirBitOff + idx * e.ptrBits < totalBits := by
    have := hv.hptr_pos
    have := hv.hdir_val
    have := hv.hval_pos
    rw [Nat.succ_mul] at hmul
    omega
  exact ⟨hdf, hlt, by wram_omega [hv.hdir_val, hmul], hlt.trans_le hv.htotal_pow⟩

private theorem rootPool_slot_bounds {w totalBits V : ℕ} {e : RootPoolEnv}
    (hv : RootPoolEnvValid w totalBits V e) {p : ℕ} (hp : p < e.poolCap) :
    SlotBounds w totalBits e p := by
  have hmul : (p + 1) * e.valBits ≤ poolValBits e := Nat.mul_le_mul_right e.valBits hp
  have hle : e.valPoolBitOff + (p + 1) * e.valBits ≤ totalBits := by
    wram_omega [hv.hval_tot, hmul]
  have hlt : e.valPoolBitOff + p * e.valBits < totalBits := by
    by_cases hv0 : e.valBits = 0
    · simpa only [hv0, Nat.mul_zero, Nat.add_zero] using hv.hval_pos
    · rw [Nat.succ_mul] at hmul
      wram_omega [hv.hval_tot, hmul]
  exact ⟨hlt, hle, hlt.trans_le hv.htotal_pow⟩

/-- Representation invariant of the opposite-ends slab/tail shared root value pool for per-root
active item counts `counts : ℕ → ℕ` and logical value arrays `vals : ℕ → ℕ → ℕ`. -/
structure RootPoolRep (V : ℕ) (e : RootPoolEnv) (counts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Total live slots across all roots fits in `e.poolCap`. -/
  sum_le : (∑ u₁ ∈ range e.numRoots, counts u₁) ≤ e.poolCap
  /-- Total allocated slab slots plus tail slots equals the sum of active counts. -/
  st_eq : readDirField e mem dirSUsedIdx * e.slabSize + readDirField e mem dirTUsedIdx =
    ∑ u₁ ∈ range e.numRoots, counts u₁
  /-- Per-root capacity, slab lower bound, tail `< 2 * K` bound, and value universe bound. -/
  root_bounds : ∀ u₁ < e.numRoots,
    counts u₁ ≤ e.tableCap1 ∧
    readDirField e mem (dirSlabCntIdx u₁) * e.slabSize ≤ counts u₁ ∧
    counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize < 2 * e.slabSize ∧
    (∀ idx < counts u₁, vals u₁ idx < V)
  /-- Forward bijection on allocated slabs `[0, sUsed)`: root slabs map to distinct physical
  slabs matching `vals`. -/
  slab_fwd : ∀ u₁ < e.numRoots, ∀ j < readDirField e mem (dirSlabCntIdx u₁),
    let s := readDirField e mem (dirRootSlabIdx e u₁ j)
    s < readDirField e mem dirSUsedIdx ∧
    readDirField e mem (dirSlabOwnerRootIdx e s) = u₁ ∧
    readDirField e mem (dirSlabOwnerOrdIdx e s) = j ∧
    ∀ off < e.slabSize,
      readPoolSlot e mem (s * e.slabSize + off) = vals u₁ (j * e.slabSize + off)
  /-- Backward bijection from physical slabs `[0, sUsed)` to owning `(u₁, j)`. -/
  slab_bwd : ∀ s < readDirField e mem dirSUsedIdx,
    let u₁ := readDirField e mem (dirSlabOwnerRootIdx e s)
    let j := readDirField e mem (dirSlabOwnerOrdIdx e s)
    u₁ < e.numRoots ∧ j < readDirField e mem (dirSlabCntIdx u₁) ∧
    readDirField e mem (dirRootSlabIdx e u₁ j) = s
  /-- Forward bijection on allocated tail slots `[0, tUsed)` stored downward from `poolCap - 1`. -/
  tail_fwd : ∀ u₁ < e.numRoots,
    ∀ ord < counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize,
    let t := readDirField e mem (dirRootTailPosIdx e u₁ ord)
    t < readDirField e mem dirTUsedIdx ∧
    readDirField e mem (dirTailOwnerRootIdx e t) = u₁ ∧
    readDirField e mem (dirTailOwnerOrdIdx e t) = ord ∧
    readPoolSlot e mem (e.poolCap - 1 - t) =
      vals u₁ (readDirField e mem (dirSlabCntIdx u₁) * e.slabSize + ord)
  /-- Backward bijection from tail slots `[0, tUsed)` to owning `(u₁, ord)`. -/
  tail_bwd : ∀ t < readDirField e mem dirTUsedIdx,
    let u₁ := readDirField e mem (dirTailOwnerRootIdx e t)
    let ord := readDirField e mem (dirTailOwnerOrdIdx e t)
    u₁ < e.numRoots ∧
    ord < counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize ∧
    readDirField e mem (dirRootTailPosIdx e u₁ ord) = t

private structure DirIdxsLt (e : RootPoolEnv) (u₁ j s ord t : ℕ) : Prop where
  d0 : dirSUsedIdx < poolDirFields e
  d1 : dirTUsedIdx < poolDirFields e
  cnt : dirSlabCntIdx u₁ < poolDirFields e
  rslab : dirRootSlabIdx e u₁ j < poolDirFields e
  sor : dirSlabOwnerRootIdx e s < poolDirFields e
  soo : dirSlabOwnerOrdIdx e s < poolDirFields e
  rtail : dirRootTailPosIdx e u₁ ord < poolDirFields e
  tor : dirTailOwnerRootIdx e t < poolDirFields e
  too : dirTailOwnerOrdIdx e t < poolDirFields e

private theorem rootPool_tUsed_le {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem) :
    readDirField e mem dirTUsedIdx ≤ 2 * e.numRoots * e.slabSize := by
  let f : Fin (readDirField e mem dirTUsedIdx) → Fin e.numRoots × Fin (2 * e.slabSize) :=
    fun ⟨t', ht'⟩ =>
      let ⟨hu, hord, _⟩ := hrep.tail_bwd t' ht'
      let ⟨_, _, h2K, _⟩ := hrep.root_bounds _ hu
      ⟨⟨_, hu⟩, ⟨_, hord.trans h2K⟩⟩
  have hinj : Function.Injective f := by
    intro ⟨t1, ht1⟩ ⟨t2, ht2⟩ heq
    have hr1 : (f ⟨t1, ht1⟩).1.val = (f ⟨t2, ht2⟩).1.val := congrArg (fun p => p.1.val) heq
    have ho1 : (f ⟨t1, ht1⟩).2.val = (f ⟨t2, ht2⟩).2.val := congrArg (fun p => p.2.val) heq
    dsimp only [f] at hr1 ho1
    ext
    dsimp only
    obtain ⟨_, _, heq1⟩ := hrep.tail_bwd t1 ht1
    obtain ⟨_, _, heq2⟩ := hrep.tail_bwd t2 ht2
    rw [← heq1, ← heq2, hr1, ho1]
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_left_comm,
    ← Nat.mul_assoc] at hcard
  exact hcard

private theorem rootPool_j_lt_maxRootSlabs {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem)
    {u₁ j : ℕ} (hu : u₁ < e.numRoots) (hj : j < readDirField e mem (dirSlabCntIdx u₁)) :
    j < maxRootSlabs e := by
  obtain ⟨hc_le, hqK, h2K, _⟩ := hrep.root_bounds u₁ hu
  dsimp only [maxRootSlabs]
  by_cases hs0 : e.slabSize = 0
  · omega
  · have hK1 : 1 ≤ e.slabSize := Nat.pos_of_ne_zero hs0
    have hmul : (j + 1) * e.slabSize ≤ readDirField e mem (dirSlabCntIdx u₁) * e.slabSize :=
      Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hmul
    rw [max_eq_left hK1]
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hK1).mpr (by omega))

private theorem rootPool_s_lt_maxPoolSlabs {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem)
    {s : ℕ} (hs : s < readDirField e mem dirSUsedIdx) :
    s < maxPoolSlabs e := by
  dsimp only [maxPoolSlabs]
  by_cases hs0 : e.slabSize = 0
  · obtain ⟨hu, _, _⟩ := hrep.slab_bwd s hs
    obtain ⟨_, _, h2K, _⟩ := hrep.root_bounds _ hu
    omega
  · have hK1 : 1 ≤ e.slabSize := Nat.pos_of_ne_zero hs0
    have hst := hrep.st_eq.trans_le hrep.sum_le
    have hmul : (s + 1) * e.slabSize ≤ readDirField e mem dirSUsedIdx * e.slabSize :=
      Nat.mul_le_mul_right _ hs
    rw [Nat.succ_mul] at hmul
    rw [max_eq_left hK1]
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hK1).mpr (by omega))

private theorem rootPool_dirIdx_lt {e : RootPoolEnv} {u₁ j s ord t : ℕ}
    (hu : u₁ < e.numRoots) (hj : j < maxRootSlabs e) (hs : s < maxPoolSlabs e)
    (hord : ord < 2 * e.slabSize) (ht : t < tailDirCap e) :
    DirIdxsLt e u₁ j s ord t := by
  have hm1 : u₁ * maxRootSlabs e + j < e.numRoots * maxRootSlabs e := by stride_omega
  have hm2 : u₁ * (2 * e.slabSize) + ord < e.numRoots * (2 * e.slabSize) := by stride_omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_omega [hm1, hm2]

private theorem rootPool_tailDirCap_pos (e : RootPoolEnv) : 0 < tailDirCap e := by
  dsimp only [tailDirCap]
  omega

private theorem rootPool_dir_congr {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem mem' : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem)
    (hdir : ∀ idx < poolDirFields e, readDirField e mem' idx = readDirField e mem idx) :
    (readDirField e mem' dirSUsedIdx * e.slabSize + readDirField e mem' dirTUsedIdx =
      ∑ u₁ ∈ range e.numRoots, counts u₁) ∧
    (readDirField e mem' dirSUsedIdx = readDirField e mem dirSUsedIdx) ∧
    (readDirField e mem' dirTUsedIdx = readDirField e mem dirTUsedIdx) ∧
    (∀ {u₁}, u₁ < e.numRoots →
      readDirField e mem' (dirSlabCntIdx u₁) = readDirField e mem (dirSlabCntIdx u₁)) ∧
    (∀ s < readDirField e mem' dirSUsedIdx,
      readDirField e mem' (dirSlabOwnerRootIdx e s) < e.numRoots ∧
        readDirField e mem' (dirSlabOwnerOrdIdx e s) <
          readDirField e mem' (dirSlabCntIdx (readDirField e mem' (dirSlabOwnerRootIdx e s))) ∧
        readDirField e mem'
          (dirRootSlabIdx e (readDirField e mem' (dirSlabOwnerRootIdx e s))
            (readDirField e mem' (dirSlabOwnerOrdIdx e s))) = s) ∧
    (∀ t < readDirField e mem' dirTUsedIdx,
      readDirField e mem' (dirTailOwnerRootIdx e t) < e.numRoots ∧
        readDirField e mem' (dirTailOwnerOrdIdx e t) <
          counts (readDirField e mem' (dirTailOwnerRootIdx e t)) -
            readDirField e mem' (dirSlabCntIdx (readDirField e mem' (dirTailOwnerRootIdx e t))) *
              e.slabSize ∧
        readDirField e mem'
          (dirRootTailPosIdx e (readDirField e mem' (dirTailOwnerRootIdx e t))
            (readDirField e mem' (dirTailOwnerOrdIdx e t))) = t) := by
  have htu_le := rootPool_tUsed_le hrep
  have h2pf : 2 ≤ poolDirFields e := by
    dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
      dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap]
    omega
  have htc : 0 < tailDirCap e := rootPool_tailDirCap_pos e
  have hd0 : readDirField e mem' dirSUsedIdx = readDirField e mem dirSUsedIdx :=
    hdir dirSUsedIdx (Nat.lt_of_lt_of_le (by decide : 0 < 2) h2pf)
  have hd1 : readDirField e mem' dirTUsedIdx = readDirField e mem dirTUsedIdx :=
    hdir dirTUsedIdx (Nat.lt_of_lt_of_le (by decide : 1 < 2) h2pf)
  have hq : ∀ {u₁}, u₁ < e.numRoots →
      readDirField e mem' (dirSlabCntIdx u₁) = readDirField e mem (dirSlabCntIdx u₁) := fun hu => by
    obtain ⟨_, _, h2K, _⟩ := hrep.root_bounds _ hu
    have h2K_pos : 0 < 2 * e.slabSize := Nat.lt_of_le_of_lt (Nat.zero_le _) h2K
    exact hdir _ (rootPool_dirIdx_lt hu (Nat.succ_pos _) (Nat.succ_pos _) h2K_pos htc).cnt
  refine ⟨?_, hd0, hd1, hq, fun s hs => ?_, fun t ht => ?_⟩
  · rw [hd0, hd1]
    exact hrep.st_eq
  · rw [hd0] at hs
    obtain ⟨hu, hj, heq_s⟩ := hrep.slab_bwd s hs
    obtain ⟨_, _, h2K, _⟩ := hrep.root_bounds _ hu
    have h2K_pos : 0 < 2 * e.slabSize := Nat.lt_of_le_of_lt (Nat.zero_le _) h2K
    set u₁ := readDirField e mem (dirSlabOwnerRootIdx e s)
    set j := readDirField e mem (dirSlabOwnerOrdIdx e s)
    have hidx := rootPool_dirIdx_lt hu (rootPool_j_lt_maxRootSlabs hrep hu hj)
      (rootPool_s_lt_maxPoolSlabs hrep hs) h2K_pos htc
    rw [hdir _ hidx.sor, hdir _ hidx.soo, hq hu, hdir _ hidx.rslab]
    exact ⟨hu, hj, heq_s⟩
  · rw [hd1] at ht
    obtain ⟨hu, hord, heq_t⟩ := hrep.tail_bwd t ht
    set u₁ := readDirField e mem (dirTailOwnerRootIdx e t)
    set ord := readDirField e mem (dirTailOwnerOrdIdx e t)
    obtain ⟨_, _, h2K, _⟩ := hrep.root_bounds u₁ hu
    have ht_tc : t < tailDirCap e := by
      dsimp only [tailDirCap]
      omega
    have hidx := rootPool_dirIdx_lt hu (Nat.succ_pos _) (Nat.succ_pos _) (hord.trans h2K) ht_tc
    rw [hdir _ hidx.tor, hdir _ hidx.too, hq hu, hdir _ hidx.rtail]
    exact ⟨hu, hord, heq_t⟩

/-- Bitstream-slice congruence for `RootPoolRep`. -/
theorem RootPoolRep.congr {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {mem mem' : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem)
    (hdir : ∀ idx < poolDirFields e, readDirField e mem' idx = readDirField e mem idx)
    (hval : ∀ p < e.poolCap, readPoolSlot e mem' p = readPoolSlot e mem p) :
    RootPoolRep V e counts vals mem' := by
  obtain ⟨hst_eq, hd0, hd1, hq, hslab_bwd, htail_bwd⟩ := rootPool_dir_congr hrep hdir
  have htu_le := rootPool_tUsed_le hrep
  have hst := hrep.st_eq.trans_le hrep.sum_le
  have htc : 0 < tailDirCap e := rootPool_tailDirCap_pos e
  refine ⟨hrep.sum_le, hst_eq, ?_, ?_, hslab_bwd, ?_, htail_bwd⟩
  · intro u₁ hu
    rw [hq hu]
    exact hrep.root_bounds u₁ hu
  · intro u₁ hu j hj
    dsimp only
    rw [hq hu] at hj
    obtain ⟨_, _, h2K, _⟩ := hrep.root_bounds u₁ hu
    have h2K_pos : 0 < 2 * e.slabSize := Nat.lt_of_le_of_lt (Nat.zero_le _) h2K
    obtain ⟨hs_lt, hso_r, hso_o, hvals⟩ := hrep.slab_fwd u₁ hu j hj
    set s := readDirField e mem (dirRootSlabIdx e u₁ j)
    have hidx := rootPool_dirIdx_lt hu (rootPool_j_lt_maxRootSlabs hrep hu hj)
      (rootPool_s_lt_maxPoolSlabs hrep hs_lt) h2K_pos htc
    rw [hdir _ hidx.rslab, hd0, hdir _ hidx.sor, hdir _ hidx.soo]
    refine ⟨hs_lt, hso_r, hso_o, fun off hoff => ?_⟩
    have hmul : (readDirField e mem (dirRootSlabIdx e u₁ j) + 1) * e.slabSize ≤
        readDirField e mem dirSUsedIdx * e.slabSize := Nat.mul_le_mul_right _ hs_lt
    rw [Nat.succ_mul] at hmul
    rw [hval _ (by omega)]
    exact hvals off hoff
  · intro u₁ hu ord hord
    dsimp only
    rw [hq hu] at hord ⊢
    obtain ⟨ht_lt, hto_r, hto_o, hpv⟩ := hrep.tail_fwd u₁ hu ord hord
    set t := readDirField e mem (dirRootTailPosIdx e u₁ ord)
    obtain ⟨_, _, h2K, _⟩ := hrep.root_bounds u₁ hu
    have ht_tc : t < tailDirCap e := by
      dsimp only [tailDirCap]
      omega
    have hidx := rootPool_dirIdx_lt hu (Nat.succ_pos _) (Nat.succ_pos _) (hord.trans h2K) ht_tc
    rw [hdir _ hidx.rtail, hd1, hdir _ hidx.tor, hdir _ hidx.too, hval _ (by omega)]
    exact ⟨ht_lt, hto_r, hto_o, hpv⟩

/-! ## Section 2: Directory and Physical-Slot Primitives -/

/-- Parameter-free `Memory.Prog` reading directory field `idx` (`ptrBits` bits). -/
def readDirFieldGenProg : RootPoolEnv × ℕ → Memory.Prog ℕ
  | (e, idx) => do
    let bitPos ← pure (e.dirBitOff + idx * e.ptrBits)
    readBitsAtGenProg ⟨e.streamBase, bitPos, e.ptrBits, e.w⟩

/-- Admissibility domain for `readDirFieldGenProg`. -/
@[expose] def ReadDirFieldPre (w : ℕ) : RootPoolEnv × ℕ → Memory.State → Prop
  | (e, idx), s =>
    ∃ totalBits V, RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧ idx < poolDirFields e

/-- `Memory.FramedTriple` specification for `readDirFieldGenProg`. -/
theorem readDirField_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {idx : ℕ}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hidx : idx < poolDirFields e) :
    Memory.FramedTriple w s (readDirFieldGenProg (e, idx)) 2 ∅ fun r t =>
      r = readDirField e s.mem idx ∧ t = s := by
  have hweq := hv.hw
  subst hweq
  dsimp only [readDirFieldGenProg, readDirField]
  rw [pure_bind]
  exact readBitsAtGenProg_framedTriple rfl (rootPool_w_pos hv)
    (rootPool_dir_bounds hv hidx).bit_lt hfr

/-- Uniform parameter-free `Realizes .exact` certificate for `readDirFieldGenProg`. -/
theorem realizes_readDirFieldGen :
    Realizes .exact readDirFieldGenProg WordEncoding.encode WordEncoding.encode
      ReadDirFieldPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨e, idx⟩
    obtain ⟨totalBits, V, hv, hfr, hidx⟩ := h
    have hb := rootPool_dir_bounds hv hidx
    dsimp only [BitAccessPre, Fits]
    first
    | exact hb.bit_fit
    | exact ⟨totalBits, hv.hw, rootPool_w_pos hv, hv.hptr_w, hb.bit_lt, hfr⟩

/-- `readDirFieldGenProg` leaves the memory state unchanged. -/
theorem clientState_readDirFieldGenProg (e : RootPoolEnv) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readDirFieldGenProg (e, idx)) = s := by
  dsimp only [readDirFieldGenProg]
  rw [pure_bind, clientState_readBitsAtGenProg]

/-- `readDirFieldGenProg` returns `readDirField e s.mem idx`. -/
theorem clientResult_readDirFieldGenProg (e : RootPoolEnv) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readDirFieldGenProg (e, idx)) = readDirField e s.mem idx := by
  dsimp only [readDirFieldGenProg, readDirField]
  rw [pure_bind, clientResult_readBitsAtGenProg]

/-- `readDirFieldGenProg` has constant memory charge `2`. -/
@[simp] theorem memoryCost_readDirFieldGenProg (e : RootPoolEnv) (idx : ℕ) (s : Memory.State) :
    memoryCost (readDirFieldGenProg (e, idx)) s = 2 := by
  dsimp only [readDirFieldGenProg]
  rw [pure_bind, memoryCost_readBitsAtGenProg]

/-- Parameter-free `Memory.Prog` writing `val < 2 ^ ptrBits` to directory field `idx`. -/
def writeDirFieldGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (e, (idx, val)) => do
    let bitPos ← pure (e.dirBitOff + idx * e.ptrBits)
    writeBitsAtGenProg (⟨e.streamBase, bitPos, e.ptrBits, e.w⟩, val)

/-- Admissibility domain for `writeDirFieldGenProg`. -/
@[expose] def WriteDirFieldPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (idx, val)), s =>
    ∃ totalBits V, RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      idx < poolDirFields e ∧ val < 2 ^ e.ptrBits

private theorem writeDirOrPool_framedTriple {w totalBits : ℕ}
    {base bitPos width val : ℕ} {s : Memory.State} (hw_pos : 0 < w)
    (hkw : width ≤ w) (hpos : bitPos < totalBits) (hwf : Memory.WellFormed w s)
    (hfr : base + packedWords totalBits 1 w ≤ s.frontier) (hval : val < 2 ^ width) :
    Memory.FramedTriple w s (writeBitsAtGenProg (⟨base, bitPos, width, w⟩, val)) 4
      (Set.Ico base (base + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      readBitsAt base bitPos width w t.mem = val ∧
      ∀ off' width', (bitPos + width ≤ off' ∨ off' + width' ≤ bitPos) →
        readBitsAt base off' width' w t.mem = readBitsAt base off' width' w s.mem := by
  refine (writeBitsAtGenProg_framedTriple_unit (w := w) (endBit := totalBits)
    (bitPos := bitPos) (width := width) (val := val) hkw hpos hwf hfr).mono le_rfl
    fun _ t ⟨_, ht⟩ => ?_
  rw [ht]
  exact ⟨rfl, readBitsAt_writeBitsAt_self _ _ _ _ _ hval,
    fun _ _ hdisj => readBitsAt_writeBitsAt_of_disjoint hw_pos hdisj _ _⟩

private theorem strided_bits_disjoint {base width i j : ℕ} (hne : j ≠ i) :
    base + i * width + width ≤ base + j * width ∨
      base + j * width + width ≤ base + i * width := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hm : (j + 1) * width ≤ i * width := Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at hm
    exact Or.inr (by omega)
  · have hm : (i + 1) * width ≤ j * width := Nat.mul_le_mul_right _ hgt
    rw [Nat.succ_mul] at hm
    exact Or.inl (by omega)

/-- `Memory.FramedTriple` specification for `writeDirFieldGenProg`. -/
theorem writeDirField_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {idx val : ℕ}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hidx : idx < poolDirFields e) (hval : val < 2 ^ e.ptrBits) :
    Memory.FramedTriple w s (writeDirFieldGenProg (e, (idx, val))) 4
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      readDirField e t.mem idx = val ∧
      (∀ idx', idx' ≠ idx → readDirField e t.mem idx' = readDirField e s.mem idx') ∧
      (∀ p < e.poolCap, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have hb := rootPool_dir_bounds hv hidx
  have hw_pos := rootPool_w_pos hv
  have hweq := hv.hw
  subst hweq
  dsimp only [writeDirFieldGenProg]
  rw [pure_bind]
  have hend : e.dirBitOff + idx * e.ptrBits + e.ptrBits ≤ e.valPoolBitOff := by
    have h := hb.end_le
    rw [Nat.succ_mul, ← Nat.add_assoc] at h
    exact h
  have hdir_end : e.dirBitOff + idx * e.ptrBits + e.ptrBits ≤ e.dirBitOff + poolDirBits e := by
    have h := Nat.mul_le_mul_right e.ptrBits hidx
    rw [Nat.succ_mul] at h
    change idx * e.ptrBits + e.ptrBits ≤ poolDirBits e at h
    omega
  refine (writeDirOrPool_framedTriple hw_pos hv.hptr_w hb.bit_lt hwf
    hfr hval).mono le_rfl fun _ t ⟨hfr_t, hrd_self, hdisj⟩ => ?_
  refine ⟨hfr_t, hrd_self, fun idx' hne => ?_, fun p hp => ?_, fun off width hdis => ?_⟩
  · exact hdisj _ _ (strided_bits_disjoint hne)
  · exact hdisj _ _ (Or.inl (by wram_omega [hend]))
  · exact hdisj _ _ (hdis.elim (fun h => Or.inr (by wram_omega [h]))
      (fun h => Or.inl (by omega)))

/-- Uniform parameter-free `Realizes .exact` certificate for `writeDirFieldGenProg`. -/
theorem realizes_writeDirFieldGen :
    Realizes .exact writeDirFieldGenProg WordEncoding.encode WordEncoding.encode
      WriteDirFieldPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨e, ⟨idx, val⟩⟩
    obtain ⟨totalBits, V, hv, hfr, hidx, _⟩ := h
    have hb := rootPool_dir_bounds hv hidx
    dsimp only [BitAccessPre, Fits]
    first
    | exact hb.bit_fit
    | exact ⟨totalBits, hv.hw, rootPool_w_pos hv, hv.hptr_w, hb.bit_lt, hfr⟩

/-- `writeDirFieldGenProg` has constant memory charge `4`. -/
@[simp] theorem memoryCost_writeDirFieldGenProg (e : RootPoolEnv) (idx val : ℕ)
    (s : Memory.State) :
    memoryCost (writeDirFieldGenProg (e, (idx, val))) s = 4 := by
  dsimp only [writeDirFieldGenProg]
  rw [pure_bind, memoryCost_writeBitsAtGenProg]

/-- Parameter-free `Memory.Prog` reading physical value slot `p` (`valBits` bits). -/
def readPoolSlotGenProg : RootPoolEnv × ℕ → Memory.Prog ℕ
  | (e, p) => do
    let bitPos ← pure (e.valPoolBitOff + p * e.valBits)
    readBitsAtGenProg ⟨e.streamBase, bitPos, e.valBits, e.w⟩

/-- Admissibility domain for `readPoolSlotGenProg`. -/
@[expose] def ReadPoolSlotPre (w : ℕ) : RootPoolEnv × ℕ → Memory.State → Prop
  | (e, p), s =>
    ∃ totalBits V, RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧ p < e.poolCap

/-- `Memory.FramedTriple` specification for `readPoolSlotGenProg`. -/
theorem readPoolSlot_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {p : ℕ}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hp : p < e.poolCap) :
    Memory.FramedTriple w s (readPoolSlotGenProg (e, p)) 2 ∅ fun r t =>
      r = readPoolSlot e s.mem p ∧ t = s := by
  have hweq := hv.hw
  subst hweq
  dsimp only [readPoolSlotGenProg, readPoolSlot]
  rw [pure_bind]
  exact readBitsAtGenProg_framedTriple rfl (rootPool_w_pos hv)
    (rootPool_slot_bounds hv hp).bit_lt hfr

/-- Uniform parameter-free `Realizes .exact` certificate for `readPoolSlotGenProg`. -/
theorem realizes_readPoolSlotGen :
    Realizes .exact readPoolSlotGenProg WordEncoding.encode WordEncoding.encode
      ReadPoolSlotPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨e, p⟩
    obtain ⟨totalBits, V, hv, hfr, hp⟩ := h
    have hb := rootPool_slot_bounds hv hp
    dsimp only [BitAccessPre, Fits]
    first
    | exact hb.bit_fit
    | exact ⟨totalBits, hv.hw, rootPool_w_pos hv, hv.hval_w, hb.bit_lt, hfr⟩

/-- `readPoolSlotGenProg` has constant memory charge `2`. -/
@[simp] theorem memoryCost_readPoolSlotGenProg (e : RootPoolEnv) (p : ℕ) (s : Memory.State) :
    memoryCost (readPoolSlotGenProg (e, p)) s = 2 := by
  dsimp only [readPoolSlotGenProg]
  rw [pure_bind, memoryCost_readBitsAtGenProg]

/-- Parameter-free `Memory.Prog` writing `val < V` into physical value slot `p`. -/
def writePoolSlotGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (e, (p, val)) => do
    let bitPos ← pure (e.valPoolBitOff + p * e.valBits)
    writeBitsAtGenProg (⟨e.streamBase, bitPos, e.valBits, e.w⟩, val)

/-- Admissibility domain for `writePoolSlotGenProg`. -/
@[expose] def WritePoolSlotPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (p, val)), s =>
    ∃ totalBits V, RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧ p < e.poolCap ∧ val < V

/-- `Memory.FramedTriple` specification for `writePoolSlotGenProg`. -/
theorem writePoolSlot_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {p val : ℕ}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hp : p < e.poolCap) (hval : val < V) :
    Memory.FramedTriple w s (writePoolSlotGenProg (e, (p, val))) 4
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      readPoolSlot e t.mem p = val ∧
      (∀ p', p' ≠ p → readPoolSlot e t.mem p' = readPoolSlot e s.mem p') ∧
      (∀ idx < poolDirFields e, readDirField e t.mem idx = readDirField e s.mem idx) ∧
      (∀ off width,
        (off + width ≤ e.valPoolBitOff ∨ e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have hb := rootPool_slot_bounds hv hp
  have hw_pos := rootPool_w_pos hv
  have hweq := hv.hw
  subst hweq
  dsimp only [writePoolSlotGenProg]
  rw [pure_bind]
  have hp_mul : p * e.valBits + e.valBits ≤ poolValBits e := by
    have h := Nat.mul_le_mul_right e.valBits hp
    rw [Nat.succ_mul] at h
    exact h
  refine (writeDirOrPool_framedTriple hw_pos hv.hval_w hb.bit_lt hwf
    hfr (hval.trans_le hv.hV_vb)).mono le_rfl
    fun _ t ⟨hfr_t, hrd_self, hdisj⟩ => ?_
  refine ⟨hfr_t, hrd_self, fun p' hne => ?_, fun idx hidx => ?_, fun off width hdis => ?_⟩
  · exact hdisj _ _ (strided_bits_disjoint hne)
  · have hdb := rootPool_dir_bounds hv hidx
    have hdend : e.dirBitOff + idx * e.ptrBits + e.ptrBits ≤ e.valPoolBitOff := by
      have h := hdb.end_le
      rw [Nat.succ_mul, ← Nat.add_assoc] at h
      exact h
    exact hdisj _ _ (Or.inr (by wram_omega [hdend]))
  · exact hdisj _ _ (hdis.elim (fun h => Or.inr (by wram_omega [h]))
      (fun h => Or.inl (by wram_omega [hp_mul, h])))

/-- Uniform parameter-free `Realizes .exact` certificate for `writePoolSlotGenProg`. -/
theorem realizes_writePoolSlotGen :
    Realizes .exact writePoolSlotGenProg WordEncoding.encode WordEncoding.encode
      WritePoolSlotPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨e, ⟨p, val⟩⟩
    obtain ⟨totalBits, V, hv, hfr, hp, _⟩ := h
    have hb := rootPool_slot_bounds hv hp
    dsimp only [BitAccessPre, Fits]
    first
    | exact hb.bit_fit
    | exact ⟨totalBits, hv.hw, rootPool_w_pos hv, hv.hval_w, hb.bit_lt, hfr⟩

/-- `writePoolSlotGenProg` has constant memory charge `4`. -/
@[simp] theorem memoryCost_writePoolSlotGenProg (e : RootPoolEnv) (p val : ℕ) (s : Memory.State) :
    memoryCost (writePoolSlotGenProg (e, (p, val))) s = 4 := by
  dsimp only [writePoolSlotGenProg]
  rw [pure_bind, memoryCost_writeBitsAtGenProg]

/-! ## Section 3: `poolSlotOf` and `O(1)` Point Operations -/

/-- Pure resolution from logical `(u₁, idx)` to physical slot index `< e.poolCap`. -/
@[expose] def poolSlotOf (e : RootPoolEnv) (mem : ℕ → ℕ) (u₁ idx : ℕ) : ℕ :=
  let q_b := readDirField e mem (dirSlabCntIdx u₁)
  if idx < q_b * e.slabSize then
    readDirField e mem (dirRootSlabIdx e u₁ (idx / e.slabSize)) * e.slabSize + idx % e.slabSize
  else
    e.poolCap - 1 - readDirField e mem (dirRootTailPosIdx e u₁ (idx - q_b * e.slabSize))

private theorem poolSlotOf_slab_lt_slabUsed {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} (hK : 1 ≤ e.slabSize)
    (hrep : RootPoolRep V e counts vals mem) {u₁ idx : ℕ} (hu : u₁ < e.numRoots)
    (hlt : idx < readDirField e mem (dirSlabCntIdx u₁) * e.slabSize) :
    let s := readDirField e mem (dirRootSlabIdx e u₁ (idx / e.slabSize))
    s * e.slabSize + idx % e.slabSize < readDirField e mem dirSUsedIdx * e.slabSize := by
  have hj : idx / e.slabSize < readDirField e mem (dirSlabCntIdx u₁) :=
    (Nat.div_lt_iff_lt_mul hK).mpr hlt
  have hs_lt := (hrep.slab_fwd u₁ hu (idx / e.slabSize) hj).1
  have hmul : (readDirField e mem (dirRootSlabIdx e u₁ (idx / e.slabSize)) + 1) * e.slabSize ≤
      readDirField e mem dirSUsedIdx * e.slabSize :=
    Nat.mul_le_mul_right _ hs_lt
  rw [Nat.succ_mul] at hmul
  have := Nat.mod_lt idx hK
  omega

private theorem poolSlotOf_inj {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {mem : ℕ → ℕ} (hK : 1 ≤ e.slabSize) (hrep : RootPoolRep V e counts vals mem)
    {u₁ idx₁ u₂ idx₂ : ℕ} (hu₁ : u₁ < e.numRoots) (hidx₁ : idx₁ < counts u₁)
    (hu₂ : u₂ < e.numRoots) (hidx₂ : idx₂ < counts u₂)
    (heq : poolSlotOf e mem u₁ idx₁ = poolSlotOf e mem u₂ idx₂) : u₁ = u₂ ∧ idx₁ = idx₂ := by
  have hst_le := hrep.st_eq.trans_le hrep.sum_le
  dsimp only [poolSlotOf] at heq
  split_ifs at heq with hlt1 hlt2 hlt2
  · obtain ⟨_, hso₁_r, hso₁_o, _⟩ :=
      hrep.slab_fwd u₁ hu₁ (idx₁ / e.slabSize) ((Nat.div_lt_iff_lt_mul hK).mpr hlt1)
    obtain ⟨_, hso₂_r, hso₂_o, _⟩ :=
      hrep.slab_fwd u₂ hu₂ (idx₂ / e.slabSize) ((Nat.div_lt_iff_lt_mul hK).mpr hlt2)
    set s₁ := readDirField e mem (dirRootSlabIdx e u₁ (idx₁ / e.slabSize))
    set s₂ := readDirField e mem (dirRootSlabIdx e u₂ (idx₂ / e.slabSize))
    have hs_eq : s₁ = s₂ := by
      have hdisj : ∀ a b c d : ℕ, a < b → c < e.slabSize → d < e.slabSize →
          a * e.slabSize + c = b * e.slabSize + d → False := fun a b c d hab hc hd he => by
        have hm : (a + 1) * e.slabSize ≤ b * e.slabSize := Nat.mul_le_mul_right _ hab
        rw [Nat.succ_mul] at hm
        omega
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hdisj s₁ s₂ (idx₁ % e.slabSize) (idx₂ % e.slabSize) hlt
          (Nat.mod_lt _ hK) (Nat.mod_lt _ hK) heq
      · exact hdisj s₂ s₁ (idx₂ % e.slabSize) (idx₁ % e.slabSize) hgt
          (Nat.mod_lt _ hK) (Nat.mod_lt _ hK) heq.symm
    have hoff_eq : idx₁ % e.slabSize = idx₂ % e.slabSize := by
      rw [hs_eq] at heq
      omega
    refine ⟨by rw [← hso₁_r, hs_eq, hso₂_r], ?_⟩
    rw [← Nat.div_add_mod idx₁ e.slabSize, ← Nat.div_add_mod idx₂ e.slabSize,
      ← hso₁_o, hs_eq, hso₂_o, hoff_eq]
  · obtain ⟨_, hqK₂, _, _⟩ := hrep.root_bounds u₂ hu₂
    have ht₂ := (hrep.tail_fwd u₂ hu₂ _ (by omega :
      idx₂ - readDirField e mem (dirSlabCntIdx u₂) * e.slabSize <
        counts u₂ - readDirField e mem (dirSlabCntIdx u₂) * e.slabSize)).1
    have := poolSlotOf_slab_lt_slabUsed hK hrep hu₁ hlt1
    omega
  · obtain ⟨_, hqK₁, _, _⟩ := hrep.root_bounds u₁ hu₁
    have ht₁ := (hrep.tail_fwd u₁ hu₁ _ (by omega :
      idx₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize <
        counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize)).1
    have := poolSlotOf_slab_lt_slabUsed hK hrep hu₂ hlt2
    omega
  · obtain ⟨_, hqK₁, _, _⟩ := hrep.root_bounds u₁ hu₁
    obtain ⟨_, hqK₂, _, _⟩ := hrep.root_bounds u₂ hu₂
    obtain ⟨ht₁_lt, hto₁_r, hto₁_o, _⟩ := hrep.tail_fwd u₁ hu₁ _ (by omega :
      idx₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize <
        counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize)
    obtain ⟨ht₂_lt, hto₂_r, hto₂_o, _⟩ := hrep.tail_fwd u₂ hu₂ _ (by omega :
      idx₂ - readDirField e mem (dirSlabCntIdx u₂) * e.slabSize <
        counts u₂ - readDirField e mem (dirSlabCntIdx u₂) * e.slabSize)
    have ht_eq : readDirField e mem (dirRootTailPosIdx e u₁
        (idx₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize)) =
        readDirField e mem (dirRootTailPosIdx e u₂
          (idx₂ - readDirField e mem (dirSlabCntIdx u₂) * e.slabSize)) := by
      omega
    have hu_eq : u₁ = u₂ := by rw [← hto₁_r, ht_eq, hto₂_r]
    subst hu_eq
    have hord_eq : idx₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize =
        idx₂ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize := by
      rw [← hto₁_o, ht_eq, hto₂_o]
    exact ⟨rfl, by omega⟩

/-- Physical slot bounds, readback equality, and global injectivity for `poolSlotOf`. -/
theorem poolSlotOf_spec {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {mem : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem)
    {u₁ idx : ℕ} (hu : u₁ < e.numRoots) (hidx : idx < counts u₁) :
    poolSlotOf e mem u₁ idx < e.poolCap ∧
    readPoolSlot e mem (poolSlotOf e mem u₁ idx) = vals u₁ idx ∧
    (∀ u₂ idx₂, u₂ < e.numRoots → idx₂ < counts u₂ →
      poolSlotOf e mem u₁ idx = poolSlotOf e mem u₂ idx₂ → u₁ = u₂ ∧ idx = idx₂) := by
  have hK : 1 ≤ e.slabSize := by
    obtain ⟨_, _, htail, _⟩ := hrep.root_bounds u₁ hu
    omega
  have hst_le := hrep.st_eq.trans_le hrep.sum_le
  refine ⟨?_, ?_, fun u₂ idx₂ hu₂ hidx₂ heq => poolSlotOf_inj hK hrep hu hidx hu₂ hidx₂ heq⟩
  · dsimp only [poolSlotOf]
    split_ifs with hlt1
    · exact (poolSlotOf_slab_lt_slabUsed hK hrep hu hlt1).trans_le (by omega)
    · obtain ⟨_, hqK₁, _, _⟩ := hrep.root_bounds u₁ hu
      have ht₁ := (hrep.tail_fwd u₁ hu (idx - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize)
        (by omega)).1
      omega
  · dsimp only [poolSlotOf]
    split_ifs with hlt1
    · obtain ⟨_, _, _, hv₁⟩ :=
        hrep.slab_fwd u₁ hu (idx / e.slabSize) ((Nat.div_lt_iff_lt_mul hK).mpr hlt1)
      rw [hv₁ _ (Nat.mod_lt _ hK), Nat.mul_comm (idx / e.slabSize), Nat.div_add_mod]
    · obtain ⟨_, hqK₁, _, _⟩ := hrep.root_bounds u₁ hu
      obtain ⟨_, _, _, hv₁⟩ :=
        hrep.tail_fwd u₁ hu (idx - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize) (by omega)
      rw [hv₁, Nat.add_sub_cancel' (by omega)]

private def poolLocateSlotGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (e, (u₁, idx)) => do
    let q_b ← readDirFieldGenProg (e, 2 + u₁)
    let slabLim ← pure (q_b * e.slabSize)
    if idx < slabLim then
      let j ← pure (idx / e.slabSize)
      let off ← pure (idx % e.slabSize)
      let mrs ← pure (e.tableCap1 / e.slabSize + 1)
      let s ← readDirFieldGenProg (e, 2 + e.numRoots + u₁ * mrs + j)
      pure (s * e.slabSize + off)
    else
      let ord ← pure (idx - slabLim)
      let mrs ← pure (e.tableCap1 / e.slabSize + 1)
      let mps ← pure (e.poolCap / e.slabSize + 1)
      let offTail ← pure (2 + e.numRoots + e.numRoots * mrs + 2 * mps)
      let t ← readDirFieldGenProg (e, offTail + u₁ * (2 * e.slabSize) + ord)
      pure (e.poolCap - 1 - t)

/-- Admissibility domain for `poolLocateSlotGenProg` and `poolReadValGenProg`. -/
@[expose] def PoolPointPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (u₁, idx)), s =>
    ∃ totalBits V counts vals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolRep V e counts vals s.mem ∧
      u₁ < e.numRoots ∧ idx < counts u₁

private structure LocateBounds (e : RootPoolEnv) (mem : ℕ → ℕ) (u₁ idx : ℕ) : Prop where
  cnt_idx : dirSlabCntIdx u₁ < poolDirFields e
  slab_idx : idx < readDirField e mem (dirSlabCntIdx u₁) * e.slabSize →
    dirRootSlabIdx e u₁ (idx / e.slabSize) < poolDirFields e
  slab_slot : idx < readDirField e mem (dirSlabCntIdx u₁) * e.slabSize →
    readDirField e mem (dirRootSlabIdx e u₁ (idx / e.slabSize)) * e.slabSize +
      idx % e.slabSize < e.poolCap
  tail_idx : ¬ idx < readDirField e mem (dirSlabCntIdx u₁) * e.slabSize →
    dirRootTailPosIdx e u₁ (idx - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize) <
      poolDirFields e
  tail_slot : ¬ idx < readDirField e mem (dirSlabCntIdx u₁) * e.slabSize →
    readDirField e mem
      (dirRootTailPosIdx e u₁ (idx - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize)) <
      e.poolCap

private theorem poolLocateSlot_bounds {w totalBits V : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} {u₁ idx : ℕ}
    (hv : RootPoolEnvValid w totalBits V e) (hrep : RootPoolRep V e counts vals mem)
    (hu : u₁ < e.numRoots) (hidx : idx < counts u₁) :
    LocateBounds e mem u₁ idx := by
  have hst := hrep.st_eq.trans_le hrep.sum_le
  have htu_le := rootPool_tUsed_le hrep
  have hslab := hv.hslab
  have hidx_cnt := rootPool_dirIdx_lt hu (Nat.succ_pos _) (Nat.succ_pos _)
    (by omega : 0 < 2 * e.slabSize) (by wram_omega : 0 < tailDirCap e)
  refine ⟨hidx_cnt.cnt, fun hlt => ?_, fun hlt => ?_, fun hnlt => ?_, fun hnlt => ?_⟩
  · have hj : idx / e.slabSize < readDirField e mem (dirSlabCntIdx u₁) :=
      (Nat.div_lt_iff_lt_mul hslab).mpr hlt
    exact (rootPool_dirIdx_lt hu (rootPool_j_lt_maxRootSlabs hrep hu hj) (Nat.succ_pos _)
      (by omega : 0 < 2 * e.slabSize) (by wram_omega : 0 < tailDirCap e)).rslab
  · exact (poolSlotOf_slab_lt_slabUsed hslab hrep hu hlt).trans_le (by wram_omega)
  · obtain ⟨_, hqK, h2K, _⟩ := hrep.root_bounds u₁ hu
    have hord : idx - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize <
        counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize := by omega
    exact (rootPool_dirIdx_lt hu (Nat.succ_pos _) (Nat.succ_pos _) (hord.trans h2K)
      (by wram_omega : 0 < tailDirCap e)).rtail
  · obtain ⟨_, hqK, _, _⟩ := hrep.root_bounds u₁ hu
    have ht_lt := (hrep.tail_fwd u₁ hu _ (by omega :
      idx - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize <
        counts u₁ - readDirField e mem (dirSlabCntIdx u₁) * e.slabSize)).1
    omega

private theorem poolLocateSlot_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {u₁ idx : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots) (hidx : idx < counts u₁) :
    Memory.FramedTriple w s (poolLocateSlotGenProg (e, (u₁, idx))) 4 ∅ fun r t =>
      r = poolSlotOf e s.mem u₁ idx ∧ t = s := by
  have hbd := poolLocateSlot_bounds hv hrep hu hidx
  have hmax : max e.slabSize 1 = e.slabSize := max_eq_left hv.hslab
  dsimp only [poolLocateSlotGenProg, poolSlotOf]
  rw [show (4 : ℕ) = 2 + 2 from rfl]
  refine ((readDirField_framedTriple hv hfr hbd.cnt_idx).mono le_rfl
    fun q_b t₁ ⟨hq, ht₁⟩ => ?_).bind_same
  rw [ht₁, hq, pure_bind]
  refine Memory.FramedTriple.ite (fun hlt => ?_) (fun hlt => ?_)
  · rw [pure_bind, pure_bind, pure_bind]
    have hri := hbd.slab_idx hlt
    dsimp only [dirRootSlabIdx, dirRootSlabOff, maxRootSlabs] at hri
    rw [hmax] at hri
    refine ((readDirField_framedTriple hv hfr hri).mono le_rfl fun p t₂ ⟨hp, ht₂⟩ => ?_).bind_same
      (c₂ := 0)
    refine FramedTriple.pure ⟨?_, ht₂⟩
    have hlt' : idx < readDirField e s.mem (dirSlabCntIdx u₁) * e.slabSize := hlt
    rw [hp, ite_eq_left hlt']
    dsimp only [dirRootSlabIdx, dirRootSlabOff, maxRootSlabs]
    rw [hmax]
  · rw [pure_bind, pure_bind, pure_bind, pure_bind]
    have hti := hbd.tail_idx hlt
    dsimp only [dirRootTailPosIdx, dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff,
      dirRootSlabOff, maxRootSlabs, maxPoolSlabs, dirSlabCntIdx, dirSlabCntOff] at hti
    rw [hmax, Nat.add_assoc (2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1)),
      ← Nat.two_mul] at hti
    refine ((readDirField_framedTriple hv hfr hti).mono le_rfl fun t t₂ ⟨htp, ht₂⟩ => ?_).bind_same
      (c₂ := 0)
    refine FramedTriple.pure ⟨?_, ht₂⟩
    have hlt' : ¬ idx < readDirField e s.mem (dirSlabCntIdx u₁) * e.slabSize := hlt
    rw [htp, ite_eq_right hlt']
    dsimp only [dirRootTailPosIdx, dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff,
      dirRootSlabOff, maxRootSlabs, maxPoolSlabs, dirSlabCntIdx, dirSlabCntOff]
    rw [hmax]
    exact congrArg (fun k => e.poolCap - 1 - readDirField e s.mem k) (by omega)

private theorem poolLocate_aux_bounds {e : RootPoolEnv} (hu_pos : 0 < e.numRoots)
    (hK : 1 ≤ e.slabSize) :
    e.tableCap1 / e.slabSize + 1 < poolDirFields e ∧
    e.poolCap / e.slabSize + 1 < poolDirFields e ∧
    2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1) +
      2 * (e.poolCap / e.slabSize + 1) < poolDirFields e ∧
    2 * e.slabSize < poolDirFields e := by
  have hmax : max e.slabSize 1 = e.slabSize := max_eq_left hK
  have hm := Nat.le_mul_of_pos_left (maxRootSlabs e) hu_pos
  have htw := Nat.le_mul_of_pos_left (2 * e.slabSize) hu_pos
  have hmain : maxRootSlabs e < poolDirFields e ∧ maxPoolSlabs e < poolDirFields e ∧
      dirRootTailPosOff e < poolDirFields e ∧ 2 * e.slabSize < poolDirFields e := by
    dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
      dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, tailDirCap]
    exact ⟨by omega, by omega, by omega, by omega⟩
  dsimp only [maxRootSlabs, maxPoolSlabs, dirRootTailPosOff, dirSlabOwnerOrdOff,
    dirSlabOwnerRootOff, dirRootSlabOff] at hmain
  rw [hmax, Nat.add_assoc (2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1)),
    ← Nat.two_mul] at hmain
  exact hmain

private theorem realizes_poolLocateSlotGen :
    Realizes .exact poolLocateSlotGenProg WordEncoding.encode WordEncoding.encode
      PoolPointPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, idx⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hrep, hu, hidx⟩ := h
    have hbd := poolLocateSlot_bounds hv hrep hu hidx
    have hd_lt : ∀ {i}, i < poolDirFields e → i < 2 ^ w := fun hi =>
      Nat.lt_of_lt_of_le (hi.trans_le (rootPool_dir_bounds hv hbd.cnt_idx).fields_le)
        ((by wram_omega [hv.hdir_val, hv.hval_pos] : poolDirBits e ≤ totalBits).trans hv.htotal_pow)
    have hmax : max e.slabSize 1 = e.slabSize := max_eq_left hv.hslab
    obtain ⟨hc_le, hqK, _, _⟩ := hrep.root_bounds u₁ hu
    dsimp only [ReadDirFieldPre, Fits] at *
    try rw [clientState_readDirFieldGenProg] at *
    try simp only [clientResult_readDirFieldGenProg] at *
    obtain ⟨hmrs_lt, hmps_lt, hoffTail_lt, htw_lt⟩ :=
      poolLocate_aux_bounds (Nat.lt_of_le_of_lt (Nat.zero_le u₁) hu) hv.hslab
    have htc_w : e.tableCap1 < 2 ^ w := by
      have h := rootPool_coord_fit hwords 5
      rw [encRootPoolEnv_coord_5] at h
      exact h
    have hpc_w : e.poolCap < 2 ^ w := by
      have h := rootPool_coord_fit hwords 6
      rw [encRootPoolEnv_coord_6] at h
      exact h
    rcases hbd with ⟨hcnt_idx, hslab_idx, hslab_slot, htail_idx, htail_slot⟩
    dsimp only [dirSlabCntIdx, dirSlabCntOff, dirRootSlabIdx, dirRootSlabOff, dirRootTailPosIdx,
      dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff, maxRootSlabs,
      maxPoolSlabs] at hslab_idx hslab_slot htail_idx htail_slot
    rw [hmax] at hslab_idx hslab_slot htail_idx htail_slot
    rw [Nat.add_assoc (2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1)),
      ← Nat.two_mul] at htail_idx htail_slot
    try have hts := htail_slot (by assumption)
    first
    | exact hd_lt hcnt_idx | exact hd_lt hmrs_lt | exact hd_lt hmps_lt
    | exact hd_lt hoffTail_lt | exact hd_lt htw_lt
    | exact hd_lt (hslab_idx (by assumption)) | exact hd_lt (htail_idx (by assumption))
    | exact ⟨totalBits, V, hv, hfr, hcnt_idx⟩
    | exact (Nat.le_trans hqK hc_le).trans_lt htc_w
    | omega
    | exact ⟨totalBits, V, hv, hfr, hslab_idx (by assumption)⟩
    | exact ⟨totalBits, V, hv, hfr, htail_idx (by assumption)⟩

private theorem clientState_poolLocateSlotGenProg (e : RootPoolEnv) (u₁ idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (poolLocateSlotGenProg (e, (u₁, idx))) = s := by
  dsimp only [poolLocateSlotGenProg]
  rw [StateTransitionSpec.clientState_bind, clientState_readDirFieldGenProg, pure_bind]
  split_ifs
  · rw [pure_bind, pure_bind, pure_bind, StateTransitionSpec.clientState_bind,
      clientState_readDirFieldGenProg, StateTransitionSpec.clientState_pure]
  · rw [pure_bind, pure_bind, pure_bind, pure_bind, StateTransitionSpec.clientState_bind,
      clientState_readDirFieldGenProg, StateTransitionSpec.clientState_pure]

private theorem clientResult_poolLocateSlotGenProg {e : RootPoolEnv} (hK : 1 ≤ e.slabSize)
    (u₁ idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (poolLocateSlotGenProg (e, (u₁, idx))) =
      poolSlotOf e s.mem u₁ idx := by
  have hmax : max e.slabSize 1 = e.slabSize := max_eq_left hK
  dsimp only [poolLocateSlotGenProg, poolSlotOf]
  rw [StateTransitionSpec.clientResult_bind, clientResult_readDirFieldGenProg,
    clientState_readDirFieldGenProg, pure_bind]
  simp only [dirSlabCntIdx, dirSlabCntOff]
  split_ifs with hlt
  · rw [pure_bind, pure_bind, pure_bind, StateTransitionSpec.clientResult_bind,
      clientResult_readDirFieldGenProg, clientState_readDirFieldGenProg,
      StateTransitionSpec.clientResult_pure]
    simp only [hlt, ite_true]
    dsimp only [dirRootSlabIdx, dirRootSlabOff, maxRootSlabs]
    rw [hmax]
  · rw [pure_bind, pure_bind, pure_bind, pure_bind, StateTransitionSpec.clientResult_bind,
      clientResult_readDirFieldGenProg, clientState_readDirFieldGenProg,
      StateTransitionSpec.clientResult_pure]
    simp only [hlt, ite_false]
    dsimp only [dirRootTailPosIdx, dirRootTailPosOff, dirSlabOwnerOrdOff, dirSlabOwnerRootOff,
      dirRootSlabOff, maxRootSlabs, maxPoolSlabs]
    rw [hmax]
    exact congrArg (fun k => e.poolCap - 1 - readDirField e s.mem k) (by omega)

/-- Parameter-free `O(1)` worst-case read of `vals u₁ idx` from the shared root value pool. -/
def poolReadValGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (e, (u₁, idx)) => do
    let p ← poolLocateSlotGenProg (e, (u₁, idx))
    readPoolSlotGenProg (e, p)

/-- `Memory.FramedTriple` specification for `poolReadValGenProg`. -/
theorem poolReadVal_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {u₁ idx : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots) (hidx : idx < counts u₁) :
    Memory.FramedTriple w s (poolReadValGenProg (e, (u₁, idx))) 6 ∅ fun r t =>
      r = vals u₁ idx ∧ t = s := by
  obtain ⟨hps_lt, hps_rd, _⟩ := poolSlotOf_spec hrep hu hidx
  dsimp only [poolReadValGenProg]
  rw [show (6 : ℕ) = 4 + 2 from rfl]
  refine ((poolLocateSlot_framedTriple hv hfr hrep hu hidx).mono le_rfl
    fun p t₁ ⟨hp, ht₁⟩ => ?_).bind_same
  rw [ht₁, hp]
  exact (readPoolSlot_framedTriple hv hfr hps_lt).mono le_rfl
    fun r t₂ ⟨hr, ht₂⟩ => ⟨hr.trans (by rw [hps_rd]), ht₂⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `poolReadValGenProg`. -/
theorem realizes_poolReadValGen :
    Realizes .exact poolReadValGenProg WordEncoding.encode WordEncoding.encode
      PoolPointPre (fun _ _ => 0) := by
  realize [realizes_poolLocateSlotGen, realizes_readPoolSlotGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, idx⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hrep, hu, hidx⟩ := h
    have hps := poolSlotOf_spec hrep hu hidx
    try rw [clientState_poolLocateSlotGenProg, clientResult_poolLocateSlotGenProg hv.hslab]
    first
    | exact ⟨totalBits, V, counts, vals, hv, hfr, hrep, hu, hidx⟩
    | exact ⟨totalBits, V, hv, hfr, hps.1⟩

/-- Parameter-free `O(1)` worst-case in-place update `vals u₁ idx := newVal`. -/
def poolWriteValGenProg : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (e, (u₁, (idx, newVal))) => do
    let p ← poolLocateSlotGenProg (e, (u₁, idx))
    writePoolSlotGenProg (e, (p, newVal))

/-- Admissibility domain for `poolWriteValGenProg`. -/
@[expose] def PoolWriteValPre (w : ℕ) : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (e, (u₁, (idx, newVal))), s =>
    ∃ totalBits V counts vals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolRep V e counts vals s.mem ∧
      u₁ < e.numRoots ∧ idx < counts u₁ ∧ newVal < V

private theorem rootPoolRep_update_poolSlot {V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {u₁ idx newVal : ℕ} {mem mem' : ℕ → ℕ}
    (hK : 1 ≤ e.slabSize) (hrep : RootPoolRep V e counts vals mem)
    (hu : u₁ < e.numRoots) (hidx : idx < counts u₁) (hval : newVal < V)
    (hdir : ∀ i < poolDirFields e, readDirField e mem' i = readDirField e mem i)
    (hself : readPoolSlot e mem' (poolSlotOf e mem u₁ idx) = newVal)
    (hother : ∀ p', p' ≠ poolSlotOf e mem u₁ idx →
      readPoolSlot e mem' p' = readPoolSlot e mem p') :
    RootPoolRep V e counts
      (Function.update vals u₁ (Function.update (vals u₁) idx newVal)) mem' := by
  obtain ⟨hst_eq, hd0, hd1, hq_eq, hslab_bwd, htail_bwd⟩ := rootPool_dir_congr hrep hdir
  have hslot_eq : ∀ u₂ idx₂, u₂ < e.numRoots → idx₂ < counts u₂ →
      readPoolSlot e mem' (poolSlotOf e mem u₂ idx₂) =
        Function.update vals u₁ (Function.update (vals u₁) idx newVal) u₂ idx₂ := by
    intro u₂ idx₂ hu₂ hidx₂
    by_cases hsame : u₁ = u₂ ∧ idx = idx₂
    · rcases hsame with ⟨rfl, rfl⟩
      rw [hself, Function.update_self, Function.update_self]
    · have hne : poolSlotOf e mem u₂ idx₂ ≠ poolSlotOf e mem u₁ idx :=
        fun heq => hsame (poolSlotOf_inj hK hrep hu hidx hu₂ hidx₂ heq.symm)
      obtain ⟨_, hps₂, _⟩ := poolSlotOf_spec hrep hu₂ hidx₂
      rw [hother _ hne, hps₂]
      rcases eq_or_ne u₂ u₁ with rfl | hu_ne
      · rw [Function.update_self, Function.update_of_ne (fun h => hsame ⟨rfl, h.symm⟩)]
      · rw [Function.update_of_ne hu_ne]
  refine ⟨hrep.sum_le, hst_eq, fun u₂ hu₂ => ?_, fun u₂ hu₂ j hj => ?_, hslab_bwd,
    fun u₂ hu₂ ord hord => ?_, htail_bwd⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hrep.root_bounds u₂ hu₂
    rw [hq_eq hu₂]
    refine ⟨h1, h2, h3, fun i hi => ?_⟩
    rcases eq_or_ne u₂ u₁ with rfl | hu_ne
    · rw [Function.update_self, Function.update_apply]
      split_ifs <;> first | exact hval | exact h4 i hi
    · exact (by simpa only [Function.update_of_ne hu_ne] using h4 i hi)
  · dsimp only
    rw [hq_eq hu₂] at hj
    obtain ⟨hs, hsr, hso, _⟩ := hrep.slab_fwd u₂ hu₂ j hj
    have hidx_lt := rootPool_dirIdx_lt hu₂ (rootPool_j_lt_maxRootSlabs hrep hu₂ hj)
      (rootPool_s_lt_maxPoolSlabs hrep hs) (by omega : 0 < 2 * e.slabSize)
      (rootPool_tailDirCap_pos e)
    rw [hdir _ hidx_lt.rslab, hd0, hdir _ hidx_lt.sor, hdir _ hidx_lt.soo]
    refine ⟨hs, hsr, hso, fun off hoff => ?_⟩
    obtain ⟨_, hqK, _, _⟩ := hrep.root_bounds u₂ hu₂
    have hmul := Nat.succ_mul j e.slabSize ▸ Nat.mul_le_mul_right e.slabSize hj
    have hs' := hslot_eq u₂ (j * e.slabSize + off) hu₂ (by omega)
    dsimp only [poolSlotOf] at hs'
    rwa [ite_eq_left (by omega), Nat.mul_comm j e.slabSize, Nat.mul_add_div hK, Nat.mul_add_mod,
      Nat.div_eq_of_lt hoff, Nat.add_zero, Nat.mod_eq_of_lt hoff, Nat.mul_comm e.slabSize j] at hs'
  · dsimp only
    rw [hq_eq hu₂] at hord ⊢
    obtain ⟨ht, htr, hto, _⟩ := hrep.tail_fwd u₂ hu₂ ord hord
    obtain ⟨_, _, h2K, _⟩ := hrep.root_bounds u₂ hu₂
    have hidx_lt := rootPool_dirIdx_lt hu₂ (Nat.succ_pos _) (Nat.succ_pos _) (hord.trans h2K)
      (ht.trans_le ((rootPool_tUsed_le hrep).trans (Nat.le_add_right _ 2)))
    rw [hdir _ hidx_lt.rtail, hd1, hdir _ hidx_lt.tor, hdir _ hidx_lt.too]
    refine ⟨ht, htr, hto, ?_⟩
    have hs' := hslot_eq u₂ (readDirField e mem (dirSlabCntIdx u₂) * e.slabSize + ord)
      hu₂ (by omega)
    dsimp only [poolSlotOf] at hs'
    rwa [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left] at hs'

/-- `Memory.FramedTriple` specification for `poolWriteValGenProg`. -/
theorem poolWriteVal_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {u₁ idx newVal : ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e)
    (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hidx : idx < counts u₁) (hval : newVal < V) :
    Memory.FramedTriple w s (poolWriteValGenProg (e, (u₁, (idx, newVal)))) 8
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      RootPoolRep V e counts
        (Function.update vals u₁ (Function.update (vals u₁) idx newVal)) t.mem ∧
      (∀ off width,
        (off + width ≤ e.valPoolBitOff ∨ e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have hps := poolSlotOf_spec hrep hu hidx
  dsimp only [poolWriteValGenProg]
  rw [show (8 : ℕ) = 4 + 4 from rfl]
  refine ((poolLocateSlot_framedTriple hv hfr hrep hu hidx).mono le_rfl
    fun p t₁ ⟨hp, ht₁⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [ht₁, hp]
  exact (writePoolSlot_framedTriple hv hwf hfr hps.1 hval).mono le_rfl
    fun _ t₂ ⟨hfr2, hself, hother, hdir, hdis⟩ =>
    ⟨hfr2, rootPoolRep_update_poolSlot hv.hslab hrep hu hidx hval hdir hself hother, hdis⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `poolWriteValGenProg`. -/
theorem realizes_poolWriteValGen :
    Realizes .exact poolWriteValGenProg WordEncoding.encode WordEncoding.encode
      PoolWriteValPre (fun _ _ => 0) := by
  realize [realizes_poolLocateSlotGen, realizes_writePoolSlotGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, ⟨idx, newVal⟩⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hrep, hu, hidx, hval⟩ := h
    have hps := poolSlotOf_spec hrep hu hidx
    try rw [clientState_poolLocateSlotGenProg, clientResult_poolLocateSlotGenProg hv.hslab]
    first
    | exact ⟨totalBits, V, counts, vals, hv, hfr, hrep, hu, hidx⟩
    | exact ⟨totalBits, V, hv, hfr, hps.1, hval⟩

/-! ## Section 4: Non-vacuity witness -/

private def samplePoolEnv : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 88, numRoots := 1,
    tableCap1 := 2, poolCap := 2, slabSize := 1, ptrBits := 4, valBits := 4 }

private def sampleMem0 (a : ℕ) : ℕ :=
  if a = 0 then 16 else if a = 1 then 5 <<< 28 else if a = 4 then 77 else 0

private example :
    ∃ (e : RootPoolEnv) (s0 : Memory.State),
      PoolWriteValPre 64 (e, (0, (0, 9))) s0 ∧ Memory.WellFormed 64 s0 ∧
        ((Memory.spec 64).clientState s0 (poolWriteValGenProg (e, (0, (0, 9))))).mem ≠ s0.mem ∧
        ((Memory.spec 64).clientState s0 (poolWriteValGenProg (e, (0, (0, 9))))).mem 4 = 77 ∧
        (Memory.spec 64).clientResult
          ((Memory.spec 64).clientState s0 (poolWriteValGenProg (e, (0, (0, 9)))))
          (poolReadValGenProg (e, (0, 0))) = 9 := by
  let s0 : Memory.State := { mem := sampleMem0, frontier := 5 }
  have hwf0 : Memory.WellFormed 64 s0 := ⟨by decide, fun a => by
    dsimp only [s0, sampleMem0]
    split_ifs <;> decide⟩
  have hv0 : RootPoolEnvValid 64 96 16 samplePoolEnv :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  have hd0 : readDirField samplePoolEnv sampleMem0 dirSUsedIdx = 0 := by decide
  have hd1 : readDirField samplePoolEnv sampleMem0 dirTUsedIdx = 1 := by decide
  have hd2 : readDirField samplePoolEnv sampleMem0 (dirSlabCntIdx 0) = 0 := by decide
  have hdt0 : readDirField samplePoolEnv sampleMem0 (dirRootTailPosIdx samplePoolEnv 0 0) = 0 :=
    by decide
  have htor0 : readDirField samplePoolEnv sampleMem0 (dirTailOwnerRootIdx samplePoolEnv 0) = 0 :=
    by decide
  have htoo0 : readDirField samplePoolEnv sampleMem0 (dirTailOwnerOrdIdx samplePoolEnv 0) = 0 :=
    by decide
  have hvp1 : readPoolSlot samplePoolEnv sampleMem0 1 = 5 := by decide
  let cnt0 : ℕ → ℕ := fun u => if u = 0 then 1 else 0
  let vals0 : ℕ → ℕ → ℕ := fun _ _ => 5
  have hrep0 : RootPoolRep 16 samplePoolEnv cnt0 vals0 sampleMem0 :=
    { sum_le := by decide
      st_eq := by
        rw [hd0, hd1]
        dsimp only [cnt0, samplePoolEnv]
        decide
      root_bounds := fun u hu => by
        obtain rfl : u = 0 := Nat.lt_one_iff.mp hu
        rw [hd2]
        exact ⟨by decide, by decide, by decide, fun _ _ => by decide⟩
      slab_fwd := fun u hu j hj => by
        obtain rfl : u = 0 := Nat.lt_one_iff.mp hu
        rw [hd2] at hj
        omega
      slab_bwd := fun s hs => by
        rw [hd0] at hs
        omega
      tail_fwd := fun u hu ord hord => by
        obtain rfl : u = 0 := Nat.lt_one_iff.mp hu
        rw [hd2] at hord ⊢
        dsimp only [cnt0] at hord ⊢
        have hord0 : ord < 1 := by
          simp only [ite_true, samplePoolEnv] at hord
          exact hord
        obtain rfl : ord = 0 := Nat.lt_one_iff.mp hord0
        rw [hdt0, hd1, htor0, htoo0, show samplePoolEnv.poolCap - 1 - 0 = 1 from rfl, hvp1]
        exact ⟨by decide, rfl, rfl, rfl⟩
      tail_bwd := fun t ht => by
        rw [hd1] at ht
        obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
        dsimp only
        rw [htor0, htoo0, hd2, hdt0]
        exact ⟨by decide, by decide, rfl⟩ }
  have hfr0 : samplePoolEnv.streamBase + packedWords 96 1 64 ≤ s0.frontier := by decide
  have hft := poolWriteVal_framedTriple (w := 64) (totalBits := 96) (V := 16)
    (e := samplePoolEnv) (counts := cnt0) (vals := vals0) (u₁ := 0) (idx := 0) (newVal := 9)
    hv0 hwf0 hfr0 hrep0 (by decide) (by decide) (by decide)
  obtain ⟨hfr1, hrep1, _⟩ := hft.post
  have hfr_le : samplePoolEnv.streamBase + packedWords 96 1 64 ≤
      ((Memory.spec 64).clientState s0
        (poolWriteValGenProg (samplePoolEnv, (0, (0, 9))))).frontier :=
    hfr1 ▸ hfr0
  have hrd := poolReadVal_framedTriple (w := 64) (totalBits := 96) (V := 16)
    (e := samplePoolEnv) (counts := cnt0)
    (vals := Function.update vals0 0 (Function.update (vals0 0) 0 9)) (u₁ := 0) (idx := 0)
    hv0 hfr_le hrep1 (by decide) (by decide)
  have h9 : (Memory.spec 64).clientResult
      ((Memory.spec 64).clientState s0 (poolWriteValGenProg (samplePoolEnv, (0, (0, 9)))))
      (poolReadValGenProg (samplePoolEnv, (0, 0))) = 9 :=
    hrd.post.1.trans (by rw [Function.update_self, Function.update_self])
  refine ⟨samplePoolEnv, s0, ⟨96, 16, cnt0, vals0, hv0, hfr0, hrep0, by decide,
    by decide, by decide⟩, hwf0, fun hm => ?_,
    (Memory.FramedTriple.mem_eq_of_frontier_eq hft hfr1 4 (by decide)).trans (by decide), h9⟩
  have hr0 := poolReadVal_framedTriple (w := 64) (totalBits := 96) (V := 16)
    (e := samplePoolEnv) (counts := cnt0) (vals := vals0) (u₁ := 0) (idx := 0)
    hv0 hfr0 hrep0 (by decide) (by decide)
  rw [Memory.State.ext hm hfr1] at h9
  exact absurd (h9.symm.trans hr0.post.1) (by decide)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end
