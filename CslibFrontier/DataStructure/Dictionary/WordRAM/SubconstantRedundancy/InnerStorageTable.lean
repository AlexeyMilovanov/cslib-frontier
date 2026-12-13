/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpSwarBTree
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.StorageNode
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Bitstream-Backed SWAR Inner Storage Tables on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.2 and 5.6,
`arXiv:2310.20536v1`). Compiles the inner-node `StorageTable` (`2 ≤ ℓ < depth`, metadata-payload
separation) into parameter-free `Memory.Prog` subroutines (`innerLocateGenProg`,
`innerQueryGenProg`, `innerOverwriteGenProg`, `innerReplaceGenProg`, `innerClearMetaGenProg`,
`innerWriteSlotGenProg`) backed by `InnerStorageWait.swarFindEqGenProg`, `SuccinctWhpSwarProg`, and
`Bitstream`, with `Memory.FramedTriple` (`cost ≤ 16`) and `Realizes .exact` certificates.

## Main definitions

* `InnerTableEnv`, `encInnerTableEnv`, `innerMetaBits`, `innerSlotBits`, `innerPayloadBits`:
  `8`-word environment and bitstream slice dimensions for inner storage tables.
* `InnerTableMetaRep`, `InnerTableRep`: pure bitstream representation invariants for
  `StorageTableMeta` and `StorageTable`.
* `InnerWriteSlotArgs`, `encInnerWriteSlotArgs`, `InnerReplaceArgs`, `encInnerReplaceArgs`:
  `4`-word argument records for slot-write and key-replacement subroutines.
* `innerLocateGenProg`, `innerQueryGenProg`, `innerOverwriteGenProg`, `innerReplaceGenProg`,
  `innerClearMetaGenProg`, `innerWriteSlotGenProg`: parameter-free `O(1)` inner-table operations.
* `InnerLocatePre`, `InnerQueryPre`, `InnerWriteSlotPre`, `InnerReplacePre`,
  `InnerClearMetaPre`: Word-RAM realization safety preconditions (`InnerQueryPre` is shared by
  `innerQueryGenProg` and `innerOverwriteGenProg`).

## Main results

* `InnerTableMetaRep.congr`, `InnerTableRep.congr`: bitstream slice congruences.
* `InnerTableMetaRep.swarFindEqPre`, `swarFindEq_inner_eq_some`, `swarFindEq_inner_iff_mem_dom`,
  `swarFindEq_inner_eq_zero_iff`: `O(1)` SWAR lane-lookup bridge over `InnerTableMetaRep`
  matching `StorageTableMeta.locateSlot` and `k ∈ tm.dom`.
* `innerLocate_framedTriple`, `innerQuery_framedTriple`, `innerOverwrite_framedTriple`,
  `innerReplace_framedTriple`, `innerClearMeta_framedTriple`, `innerWriteSlot_framedTriple`:
  `Memory.FramedTriple` correctness, frontier preservation, and disjoint-bitstream framing.
* `realizes_innerLocateGen`, `realizes_innerQueryGen`, `realizes_innerOverwriteGen`,
  `realizes_innerReplaceGen`, `realizes_innerClearMetaGen`, `realizes_innerWriteSlotGen`:
  uniform parameter-free `Realizes .exact` certificates.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait

/-! ## Section 1: Environment, offsets, and representation invariants -/

/-- Runtime environment for an inner node's separated `StorageTableMeta` word and `(quot, val)`
payload slots (`2 ≤ ℓ < depth`, Section 5.6). -/
structure InnerTableEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Bit offset of the single-word SWAR `metaWord` (`cap * (idBits + 4)` bits). -/
  metaBitOff : ℕ
  /-- Bit offset of the `cap`-slot `(quot, val)` payload array. -/
  payloadBitOff : ℕ
  /-- Slot capacity `m = P.tableCap ℓ`. -/
  cap : ℕ
  /-- Active-ID bit width `I = P.idBits ℓ`. -/
  idBits : ℕ
  /-- Quotient bit width `Nat.clog 2 (P.quotUniv ℓ)`. -/
  quotBits : ℕ
  /-- Value bit width `Nat.clog 2 P.valBound` (`0` when `V = 1`). -/
  valBits : ℕ
  deriving DecidableEq

/-- Faithful `8`-word encoding of `InnerTableEnv`. -/
word_enc_structure encInnerTableEnv : InnerTableEnv where
  w : wordWords, streamBase : wordWords, metaBitOff : wordWords, payloadBitOff : wordWords,
  cap : wordWords, idBits : wordWords, quotBits : wordWords, valBits : wordWords

instance : WordEncoding InnerTableEnv := ⟨8, encInnerTableEnv⟩

/-- Bit width `cap * (idBits + 4)` of the SWAR `metaWord`. -/
@[expose] def innerMetaBits (e : InnerTableEnv) : ℕ :=
  e.cap * (e.idBits + 4)

/-- Bit width `quotBits + valBits` of one payload slot. -/
@[expose] def innerSlotBits (e : InnerTableEnv) : ℕ :=
  e.quotBits + e.valBits

/-- Total bit width `cap * (quotBits + valBits)` of the payload array. -/
@[expose] def innerPayloadBits (e : InnerTableEnv) : ℕ :=
  e.cap * innerSlotBits e

attribute [local wram_arith] innerMetaBits innerSlotBits innerPayloadBits

/-- Pure representation invariant for `StorageTableMeta` stored as a single SWAR word `metaWord`
at `e.metaBitOff` (`0` for `none`, `k.val + 1` for `some k`). -/
structure InnerTableMetaRep (e : InnerTableEnv)
    (tm : StorageTableMeta e.idBits e.cap) (mem : ℕ → ℕ) : Prop where
  /-- Table capacity fits inside `2 ^ (idBits + 4)` SWAR lane indices. -/
  cap_le_pow : e.cap ≤ 2 ^ (e.idBits + 4)
  /-- Single-lane bit width `idBits + 4` fits in one machine word. -/
  id_le_w : e.idBits + 4 ≤ e.w
  /-- Double `metaWord` capacity fits in one machine word (`2 * cap * (idBits + 4) ≤ w`). -/
  two_cap_le_w : 2 * e.cap * (e.idBits + 4) ≤ e.w
  /-- Each lane `i` encodes `tm.slots i` as `0` (`none`) or `k.val + 1` (`some k`). -/
  lane_eq : ∀ i : Fin e.cap,
    laneGet (e.idBits + 4)
      (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem) i.val =
      (tm.slots i).elim 0 (fun k => k.val + 1)

/-- Pure representation invariant for a complete inner `StorageTable` (`metaWord` at `e.metaBitOff`
plus `(quot, val)` slots at `e.payloadBitOff`). -/
structure InnerTableRep (e : InnerTableEnv) (Q V : ℕ)
    (tbl : StorageTable e.idBits e.cap Q V) (mem : ℕ → ℕ) : Prop where
  /-- Representation of the separated slot-metadata word. -/
  metaRep : InnerTableMetaRep e tbl.tableMeta mem
  /-- Quotient bound fits in `quotBits`. -/
  quot_lt_pow : Q ≤ 2 ^ e.quotBits
  /-- Value bound fits in `valBits`. -/
  val_lt_pow : V ≤ 2 ^ e.valBits
  /-- Quotient field fits in one machine word. -/
  quotBits_le_w : e.quotBits ≤ e.w
  /-- Value field fits in one machine word. -/
  valBits_le_w : e.valBits ≤ e.w
  /-- Metadata and payload bit slices are disjoint. -/
  disjoint_meta_payload :
    e.metaBitOff + innerMetaBits e ≤ e.payloadBitOff ∨
      e.payloadBitOff + innerPayloadBits e ≤ e.metaBitOff
  /-- Active slot `i` stores `(tbl.payload i).1` in its `quotBits` slice. -/
  quot_eq : ∀ i : Fin e.cap, (tbl.tableMeta.slots i).isSome →
    readBitsAt e.streamBase (e.payloadBitOff + i.val * innerSlotBits e) e.quotBits e.w mem =
      (tbl.payload i).1.val
  /-- Active slot `i` stores `(tbl.payload i).2` in its `valBits` slice. -/
  val_eq : ∀ i : Fin e.cap, (tbl.tableMeta.slots i).isSome →
    readBitsAt e.streamBase (e.payloadBitOff + i.val * innerSlotBits e + e.quotBits)
      e.valBits e.w mem = (tbl.payload i).2.val

/-- Bitstream slice congruence for `InnerTableMetaRep`, transferring representation across any
environments `e₀`, `e₁` with `e₀.w ≤ e₁.w` and equal `idBits` and `cap` whose `innerMetaBits`
slices agree. -/
theorem InnerTableMetaRep.congr {e₀ e₁ : InnerTableEnv}
    {tm : StorageTableMeta e₀.idBits e₀.cap} {mem₀ mem₁ : ℕ → ℕ}
    (hw : e₀.w ≤ e₁.w) (hid : e₁.idBits = e₀.idBits) (hcap : e₁.cap = e₀.cap)
    (h : InnerTableMetaRep e₀ tm mem₀)
    (hm : readBitsAt e₁.streamBase e₁.metaBitOff (innerMetaBits e₁) e₁.w mem₁ =
      readBitsAt e₀.streamBase e₀.metaBitOff (innerMetaBits e₀) e₀.w mem₀) :
    InnerTableMetaRep e₁ (hcap ▸ hid ▸ tm) mem₁ where
  cap_le_pow := hcap ▸ hid ▸ h.cap_le_pow
  id_le_w := (hid ▸ h.id_le_w).trans hw
  two_cap_le_w := (hcap ▸ hid ▸ h.two_cap_le_w).trans hw
  lane_eq i := by
    rcases e₀ with ⟨w₀, sb₀, mOff₀, pOff₀, cap₀, id₀, q₀, v₀⟩
    rcases e₁ with ⟨w₁, sb₁, mOff₁, pOff₁, cap₁, id₁, q₁, v₁⟩
    dsimp only at hw hid hcap hm ⊢
    subst hid hcap
    exact hm ▸ h.lane_eq i

/-- Bitstream slice congruence for `InnerTableRep`. -/
theorem InnerTableRep.congr {e : InnerTableEnv} {Q V : ℕ}
    {tbl : StorageTable e.idBits e.cap Q V} {mem mem' : ℕ → ℕ}
    (h : InnerTableRep e Q V tbl mem)
    (hm : readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem' =
      readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem)
    (hp : ∀ off width, e.payloadBitOff ≤ off → off + width ≤ e.payloadBitOff + innerPayloadBits e →
      readBitsAt e.streamBase off width e.w mem' =
        readBitsAt e.streamBase off width e.w mem) :
    InnerTableRep e Q V tbl mem' where
  metaRep := h.metaRep.congr le_rfl rfl rfl hm
  quot_lt_pow := h.quot_lt_pow
  val_lt_pow := h.val_lt_pow
  quotBits_le_w := h.quotBits_le_w
  valBits_le_w := h.valBits_le_w
  disjoint_meta_payload := h.disjoint_meta_payload
  quot_eq i hi := by
    rw [hp (e.payloadBitOff + i.val * innerSlotBits e) e.quotBits (Nat.le_add_right _ _)
      (by stride_omega)]
    exact h.quot_eq i hi
  val_eq i hi := by
    rw [hp (e.payloadBitOff + i.val * innerSlotBits e + e.quotBits) e.valBits
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (by stride_omega)]
    exact h.val_eq i hi

private theorem InnerTableMetaRep.w_pos {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ} (hm : InnerTableMetaRep e tm mem) :
    0 < e.w :=
  lt_of_lt_of_le (Nat.add_pos_right _ (by decide)) hm.id_le_w

private theorem InnerTableMetaRep.metaBits_lt_w {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ} (hm : InnerTableMetaRep e tm mem) :
    e.cap * (e.idBits + 4) < e.w := by
  by_cases hcap : e.cap = 0
  · rw [hcap, Nat.zero_mul]
    exact hm.w_pos
  · have hpos : 0 < e.cap * (e.idBits + 4) :=
      Nat.mul_pos (Nat.pos_of_ne_zero hcap) (Nat.succ_pos _)
    have h2 := hm.two_cap_le_w
    rw [Nat.mul_assoc] at h2
    omega

private theorem inner_meta_lanes_lt {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ}
    (hm : InnerTableMetaRep e tm mem) :
    ∀ j < e.cap,
      laneGet (e.idBits + 4)
        (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem) j <
        2 ^ (e.idBits + 2) := fun j hj => by
  rw [hm.lane_eq ⟨j, hj⟩]
  have hpow : 4 * 2 ^ e.idBits = 2 ^ (e.idBits + 2) := by
    rw [Nat.pow_add]
    omega
  rcases tm.slots ⟨j, hj⟩ with _ | k
  · exact Nat.two_pow_pos _
  · dsimp only [Option.elim]
    have := k.isLt
    omega

private theorem inner_meta_lanes_uniq {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ}
    (hm : InnerTableMetaRep e tm mem) (k : Fin (2 ^ e.idBits)) :
    ∀ i < e.cap, ∀ j < e.cap,
      laneGet (e.idBits + 4)
        (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem) i = k.val + 1 →
      laneGet (e.idBits + 4)
        (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem) j = k.val + 1 →
      i = j := by
  intro i hi j hj hli hlj
  rw [hm.lane_eq ⟨i, hi⟩] at hli
  rw [hm.lane_eq ⟨j, hj⟩] at hlj
  rcases hsi : tm.slots ⟨i, hi⟩ with _ | ki
  · rw [hsi] at hli
    dsimp only [Option.elim] at hli
    omega
  · rw [hsi] at hli
    dsimp only [Option.elim] at hli
    rcases hsj : tm.slots ⟨j, hj⟩ with _ | kj
    · rw [hsj] at hlj
      dsimp only [Option.elim] at hlj
      omega
    · rw [hsj] at hlj
      dsimp only [Option.elim] at hlj
      have hki : ki = k := Fin.ext (by omega)
      have hkj : kj = k := Fin.ext (by omega)
      exact congrArg Fin.val (tm.inj_slots ⟨i, hi⟩ ⟨j, hj⟩ k (hki ▸ hsi) (hkj ▸ hsj))

/-- Derive `SwarFindEqPre` directly from `InnerTableMetaRep` for `O(1)` (`cost = 0`) inner
membership lookup via `swarFindEqGenProg`. -/
theorem InnerTableMetaRep.swarFindEqPre {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {s : Memory.State} (hm : InnerTableMetaRep e tm s.mem)
    (k : Fin (2 ^ e.idBits)) :
    SwarFindEqPre e.w
      ⟨e.idBits + 2, e.cap, k.val + 1,
        readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w s.mem⟩ s := by
  have hk_lt : k.val + 1 < 2 ^ (e.idBits + 2) := by
    have hk := k.isLt
    rw [Nat.pow_add]
    omega
  exact ⟨hm.two_cap_le_w, hk_lt, readBitsAt_lt _ _ _ _ _, inner_meta_lanes_lt hm⟩

/-- Exact correspondence between `swarFindEq` over `InnerTableMetaRep` and
`StorageTableMeta.locateSlot`. -/
theorem swarFindEq_inner_eq_some {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ}
    (hm : InnerTableMetaRep e tm mem) (k : Fin (2 ^ e.idBits)) :
    swarFindEq (e.idBits + 2) e.cap (k.val + 1)
        (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem) =
      match tm.locateSlot k with
      | none => (0, 0)
      | some i => (1, i.val) := by
  have hk_lt : k.val + 1 < 2 ^ (e.idBits + 2) := by
    have hk := k.isLt
    rw [Nat.pow_add]
    omega
  have hfe := swarFindEq_spec
    (by
      rw [Nat.add_assoc]
      exact hm.cap_le_pow) hk_lt
    (readBitsAt_lt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem)
    (inner_meta_lanes_lt hm) (inner_meta_lanes_uniq hm k)
  cases hloc : tm.locateSlot k with
  | none =>
    refine hfe.2 fun j hj hlane => ?_
    rw [hm.lane_eq ⟨j, hj⟩] at hlane
    rcases hsj : tm.slots ⟨j, hj⟩ with _ | kj
    · rw [hsj] at hlane
      dsimp only [Option.elim] at hlane
      omega
    · rw [hsj] at hlane
      dsimp only [Option.elim] at hlane
      have hkj : kj = k := Fin.ext (by omega)
      have hsome := (tm.locateSlot_eq_some_iff k ⟨j, hj⟩).mpr (hkj ▸ hsj)
      rw [hloc] at hsome
      cases hsome
  | some i₀ =>
    refine hfe.1 i₀.val i₀.isLt ?_
    rw [hm.lane_eq i₀, (tm.locateSlot_eq_some_iff k i₀).mp hloc]
    rfl

/-- Exact SWAR membership iff: `(swarFindEq ...).1 = 1 ↔ k ∈ tm.dom`. -/
theorem swarFindEq_inner_iff_mem_dom {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ}
    (hm : InnerTableMetaRep e tm mem) (k : Fin (2 ^ e.idBits)) :
    (swarFindEq (e.idBits + 2) e.cap (k.val + 1)
      (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem)).1 = 1 ↔
      k ∈ tm.dom := by
  rw [swarFindEq_inner_eq_some hm k, ← tm.isSome_locateSlot_iff k]
  cases tm.locateSlot k <;> simp only [Option.isSome_none, Option.isSome_some, zero_ne_one,
    Bool.false_eq_true]

/-- Exact SWAR non-membership iff: `(swarFindEq ...).1 = 0 ↔ k ∉ tm.dom`. -/
theorem swarFindEq_inner_eq_zero_iff {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ}
    (hm : InnerTableMetaRep e tm mem) (k : Fin (2 ^ e.idBits)) :
    (swarFindEq (e.idBits + 2) e.cap (k.val + 1)
      (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem)).1 = 0 ↔
      k ∉ tm.dom := by
  rw [swarFindEq_inner_eq_some hm k, ← tm.isSome_locateSlot_iff k]
  cases tm.locateSlot k <;> simp only [Option.isSome_none, Option.isSome_some, one_ne_zero,
    Bool.false_eq_true, not_false_eq_true, not_true_eq_false]

private theorem inner_locate_bounds {w totalBits k : ℕ} {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {s : Memory.State}
    (hew : e.w = w) (hm : InnerTableMetaRep e tm s.mem) (hk : k < 2 ^ e.idBits)
    (hmbd : e.metaBitOff < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    e.idBits + 4 ≤ w ∧
    BitAccessPre w ⟨e.streamBase, e.metaBitOff, e.cap * (e.idBits + 4), e.w⟩ s ∧
    SwarFindEqPre w ⟨e.idBits + 2, e.cap, k + 1,
      readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w s.mem⟩ s ∧
    Fits w (e.cap * (e.idBits + 4)) ∧ Fits w (e.idBits + 2) ∧ Fits w (k + 1) := by
  subst hew
  have hw_pos : 0 < e.w := hm.w_pos
  have hib4_w : e.idBits + 4 ≤ e.w := hm.id_le_w
  have hm_lt_w : e.cap * (e.idBits + 4) < e.w := hm.metaBits_lt_w
  have hk_lt2 : k + 1 < 2 ^ (e.idBits + 2) := by
    rw [Nat.pow_add]
    omega
  have hm_fit : Fits e.w (e.cap * (e.idBits + 4)) := hm_lt_w.trans Nat.lt_two_pow_self
  have hib2_lt : e.idBits + 2 < e.w := by omega
  have hid2_fit : Fits e.w (e.idBits + 2) := hib2_lt.trans Nat.lt_two_pow_self
  have hk1_fit : Fits e.w (k + 1) :=
    hk_lt2.trans_le (Nat.pow_le_pow_right Nat.two_pos hib2_lt.le)
  exact ⟨hib4_w, ⟨totalBits, rfl, hw_pos, hm_lt_w.le, hmbd, hfr⟩,
    hm.swarFindEqPre ⟨k, hk⟩, hm_fit, hid2_fit, hk1_fit⟩

/-! ## Section 2: Inner `StorageTable` programs and `FramedTriple` / `Realizes` certificates -/

/-- Parameter-free `Memory.Prog` metadata-only slot locator `(e, k) ↦ (found, slotIdx)`
(`StorageTableMeta.locateSlot`). -/
def innerLocateGenProg : (InnerTableEnv × ℕ) → Memory.Prog (ℕ × ℕ)
  | (e, k) => do
    let metaWord ← readBitsAtGenProg ⟨e.streamBase, e.metaBitOff, e.cap * (e.idBits + 4), e.w⟩
    swarFindEqGenProg ⟨e.idBits + 2, e.cap, k + 1, metaWord⟩

/-- Safety precondition for `innerLocateGenProg`. -/
@[expose] def InnerLocatePre (w : ℕ) : (InnerTableEnv × ℕ) → Memory.State → Prop
  | (e, k), s =>
    ∃ (totalBits : ℕ) (tm : StorageTableMeta e.idBits e.cap),
      e.w = w ∧ k < 2 ^ e.idBits ∧ InnerTableMetaRep e tm s.mem ∧
      e.metaBitOff < totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `innerLocateGenProg`, proving cost `≤ 2`, read-only
frame (`∅`), and exact agreement with `StorageTableMeta.locateSlot`. -/
theorem innerLocate_framedTriple {w totalBits : ℕ} {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {s : Memory.State}
    (hew : e.w = w) (hm : InnerTableMetaRep e tm s.mem)
    (hmbd : e.metaBitOff < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (k : Fin (2 ^ e.idBits)) :
    Memory.FramedTriple w s (innerLocateGenProg (e, k.val)) 2 ∅ fun out t =>
      t = s ∧ match tm.locateSlot k with | none => out = (0, 0) | some i => out = (1, i.val) := by
  subst hew
  dsimp only [innerLocateGenProg]
  change Memory.FramedTriple e.w s _ (2 + 0) ∅ _
  refine readBitsAtGenProg_framedTriple_bind hm.w_pos e.streamBase e.metaBitOff
    (innerMetaBits e) hmbd hfr ?_
  rw [swarFindEqGenProg_eq_pure]
  refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
  rw [swarFindEq_inner_eq_some hm k]
  cases tm.locateSlot k <;> rfl

/-- Uniform parameter-free `Realizes .exact` certificate for `innerLocateGenProg`. -/
theorem realizes_innerLocateGen :
    Realizes .exact innerLocateGenProg
      (WordEncoding.encode (α := InnerTableEnv × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ)) InnerLocatePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizesBounded_swarFindEqGen.toRealizes]
  all_goals
    rcases d with ⟨e, k⟩
    dsimp only at *
    obtain ⟨totalBits, tm, rfl, hk, hm, hmbd, hfr⟩ := h
    obtain ⟨hib4_w, hba, hswar, hm_fit, hid2_fit, hk1_fit⟩ :=
      inner_locate_bounds rfl hm hk hmbd hfr
    try rw [clientResult_readBitsAtGenProg] at *
    try rw [clientState_readBitsAtGenProg] at *
    first
    | exact hba | exact hswar | exact hm_fit | exact hid2_fit
    | exact hk1_fit | exact hib4_w.trans_lt Nat.lt_two_pow_self

/-- Parameter-free `Memory.Prog` key-lookup `(e, k) ↦ (found, (q, v))` (`StorageTable.query`). -/
def innerQueryGenProg : (InnerTableEnv × ℕ) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (e, k) => do
    let res ← innerLocateGenProg (e, k)
    if res.1 = 0 then pure (0, (0, 0))
    else
      let slotOff := e.payloadBitOff + res.2 * (e.quotBits + e.valBits)
      let q ← readBitsAtGenProg ⟨e.streamBase, slotOff, e.quotBits, e.w⟩
      let v ← readBitsAtGenProg ⟨e.streamBase, slotOff + e.quotBits, e.valBits, e.w⟩
      pure (1, (q, v))

/-- Safety precondition for `innerQueryGenProg`. -/
@[expose] def InnerQueryPre (w : ℕ) : (InnerTableEnv × ℕ) → Memory.State → Prop
  | (e, k), s =>
    ∃ (totalBits : ℕ) (tm : StorageTableMeta e.idBits e.cap),
      e.w = w ∧ k < 2 ^ e.idBits ∧ InnerTableMetaRep e tm s.mem ∧
      e.quotBits ≤ w ∧ e.valBits ≤ w ∧
      e.metaBitOff < totalBits ∧
      e.payloadBitOff + innerPayloadBits e < totalBits ∧
      Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem inner_locate_exec_state_res {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {s : Memory.State}
    (hm : InnerTableMetaRep e tm s.mem) (k : Fin (2 ^ e.idBits)) :
    (Memory.spec 0).clientState s (innerLocateGenProg (e, k.val)) = s ∧
    (Memory.spec 0).clientResult s (innerLocateGenProg (e, k.val)) =
      match tm.locateSlot k with | none => (0, 0) | some i => (1, i.val) := by
  dsimp only [innerLocateGenProg]
  rw [(Memory.spec 0).clientState_bind, clientState_readBitsAtGenProg,
    clientState_swarFindEqGenProg, (Memory.spec 0).clientResult_bind,
    clientResult_readBitsAtGenProg, clientResult_swarFindEqGenProg]
  exact ⟨rfl, swarFindEq_inner_eq_some hm k⟩

private theorem inner_locate_realize_aux {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {s : Memory.State}
    (hm : InnerTableMetaRep e tm s.mem) {k : ℕ} (hk : k < 2 ^ e.idBits)
    (hc : ¬((Memory.spec 0).clientResult s (innerLocateGenProg (e, k))).1 = 0) :
    ∃ i₀ : Fin e.cap,
      (Memory.spec 0).clientResult s (innerLocateGenProg (e, k)) = (1, i₀.val) := by
  rw [(inner_locate_exec_state_res hm ⟨k, hk⟩).2] at hc ⊢
  cases hloc : tm.locateSlot ⟨k, hk⟩ with
  | none =>
    rw [hloc] at hc
    exact absurd rfl hc
  | some i₀ => exact ⟨i₀, rfl⟩

private theorem inner_slot_bounds {w totalBits slotIdx : ℕ} {e : InnerTableEnv}
    (hs_lt : slotIdx < e.cap) (hpbd : e.payloadBitOff + innerPayloadBits e < totalBits)
    (hfit_tb : Fits w totalBits) :
    let slotOff := e.payloadBitOff + slotIdx * (e.quotBits + e.valBits)
    slotOff < totalBits ∧ slotOff + e.quotBits < totalBits ∧
    Fits w slotOff ∧ Fits w (slotOff + e.quotBits) ∧ Fits w (e.quotBits + e.valBits) := by
  intro slotOff
  have h1 : slotOff < totalBits := by stride_omega
  have h2 : slotOff + e.quotBits < totalBits := by stride_omega
  have h3 : e.quotBits + e.valBits < totalBits := by stride_omega
  exact ⟨h1, h2, h1.trans hfit_tb, h2.trans hfit_tb, h3.trans hfit_tb⟩

/-- `Memory.FramedTriple` specification for `innerQueryGenProg`, proving cost `≤ 6`, read-only
frame (`∅`), and exact agreement with `StorageTable.query`. -/
theorem innerQuery_framedTriple {w totalBits Q V : ℕ} {e : InnerTableEnv}
    {tbl : StorageTable e.idBits e.cap Q V} {s : Memory.State}
    (hew : e.w = w) (hrep : InnerTableRep e Q V tbl s.mem)
    (hmbd : e.metaBitOff < totalBits)
    (hpbd : e.payloadBitOff + innerPayloadBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (k : Fin (2 ^ e.idBits)) :
    Memory.FramedTriple w s (innerQueryGenProg (e, k.val)) 6 ∅ fun out t =>
      t = s ∧ match tbl.query k with
        | none => out = (0, (0, 0))
        | some (q, v) => out = (1, (q.val, v.val)) := by
  subst hew
  have hw_pos : 0 < e.w := hrep.metaRep.w_pos
  dsimp only [innerQueryGenProg]
  change Memory.FramedTriple e.w s _ (2 + 4) ∅ _
  refine ((innerLocate_framedTriple rfl hrep.metaRep hmbd hfr k).mono le_rfl
    fun out t ⟨ht, hout⟩ => ?_).bind.frame_mono
    (Set.union_subset (Set.empty_subset _) (Set.empty_subset _))
  rw [ht]
  cases hloc : tbl.tableMeta.locateSlot k with
  | none =>
    rw [hloc] at hout
    rw [hout, ite_eq_left rfl]
    refine (Memory.FramedTriple.pure ⟨rfl, ?_⟩).mono (Nat.zero_le _) fun _ _ h => h
    rw [StorageTable.query_eq_map_payload, hloc, Option.map_none]
  | some i₀ =>
    rw [hloc] at hout
    rw [hout, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    change Memory.FramedTriple e.w s _ (2 + (2 + 0)) ∅ _
    refine readBitsAtGenProg_framedTriple_bind hw_pos e.streamBase
      (e.payloadBitOff + i₀.val * (e.quotBits + e.valBits)) e.quotBits (by stride_omega) hfr ?_
    refine readBitsAtGenProg_framedTriple_bind hw_pos e.streamBase
      (e.payloadBitOff + i₀.val * (e.quotBits + e.valBits) + e.quotBits) e.valBits
      (by stride_omega) hfr ?_
    have his : (tbl.tableMeta.slots i₀).isSome := by
      rw [(tbl.tableMeta.locateSlot_eq_some_iff k i₀).mp hloc]
      rfl
    refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
    have hq_eq := hrep.quot_eq i₀ his
    have hv_eq := hrep.val_eq i₀ his
    dsimp only [innerSlotBits] at hq_eq hv_eq
    rw [StorageTable.query_eq_map_payload, hloc, Option.map_some, hq_eq, hv_eq]

/-- Uniform parameter-free `Realizes .exact` certificate for `innerQueryGenProg`. -/
theorem realizes_innerQueryGen :
    Realizes .exact innerQueryGenProg
      (WordEncoding.encode (α := InnerTableEnv × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) InnerQueryPre (fun _ _ => 0) := by
  realize [realizes_innerLocateGen, realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨e, k⟩
    dsimp only at *
    obtain ⟨totalBits, tm, rfl, hk, hm, hq_w, hv_w, hmbd, hpbd, hfit_tb, hfr⟩ := h
    try rw [(inner_locate_exec_state_res hm ⟨k, hk⟩).1] at *
    first
    | exact ⟨totalBits, tm, rfl, hk, hm, hmbd, hfr⟩
    | (obtain ⟨i₀, hres_loc⟩ := inner_locate_realize_aux hm hk hc
       rw [hres_loc] at *
       obtain ⟨hsl1, hsl2, hsl1_fit, hsl2_fit, hsl_fit⟩ := inner_slot_bounds i₀.isLt hpbd hfit_tb
       try rw [clientState_readBitsAtGenProg] at *
       first
       | exact hsl1_fit | exact hsl2_fit | exact hsl_fit | exact Nat.one_lt_two_pow hm.w_pos.ne'
       | exact ⟨totalBits, rfl, hm.w_pos, hq_w, hsl1, hfr⟩
       | exact ⟨totalBits, rfl, hm.w_pos, hv_w, hsl2, hfr⟩)

/-- Parameter-free `Memory.Prog` in-place payload overwrite `(e, (k, (q, v))) ↦ ()`
(`StorageTable.overwrite`). -/
def innerOverwriteGenProg : (InnerTableEnv × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (e, (k, (q, v))) => do
    let res ← innerLocateGenProg (e, k)
    if res.1 = 0 then pure ()
    else
      let slotOff := e.payloadBitOff + res.2 * (e.quotBits + e.valBits)
      writeBitsAtGenProg (⟨e.streamBase, slotOff, e.quotBits, e.w⟩, q)
      writeBitsAtGenProg (⟨e.streamBase, slotOff + e.quotBits, e.valBits, e.w⟩, v)

private theorem inner_tableRep_payload_update {e : InnerTableEnv} {Q V : ℕ}
    {tbl tbl' : StorageTable e.idBits e.cap Q V} {mem mem' : ℕ → ℕ}
    (hrep : InnerTableRep e Q V tbl mem) (hm' : InnerTableMetaRep e tbl'.tableMeta mem')
    (i₀ : Fin e.cap) (q : Fin Q) (v : Fin V)
    (htbl_pay : tbl'.payload = Function.update tbl.payload i₀ (q, v))
    (hsame : ∀ j : Fin e.cap, j ≠ i₀ → (tbl'.tableMeta.slots j).isSome →
      (tbl.tableMeta.slots j).isSome)
    (hq : readBitsAt e.streamBase (e.payloadBitOff + i₀.val * innerSlotBits e) e.quotBits e.w
      mem' = q.val)
    (hv : readBitsAt e.streamBase (e.payloadBitOff + i₀.val * innerSlotBits e + e.quotBits)
      e.valBits e.w mem' = v.val)
    (hother : ∀ off width, e.payloadBitOff ≤ off →
      off + width ≤ e.payloadBitOff + innerPayloadBits e →
      (off + width ≤ e.payloadBitOff + i₀.val * innerSlotBits e ∨
        e.payloadBitOff + (i₀.val + 1) * innerSlotBits e ≤ off) →
      readBitsAt e.streamBase off width e.w mem' = readBitsAt e.streamBase off width e.w mem) :
    InnerTableRep e Q V tbl' mem' := by
  have hother_slot : ∀ (j : Fin e.cap), j ≠ i₀ → ∀ off width,
      e.payloadBitOff + j.val * innerSlotBits e ≤ off →
      off + width ≤ e.payloadBitOff + (j.val + 1) * innerSlotBits e →
      readBitsAt e.streamBase off width e.w mem' =
        readBitsAt e.streamBase off width e.w mem := by
    intro j hji off width hoff hwid
    have hne : j.val ≠ i₀.val := fun h => hji (Fin.ext h)
    rw [Nat.succ_mul] at hwid
    exact hother off width ((Nat.le_add_right _ _).trans hoff) (by stride_omega) (by stride_omega)
  refine
    { metaRep := hm'
      quot_lt_pow := hrep.quot_lt_pow
      val_lt_pow := hrep.val_lt_pow
      quotBits_le_w := hrep.quotBits_le_w
      valBits_le_w := hrep.valBits_le_w
      disjoint_meta_payload := hrep.disjoint_meta_payload
      quot_eq := fun j hj => by
        rw [htbl_pay]
        by_cases hji : j = i₀
        · subst hji
          rw [Function.update_self]
          exact hq
        · rw [Function.update_of_ne hji,
            hother_slot j hji _ e.quotBits le_rfl (by
              rw [Nat.succ_mul]
              stride_omega)]
          exact hrep.quot_eq j (hsame j hji hj)
      val_eq := fun j hj => by
        rw [htbl_pay]
        by_cases hji : j = i₀
        · subst hji
          rw [Function.update_self]
          exact hv
        · rw [Function.update_of_ne hji,
            hother_slot j hji _ e.valBits (Nat.le_add_right _ _) (by
              rw [Nat.succ_mul]
              stride_omega)]
          exact hrep.val_eq j (hsame j hji hj) }

private theorem writeSlotPayload_framedTriple {w totalBits slotIdx q v : ℕ} {e : InnerTableEnv}
    {s : Memory.State} (hew : e.w = w) (hw_pos : 0 < w) (hwf : Memory.WellFormed w s)
    (hs_lt : slotIdx < e.cap) (hq : q < 2 ^ e.quotBits) (hv : v < 2 ^ e.valBits)
    (hq_w : e.quotBits ≤ w) (hv_w : e.valBits ≤ w)
    (hpbd : e.payloadBitOff + innerPayloadBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (do
        let slotOff := e.payloadBitOff + slotIdx * (e.quotBits + e.valBits)
        writeBitsAtGenProg (⟨e.streamBase, slotOff, e.quotBits, e.w⟩, q)
        writeBitsAtGenProg (⟨e.streamBase, slotOff + e.quotBits, e.valBits, e.w⟩, v)) 8
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      readBitsAt e.streamBase (e.payloadBitOff + slotIdx * innerSlotBits e) e.quotBits w t.mem = q ∧
      readBitsAt e.streamBase (e.payloadBitOff + slotIdx * innerSlotBits e + e.quotBits)
        e.valBits w t.mem = v ∧
      (∀ off width,
        (off + width ≤ e.payloadBitOff + slotIdx * innerSlotBits e ∨
          e.payloadBitOff + (slotIdx + 1) * innerSlotBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  set slotOff := e.payloadBitOff + slotIdx * (e.quotBits + e.valBits)
  change Memory.FramedTriple e.w s _ (4 + 4) _ _
  refine ((writeBitsAtGenProg_framedTriple_unit (w := e.w) (endBit := totalBits)
    (bitPos := slotOff) (width := e.quotBits) (val := q) hq_w (by stride_omega) hwf
    hfr).mono le_rfl fun _ t₁ ⟨_, ht₁⟩ => ?_).bind.frame_mono
    (Set.union_subset Set.Subset.rfl Set.Subset.rfl)
  rw [ht₁]
  refine (writeBitsAtGenProg_framedTriple_unit (w := e.w) (endBit := totalBits)
    (bitPos := slotOff + e.quotBits) (width := e.valBits) (val := v) hv_w (by stride_omega)
    (hwf.writeBitsAt (base := e.streamBase) (bitPos := slotOff) hq_w q)
    hfr).mono le_rfl fun _ t₂ ⟨_, ht₂⟩ => ?_
  rw [ht₂]
  dsimp only at *
  have hq_rd : readBitsAt e.streamBase (e.payloadBitOff + slotIdx * innerSlotBits e) e.quotBits e.w
      (writeBitsAt e.streamBase (slotOff + e.quotBits) e.valBits e.w
        (writeBitsAt e.streamBase slotOff e.quotBits e.w s.mem q) v) = q := by
    dsimp only [innerSlotBits, slotOff]
    rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr (by omega)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ hq]
  have hout : ∀ off width,
      (off + width ≤ e.payloadBitOff + slotIdx * innerSlotBits e ∨
        e.payloadBitOff + (slotIdx + 1) * innerSlotBits e ≤ off) →
      readBitsAt e.streamBase off width e.w
        (writeBitsAt e.streamBase (slotOff + e.quotBits) e.valBits e.w
          (writeBitsAt e.streamBase slotOff e.quotBits e.w s.mem q) v) =
      readBitsAt e.streamBase off width e.w s.mem := fun off width hdis => by
    dsimp only [innerSlotBits, slotOff] at hdis ⊢
    rw [Nat.succ_mul] at hdis
    rw [readBitsAt_writeBitsAt_of_disjoint hw_pos
        (hdis.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
      readBitsAt_writeBitsAt_of_disjoint hw_pos (hdis.elim Or.inr (fun h => Or.inl (by omega)))]
  exact ⟨rfl, hq_rd, by
    dsimp only [innerSlotBits, slotOff]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hv, hout⟩

/-- `Memory.FramedTriple` specification for `innerOverwriteGenProg`, proving cost `≤ 10`,
frontier preservation, payload update `StorageTable.overwrite`, and preservation of all bitstream
slices disjoint from the payload array. -/
theorem innerOverwrite_framedTriple {w totalBits Q V : ℕ} {e : InnerTableEnv}
    {tbl : StorageTable e.idBits e.cap Q V} {s : Memory.State}
    (hew : e.w = w) (hwf : Memory.WellFormed w s) (hrep : InnerTableRep e Q V tbl s.mem)
    (hmbd : e.metaBitOff < totalBits)
    (hpbd : e.payloadBitOff + innerPayloadBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (k : Fin (2 ^ e.idBits)) (q : Fin Q) (v : Fin V) (hk : k ∈ tbl.tableMeta.dom) :
    Memory.FramedTriple w s (innerOverwriteGenProg (e, (k.val, (q.val, v.val)))) 10
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      InnerTableRep e Q V (tbl.overwrite k (q, v) hk) t.mem ∧
      (∀ off width,
        (off + width ≤ e.payloadBitOff ∨ e.payloadBitOff + innerPayloadBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  have hsome := (tbl.tableMeta.isSome_locateSlot_iff k).mpr hk
  let i₀ := (tbl.tableMeta.locateSlot k).get hsome
  have hloc : tbl.tableMeta.locateSlot k = some i₀ := (Option.some_get hsome).symm
  dsimp only [innerOverwriteGenProg]
  change Memory.FramedTriple e.w s _ (2 + 8) _ _
  refine ((innerLocate_framedTriple rfl hrep.metaRep hmbd hfr k).mono le_rfl
    fun out t ⟨ht, hout⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [hloc] at hout
  rw [ht, hout, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
  refine (writeSlotPayload_framedTriple rfl hrep.metaRep.w_pos hwf i₀.isLt
    (q.isLt.trans_le hrep.quot_lt_pow) (v.isLt.trans_le hrep.val_lt_pow) hrep.quotBits_le_w
    hrep.valBits_le_w hpbd hfr).mono le_rfl fun _ t ⟨hfr_t, hq_rd, hv_rd, hout_fn⟩ => ?_
  have hout_pay : ∀ off width,
      (off + width ≤ e.payloadBitOff ∨ e.payloadBitOff + innerPayloadBits e ≤ off) →
      readBitsAt e.streamBase off width e.w t.mem = readBitsAt e.streamBase off width e.w s.mem :=
    fun off width hdis => hout_fn off width (hdis.elim (fun h => Or.inl (by omega)) fun h =>
      Or.inr (by stride_omega))
  exact ⟨hfr_t, inner_tableRep_payload_update hrep
    ((StorageTable.tableMeta_overwrite tbl k (q, v) hk).symm ▸
      hrep.metaRep.congr le_rfl rfl rfl
        (hout_pay e.metaBitOff (innerMetaBits e) hrep.disjoint_meta_payload))
    i₀ q v (StorageTable.payload_overwrite tbl k (q, v) hk)
    (fun j _ h => (StorageTable.tableMeta_overwrite tbl k (q, v) hk) ▸ h)
    hq_rd hv_rd (fun _ _ _ _ h => hout_fn _ _ h), hout_pay⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `innerOverwriteGenProg`. -/
theorem realizes_innerOverwriteGen :
    Realizes .exact innerOverwriteGenProg
      (WordEncoding.encode (α := InnerTableEnv × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (e, (k, _)) s => InnerQueryPre w (e, k) s) (fun _ _ => 0) := by
  realize [realizes_innerLocateGen, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨e, ⟨k, ⟨q, v⟩⟩⟩
    dsimp only at *
    obtain ⟨totalBits, tm, rfl, hk, hm, hq_w, hv_w, hmbd, hpbd, hfit_tb, hfr⟩ := h
    try rw [(inner_locate_exec_state_res hm ⟨k, hk⟩).1] at *
    first
    | exact ⟨totalBits, tm, rfl, hk, hm, hmbd, hfr⟩
    | (obtain ⟨i₀, hres_loc⟩ := inner_locate_realize_aux hm hk hc
       rw [hres_loc] at *
       obtain ⟨hsl1, hsl2, hsl1_fit, hsl2_fit, hsl_fit⟩ := inner_slot_bounds i₀.isLt hpbd hfit_tb
       try rw [clientState_writeBitsAtGenProg] at *
       first
       | exact hsl1_fit | exact hsl2_fit | exact hsl_fit
       | exact ⟨totalBits, rfl, hm.w_pos, hq_w, hsl1, hfr⟩
       | exact ⟨totalBits, rfl, hm.w_pos, hv_w, hsl2, hfr⟩)

/-- Argument record `(slotIdx, k, q, v)` for `innerWriteSlotGenProg`. -/
structure InnerWriteSlotArgs where
  /-- Destination slot index (`slotIdx < e.cap`). -/
  slotIdx : ℕ
  /-- Active key (`k < 2 ^ e.idBits`). -/
  k : ℕ
  /-- Quotient payload (`q < 2 ^ e.quotBits`). -/
  q : ℕ
  /-- Value payload (`v < 2 ^ e.valBits`). -/
  v : ℕ
  deriving DecidableEq

/-- Faithful `4`-word encoding of `InnerWriteSlotArgs`. -/
word_enc_structure encInnerWriteSlotArgs : InnerWriteSlotArgs where
  slotIdx : wordWords, k : wordWords, q : wordWords, v : wordWords

instance : WordEncoding InnerWriteSlotArgs := ⟨4, encInnerWriteSlotArgs⟩

/-- Parameter-free `Memory.Prog` slot population `(e, a) ↦ ()`, updating
SWAR lane `a.slotIdx` in `metaWord` and writing `(a.q, a.v)` to payload slot `a.slotIdx`. -/
def innerWriteSlotGenProg : (InnerTableEnv × InnerWriteSlotArgs) → Memory.Prog Unit
  | (e, a) => do
    let metaWord ← readBitsAtGenProg ⟨e.streamBase, e.metaBitOff, e.cap * (e.idBits + 4), e.w⟩
    let metaWord' ← wordUpdateAtGenProg (((e.idBits + 4, a.slotIdx), a.k + 1), metaWord)
    writeBitsAtGenProg (⟨e.streamBase, e.metaBitOff, e.cap * (e.idBits + 4), e.w⟩, metaWord')
    let slotOff := e.payloadBitOff + a.slotIdx * (e.quotBits + e.valBits)
    writeBitsAtGenProg (⟨e.streamBase, slotOff, e.quotBits, e.w⟩, a.q)
    writeBitsAtGenProg (⟨e.streamBase, slotOff + e.quotBits, e.valBits, e.w⟩, a.v)

/-- Safety precondition for `innerWriteSlotGenProg`. -/
@[expose] def InnerWriteSlotPre (w : ℕ) :
    (InnerTableEnv × InnerWriteSlotArgs) → Memory.State → Prop
  | (e, a), s =>
    ∃ totalBits,
      e.w = w ∧ a.slotIdx < e.cap ∧ a.k < 2 ^ e.idBits ∧
      e.cap * (e.idBits + 4) < w ∧ e.quotBits ≤ w ∧ e.valBits ≤ w ∧
      e.metaBitOff < totalBits ∧
      e.payloadBitOff + innerPayloadBits e < totalBits ∧
      Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `innerWriteSlotGenProg`, proving cost `≤ 14`,
frontier preservation, exact `metaWord`/slot updates, and preservation of every bitstream slice
disjoint from `metaWord` and payload slot `slotIdx`. -/
theorem innerWriteSlot_framedTriple {w totalBits : ℕ} {e : InnerTableEnv} {s : Memory.State}
    (hew : e.w = w) (hwf : Memory.WellFormed w s)
    (slotIdx : ℕ) (hs_lt : slotIdx < e.cap) (k : Fin (2 ^ e.idBits))
    (q v : ℕ) (hq : q < 2 ^ e.quotBits) (hv : v < 2 ^ e.valBits)
    (hm_le : innerMetaBits e ≤ w) (hq_w : e.quotBits ≤ w) (hv_w : e.valBits ≤ w)
    (hdisj : e.metaBitOff + innerMetaBits e ≤ e.payloadBitOff ∨
      e.payloadBitOff + innerPayloadBits e ≤ e.metaBitOff)
    (hmbd : e.metaBitOff < totalBits)
    (hpbd : e.payloadBitOff + innerPayloadBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (innerWriteSlotGenProg (e, ⟨slotIdx, k.val, q, v⟩)) 14
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) w t.mem =
        wordUpdateAt (e.idBits + 4) slotIdx (k.val + 1)
          (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) w s.mem) ∧
      readBitsAt e.streamBase (e.payloadBitOff + slotIdx * innerSlotBits e) e.quotBits w t.mem = q ∧
      readBitsAt e.streamBase (e.payloadBitOff + slotIdx * innerSlotBits e + e.quotBits)
        e.valBits w t.mem = v ∧
      (∀ off width,
        (off + width ≤ e.metaBitOff ∨ e.metaBitOff + innerMetaBits e ≤ off) →
        (off + width ≤ e.payloadBitOff + slotIdx * innerSlotBits e ∨
          e.payloadBitOff + (slotIdx + 1) * innerSlotBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  have hw_pos : 0 < e.w := pos_of_packedWords_le hwf hfr
  have hk1_lt : k.val + 1 < 2 ^ (e.idBits + 4) := by
    have := k.isLt
    rw [Nat.pow_add]
    omega
  dsimp only [innerWriteSlotGenProg]
  change Memory.FramedTriple e.w s _ (2 + 12) _ _
  refine readBitsAtGenProg_framedTriple_bind hw_pos e.streamBase e.metaBitOff
    (innerMetaBits e) hmbd hfr ?_
  rw [wordUpdateAtGenProg_eq_pure, pure_bind]
  let metaWord' := wordUpdateAt (e.idBits + 4) slotIdx (k.val + 1)
    (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w s.mem)
  change Memory.FramedTriple e.w s _ (4 + 8) _ _
  refine ((writeBitsAtGenProg_framedTriple_unit (w := e.w) (endBit := totalBits)
    (bitPos := e.metaBitOff) (width := innerMetaBits e) (val := metaWord') hm_le
    hmbd hwf hfr).mono le_rfl fun _ t₁ ⟨_, ht₁⟩ => ?_).bind.frame_mono
    (Set.union_subset Set.Subset.rfl Set.Subset.rfl)
  rw [ht₁]
  have hwf1 := hwf.writeBitsAt (base := e.streamBase) (bitPos := e.metaBitOff) hm_le metaWord'
  refine (writeSlotPayload_framedTriple rfl hw_pos hwf1 hs_lt hq hv hq_w hv_w hpbd hfr).mono
    le_rfl fun _ t ⟨hfr_t, hq_rd, hv_rd, hout⟩ => ?_
  have hmeta_rd : readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w t.mem = metaWord' := by
    dsimp only [innerMetaBits] at hdisj ⊢
    rw [hout e.metaBitOff (e.cap * (e.idBits + 4))
        (hdisj.elim (fun h => Or.inl (by stride_omega))
          (fun h => Or.inr (by stride_omega)))]
    dsimp only
    exact readBitsAt_writeBitsAt_self _ _ _ _ _
      (wordUpdateAt_lt hs_lt hk1_lt (readBitsAt_lt _ _ _ _ _))
  refine ⟨hfr_t, hmeta_rd, hq_rd, hv_rd, fun off width hdm hds => ?_⟩
  rw [hout off width hds]
  dsimp only [innerMetaBits] at hdm ⊢
  rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (hdm.elim Or.inr Or.inl) s.mem metaWord']

/-- Uniform parameter-free `Realizes .exact` certificate for `innerWriteSlotGenProg`. -/
theorem realizes_innerWriteSlotGen :
    Realizes .exact innerWriteSlotGenProg
      (WordEncoding.encode (α := InnerTableEnv × InnerWriteSlotArgs))
      (WordEncoding.encode (α := Unit)) InnerWriteSlotPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizesBounded_wordUpdateAtGen.toRealizes,
    realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨e, a⟩
    dsimp only at *
    obtain ⟨totalBits, rfl, hs_lt, hk_lt, hm_lt, hq_w, hv_w, hmbd, hpbd, hfit_tb, hfr⟩ := h
    have hw_pos : 0 < e.w := lt_of_le_of_lt (Nat.zero_le _) hm_lt
    have hib4_w : e.idBits + 4 ≤ e.w :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < e.cap)).trans hm_lt.le
    have hk1_lt : a.k + 1 < 2 ^ (e.idBits + 4) := by
      rw [Nat.pow_add]
      omega
    obtain ⟨hsl1, hsl2, hsl1_fit, hsl2_fit, hsl_fit⟩ := inner_slot_bounds hs_lt hpbd hfit_tb
    try rw [clientResult_readBitsAtGenProg] at *
    try rw [clientState_readBitsAtGenProg] at *
    try rw [clientResult_wordUpdateAtGenProg] at *
    try rw [clientState_wordUpdateAtGenProg] at *
    try rw [clientState_writeBitsAtGenProg] at *
    try rw [clientState_writeBitsAtGenProg] at *
    first
    | exact hm_lt.trans Nat.lt_two_pow_self
    | exact hib4_w.trans_lt Nat.lt_two_pow_self
    | exact hk1_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hib4_w)
    | exact hsl1_fit | exact hsl2_fit | exact hsl_fit
    | exact ⟨totalBits, rfl, hw_pos, hm_lt.le, hmbd, hfr⟩
    | exact ⟨e.cap, Nat.succ_pos _, hs_lt, hm_lt, hk1_lt, readBitsAt_lt _ _ _ _ _⟩
    | exact ⟨totalBits, rfl, hw_pos, hq_w, hsl1, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hv_w, hsl2, hfr⟩

/-- Argument record `(kOld, kNew, qNew, vNew)` for `innerReplaceGenProg`. -/
structure InnerReplaceArgs where
  /-- Existing key to replace (`kOld < 2 ^ e.idBits`). -/
  kOld : ℕ
  /-- Replacement key (`kNew < 2 ^ e.idBits`). -/
  kNew : ℕ
  /-- Replacement quotient payload (`qNew < 2 ^ e.quotBits`). -/
  qNew : ℕ
  /-- Replacement value payload (`vNew < 2 ^ e.valBits`). -/
  vNew : ℕ
  deriving DecidableEq

/-- Faithful `4`-word encoding of `InnerReplaceArgs`. -/
word_enc_structure encInnerReplaceArgs : InnerReplaceArgs where
  kOld : wordWords, kNew : wordWords, qNew : wordWords, vNew : wordWords

instance : WordEncoding InnerReplaceArgs := ⟨4, encInnerReplaceArgs⟩

/-- Parameter-free `Memory.Prog` slot replacement `(e, a) ↦ ()`
(`StorageTable.replace`). -/
def innerReplaceGenProg : (InnerTableEnv × InnerReplaceArgs) → Memory.Prog Unit
  | (e, a) => do
    let res ← innerLocateGenProg (e, a.kOld)
    if res.1 = 0 then pure ()
    else innerWriteSlotGenProg (e, ⟨res.2, a.kNew, a.qNew, a.vNew⟩)

/-- Safety precondition for `innerReplaceGenProg`. -/
@[expose] def InnerReplacePre (w : ℕ) :
    (InnerTableEnv × InnerReplaceArgs) → Memory.State → Prop
  | (e, a), s =>
    ∃ (totalBits : ℕ) (tm : StorageTableMeta e.idBits e.cap),
      e.w = w ∧ a.kOld < 2 ^ e.idBits ∧ a.kNew < 2 ^ e.idBits ∧ InnerTableMetaRep e tm s.mem ∧
      e.quotBits ≤ w ∧ e.valBits ≤ w ∧
      e.metaBitOff < totalBits ∧
      e.payloadBitOff + innerPayloadBits e < totalBits ∧
      Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `innerReplaceGenProg`, proving cost `≤ 16`, frontier
preservation, `InnerTableRep` update along `StorageTable.replace`, and preservation of all
bitstream slices disjoint from both `metaWord` and the payload array. -/
theorem innerReplace_framedTriple {w totalBits Q V : ℕ} {e : InnerTableEnv}
    {tbl : StorageTable e.idBits e.cap Q V} {s : Memory.State}
    (hew : e.w = w) (hwf : Memory.WellFormed w s) (hrep : InnerTableRep e Q V tbl s.mem)
    (hmbd : e.metaBitOff < totalBits)
    (hpbd : e.payloadBitOff + innerPayloadBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (kOld kNew : Fin (2 ^ e.idBits)) (qNew : Fin Q) (vNew : Fin V)
    (hold : kOld ∈ tbl.tableMeta.dom) (hnew : kNew ∉ tbl.tableMeta.dom.erase kOld) :
    Memory.FramedTriple w s
      (innerReplaceGenProg (e, ⟨kOld.val, kNew.val, qNew.val, vNew.val⟩)) 16
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      InnerTableRep e Q V (tbl.replace kOld kNew (qNew, vNew) hold hnew) t.mem ∧
      (∀ off width,
        (off + width ≤ e.metaBitOff ∨ e.metaBitOff + innerMetaBits e ≤ off) →
        (off + width ≤ e.payloadBitOff ∨ e.payloadBitOff + innerPayloadBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  have hsome := (tbl.tableMeta.isSome_locateSlot_iff kOld).mpr hold
  let i₀ := (tbl.tableMeta.locateSlot kOld).get hsome
  have hloc : tbl.tableMeta.locateSlot kOld = some i₀ := (Option.some_get hsome).symm
  have hm_lt : e.cap * (e.idBits + 4) < e.w := hrep.metaRep.metaBits_lt_w
  dsimp only [innerReplaceGenProg]
  change Memory.FramedTriple e.w s _ (2 + 14) _ _
  refine ((innerLocate_framedTriple rfl hrep.metaRep hmbd hfr kOld).mono le_rfl
    fun out t ⟨ht, hout⟩ => ?_).bind.frame_mono
    (Set.union_subset (Set.empty_subset _) Set.Subset.rfl)
  rw [ht]
  rw [hloc] at hout
  rw [hout, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
  have hq_lt : qNew.val < 2 ^ e.quotBits := qNew.isLt.trans_le hrep.quot_lt_pow
  have hv_lt : vNew.val < 2 ^ e.valBits := vNew.isLt.trans_le hrep.val_lt_pow
  have hws := innerWriteSlot_framedTriple rfl hwf i₀.val i₀.isLt kNew qNew.val vNew.val
    hq_lt hv_lt hm_lt.le hrep.quotBits_le_w hrep.valBits_le_w hrep.disjoint_meta_payload hmbd hpbd
    hfr
  refine hws.mono le_rfl fun _ t ⟨hfr_t, hmeta_rd, hq_rd, hv_rd, hout_rd⟩ => ?_
  have hout_both : ∀ off width,
      (off + width ≤ e.metaBitOff ∨ e.metaBitOff + innerMetaBits e ≤ off) →
      (off + width ≤ e.payloadBitOff ∨ e.payloadBitOff + innerPayloadBits e ≤ off) →
      readBitsAt e.streamBase off width e.w t.mem = readBitsAt e.streamBase off width e.w s.mem :=
    fun off width hdm hdp =>
      hout_rd off width hdm (hdp.elim (fun h => Or.inl (by omega))
        (fun h => Or.inr (by stride_omega)))
  have hlane_new : ∀ j : Fin e.cap,
      laneGet (e.idBits + 4) (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w t.mem)
        j.val = ((tbl.replace kOld kNew (qNew, vNew) hold hnew).tableMeta.slots j).elim 0
        (fun k => k.val + 1) := fun j => by
    have hk1_lt : kNew.val + 1 < 2 ^ (e.idBits + 4) := by
      have := kNew.isLt
      rw [Nat.pow_add]
      omega
    rw [hmeta_rd, laneGet_wordUpdateAt hk1_lt, StorageTable.slots_replace]
    by_cases hji : j = i₀
    · subst hji
      rw [ite_eq_left rfl, Function.update_self]
      rfl
    · have hne : j.val ≠ i₀.val := fun h => hji (Fin.ext h)
      rw [ite_eq_right hne, Function.update_of_ne hji]
      exact hrep.metaRep.lane_eq j
  refine ⟨hfr_t, inner_tableRep_payload_update hrep
    { cap_le_pow := hrep.metaRep.cap_le_pow, id_le_w := hrep.metaRep.id_le_w,
      two_cap_le_w := hrep.metaRep.two_cap_le_w, lane_eq := hlane_new }
    i₀ qNew vNew (StorageTable.payload_replace tbl kOld kNew (qNew, vNew) hold hnew)
    (fun _ hji h => by
      rw [StorageTable.slots_replace, Function.update_of_ne hji] at h
      exact h)
    hq_rd hv_rd (fun off width hpl hpr hdp => hout_rd off width
      (hrep.disjoint_meta_payload.elim (fun h => Or.inr (by omega))
        (fun h => Or.inl (by omega))) hdp), hout_both⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `innerReplaceGenProg`. -/
theorem realizes_innerReplaceGen :
    Realizes .exact innerReplaceGenProg
      (WordEncoding.encode (α := InnerTableEnv × InnerReplaceArgs))
      (WordEncoding.encode (α := Unit)) InnerReplacePre (fun _ _ => 0) := by
  realize [realizes_innerLocateGen, realizes_innerWriteSlotGen]
  all_goals
    rcases d with ⟨e, a⟩
    dsimp only at *
    obtain ⟨totalBits, tm, rfl, hkOld, hkNew, hm, hq_w, hv_w, hmbd, hpbd, hfit_tb, hfr⟩ := h
    try rw [(inner_locate_exec_state_res hm ⟨a.kOld, hkOld⟩).1] at *
    first
    | exact ⟨totalBits, tm, rfl, hkOld, hm, hmbd, hfr⟩
    | (obtain ⟨i₀, hres_loc⟩ := inner_locate_realize_aux hm hkOld hc
       rw [hres_loc] at *
       dsimp only at *
       exact ⟨totalBits, rfl, i₀.isLt, hkNew, hm.metaBits_lt_w, hq_w, hv_w, hmbd, hpbd,
         hfit_tb, hfr⟩)

/-- Parameter-free `Memory.Prog` metadata clear `e ↦ ()` (`StorageTableMeta.empty`). -/
def innerClearMetaGenProg : InnerTableEnv → Memory.Prog Unit
  | e => writeBitsAtGenProg (⟨e.streamBase, e.metaBitOff, e.cap * (e.idBits + 4), e.w⟩, 0)

/-- Safety precondition for `innerClearMetaGenProg`. -/
@[expose] def InnerClearMetaPre (w : ℕ) : InnerTableEnv → Memory.State → Prop
  | e, s =>
    ∃ totalBits,
      e.w = w ∧ innerMetaBits e ≤ w ∧ e.idBits + 4 ≤ w ∧
      e.metaBitOff < totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `innerClearMetaGenProg`, proving cost `≤ 4`, frontier
preservation, `InnerTableMetaRep` initialization to `StorageTableMeta.empty`, and preservation of
all bitstream slices disjoint from `metaWord`. -/
theorem innerClearMeta_framedTriple {w totalBits : ℕ} {e : InnerTableEnv} {s : Memory.State}
    (hew : e.w = w) (hwf : Memory.WellFormed w s) (hcap_le : e.cap ≤ 2 ^ (e.idBits + 4))
    (hid_w : e.idBits + 4 ≤ w) (hm2_w : 2 * e.cap * (e.idBits + 4) ≤ w)
    (hmbd : e.metaBitOff < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (innerClearMetaGenProg e) 4
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      InnerTableMetaRep e (StorageTableMeta.empty e.idBits e.cap) t.mem ∧
      (∀ off width,
        (off + width ≤ e.metaBitOff ∨ e.metaBitOff + innerMetaBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  have hw_pos : 0 < e.w := lt_of_lt_of_le (Nat.add_pos_right _ (by decide)) hid_w
  have hm_w : innerMetaBits e ≤ e.w := by
    dsimp only [innerMetaBits]
    rw [Nat.mul_assoc] at hm2_w
    omega
  dsimp only [innerClearMetaGenProg]
  refine (writeBitsAtGenProg_framedTriple_unit (w := e.w) (endBit := totalBits)
    (bitPos := e.metaBitOff) (width := innerMetaBits e) (val := 0) hm_w hmbd hwf hfr).mono
    le_rfl fun _ t ⟨_, ht⟩ => ?_
  rw [ht]
  have hmeta_zero : readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w
      (writeBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w s.mem 0) = 0 :=
    readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _)
  refine ⟨rfl, {
    cap_le_pow := hcap_le
    id_le_w := hid_w
    two_cap_le_w := hm2_w
    lane_eq := fun i => by
      rw [hmeta_zero, laneGet_eq_div_mod, Nat.zero_div, Nat.zero_mod,
        StorageTableMeta.slots_empty i]
      rfl }, fun off width hdis => by
    dsimp only [innerMetaBits] at hdis ⊢
    exact readBitsAt_writeBitsAt_of_disjoint hw_pos (hdis.elim Or.inr Or.inl) s.mem 0⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `innerClearMetaGenProg`. -/
theorem realizes_innerClearMetaGen :
    Realizes .exact innerClearMetaGenProg
      (WordEncoding.encode (α := InnerTableEnv))
      (WordEncoding.encode (α := Unit)) InnerClearMetaPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    set e := d
    dsimp only at *
    obtain ⟨totalBits, rfl, hm_w, hib4_w, hmbd, hfr⟩ := h
    have hw_pos : 0 < e.w := lt_of_lt_of_le (by omega) hib4_w
    dsimp only [innerMetaBits] at hm_w
    first
    | exact hm_w.trans_lt Nat.lt_two_pow_self
    | exact hib4_w.trans_lt Nat.lt_two_pow_self
    | exact ⟨totalBits, rfl, hw_pos, hm_w, hmbd, hfr⟩

/-! ## Section 3: Non-vacuity witnesses -/

private def sampleTableEnv : InnerTableEnv :=
  { w := 64, streamBase := 0, metaBitOff := 0, payloadBitOff := 12,
    cap := 2, idBits := 2, quotBits := 2, valBits := 2 }

private theorem sample_readBits_zero (off width : ℕ) (hoff : off < 32) :
    readBitsAt 0 off width 64 (fun a => if a = 3 then 77 else 0) = 0 := by
  have h0 : 0 + off / 64 ≠ 3 := by omega
  have h1 : 0 + off / 64 + 1 ≠ 3 := by omega
  simp only [readBitsAt, readBitSlice, h0, h1, ↓reduceIte, Nat.zero_shiftRight, Nat.zero_and,
    Nat.zero_shiftLeft, Nat.xor_self]

private example :
    ∃ (e : InnerTableEnv) (s0 : Memory.State),
      InnerWriteSlotPre 64 (e, ⟨0, 1, 2, 3⟩) s0 ∧ Memory.WellFormed 64 s0 ∧
        ((Memory.spec 64).clientState s0
          (innerWriteSlotGenProg (e, ⟨0, 1, 2, 3⟩))).mem ≠ s0.mem ∧
        ((Memory.spec 64).clientState s0
          (innerWriteSlotGenProg (e, ⟨0, 1, 2, 3⟩))).mem 3 = 77 := by
  let s0 : Memory.State := { mem := fun a => if a = 3 then 77 else 0, frontier := 4 }
  have hwf0 : Memory.WellFormed 64 s0 :=
    ⟨by decide, fun a => by
      dsimp only [s0]
      split_ifs <;> decide⟩
  have hws := innerWriteSlot_framedTriple (w := 64) (totalBits := 32) (e := sampleTableEnv)
    (s := s0) rfl hwf0 0 (by decide) 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide)
  have ⟨hfr, _, hq, _, _⟩ := Memory.FramedTriple.post hws
  refine ⟨sampleTableEnv, s0, ⟨32, rfl, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩, hwf0, fun hm => ?_,
    (Memory.FramedTriple.mem_eq_of_frontier_eq hws hfr 3 (by decide)).trans (by decide)⟩
  have hq' : readBitsAt 0 12 2 64 ((Memory.spec 64).clientState s0
      (innerWriteSlotGenProg (sampleTableEnv, ⟨0, 1, 2, 3⟩))).mem = 2 := hq
  rw [hm] at hq'
  exact absurd (hq'.symm.trans (sample_readBits_zero 12 2 (by decide))) (by decide)

private example :
    ∃ (e : InnerTableEnv) (s1 : Memory.State),
      InnerLocatePre 64 (e, 2) s1 ∧ InnerLocatePre 64 (e, 1) s1 ∧
      (Memory.spec 64).clientResult s1 (innerLocateGenProg (e, 2)) = (1, 1) ∧
      (Memory.spec 64).clientResult s1 (innerLocateGenProg (e, 1)) = (0, 0) ∧
      (swarFindEq 4 2 3 (readBitsAt 0 0 (innerMetaBits e) 64 s1.mem)).1 = 1 ∧
      (swarFindEq 4 2 2 (readBitsAt 0 0 (innerMetaBits e) 64 s1.mem)).1 = 0 := by
  let s1 : Memory.State := { mem := fun a => if a = 0 then 3 <<< 6 else 0, frontier := 4 }
  let k2 : Fin (2 ^ sampleTableEnv.idBits) := ⟨2, by decide⟩
  let k1 : Fin (2 ^ sampleTableEnv.idBits) := ⟨1, by decide⟩
  let tm1 : StorageTableMeta sampleTableEnv.idBits sampleTableEnv.cap :=
    { slots := fun i => if i.val = 1 then some k2 else none
      inj_slots := fun i j k hsi hsj => Fin.ext (by
        by_cases hi : i.val = 1
        · by_cases hj : j.val = 1
          · omega
          · simp only [hj, ite_false] at hsj
            cases hsj
        · simp only [hi, ite_false] at hsi
          cases hsi) }
  have hm1 : InnerTableMetaRep sampleTableEnv tm1 s1.mem :=
    ⟨by decide, by decide, by decide, fun i => by
      dsimp only [sampleTableEnv, tm1, s1, innerMetaBits, k2]
      rcases i with ⟨_ | _ | _, hi⟩
      · exact (by decide : laneGet (2 + 4) (readBitsAt 0 0 (2 * (2 + 4)) 64
          (fun a => if a = 0 then 3 <<< 6 else 0)) 0 = 0)
      · exact (by decide : laneGet (2 + 4) (readBitsAt 0 0 (2 * (2 + 4)) 64
          (fun a => if a = 0 then 3 <<< 6 else 0)) 1 = 2 + 1)
      · dsimp only [sampleTableEnv] at hi
        omega⟩
  have hhit := (Memory.FramedTriple.post (innerLocate_framedTriple (w := 64) (totalBits := 32)
    (e := sampleTableEnv) (tm := tm1) (s := s1) rfl hm1 (by decide) (by decide) k2)).2
  have hmiss := (Memory.FramedTriple.post (innerLocate_framedTriple (w := 64) (totalBits := 32)
    (e := sampleTableEnv) (tm := tm1) (s := s1) rfl hm1 (by decide) (by decide) k1)).2
  have hloc_hit : tm1.locateSlot k2 = some ⟨1, by decide⟩ :=
    (tm1.locateSlot_eq_some_iff k2 ⟨1, by decide⟩).mpr rfl
  have hloc_miss : tm1.locateSlot k1 = none := by
    cases h : tm1.locateSlot k1 with
    | none => rfl
    | some i =>
      have hs := (tm1.locateSlot_eq_some_iff k1 i).mp h
      dsimp only [tm1, k2, k1] at hs
      by_cases hi : i.val = 1
      · simp only [hi, ite_true] at hs
        injection hs with heq
        exact absurd (congrArg Fin.val heq) (by decide)
      · simp only [hi, ite_false] at hs
        cases hs
  rw [hloc_hit] at hhit
  rw [hloc_miss] at hmiss
  refine ⟨sampleTableEnv, s1, ⟨32, tm1, rfl, by decide, hm1, by decide, by decide⟩,
    ⟨32, tm1, rfl, by decide, hm1, by decide, by decide⟩, hhit, hmiss,
    (swarFindEq_inner_iff_mem_dom hm1 k2).mpr ((tm1.mem_dom_iff k2).mpr ⟨⟨1, by decide⟩, rfl⟩),
    (swarFindEq_inner_eq_zero_iff hm1 k1).mpr ?_⟩
  rw [← tm1.isSome_locateSlot_iff k1, hloc_miss]
  decide

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable

end
