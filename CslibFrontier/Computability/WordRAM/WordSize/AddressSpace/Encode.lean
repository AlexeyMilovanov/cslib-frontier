/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Multi
public import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Single

/-!
# Canonical packed encodings for address-space word-size simulations

This module defines computable canonical target `AddressSpace` and `AddressSpace.Data` encodings
for the growing (`WordSize.AddressSpace.Single`) and multi-limb (`WordSize.AddressSpace.Multi`)
address-space word-size compilers, together with unpacking and uniqueness theorems.

A target bank zeroed at and above its frontier and tightly packing `src` above `base` with a
prescribed header on `[0, base)` is uniquely equal to `packAddressSpace base w₁ w₂ hdr src`, because
`PackedMem.unique` pins the active region `[base, base + packedWords src.frontier w₁ w₂)`
(including zero trailing bits) and `AddressSpace.ext_of_zero_above` handles cells at or above the
frontier. Combined with canonical
scratch-zero predicates (`ASSingleScratchZero` and `ASMultiScratchZero`), a partial inverse
`portOf : Fin k → Option ι` of `portIdx`, and zeroed unused size slots, every related target
`AddressSpace.Data` state equals `encodeSingleData` or `encodeMultiData`. This uniqueness holds
for `encodeMultiData` at every `0 < w₂` via `Nat.ofDigits_ofFn_div_mod`, and works for
non-surjective `portIdx` and arbitrary universe-polymorphic port index types `ι`.

## Main definitions

* `Cslib.WordRAM.WordSize.AddressSpace.packAddressSpace`: canonical `w₂`-wide address space storing
  a `base`-word header `hdr` followed by the tightly packed `w₁`-bit prefix of a source bank.
* `Cslib.WordRAM.WordSize.AddressSpace.unpackAddressSpace`: `w₁`-wide address space reading `len`
  logical words starting at `base` from a packed `w₂`-wide bank, zero-filled above `len`.
* `Cslib.WordRAM.WordSize.AddressSpace.encodeSingleData`,
  `Cslib.WordRAM.WordSize.AddressSpace.encodeMultiData`: canonical zero-scratch target
  `AddressSpace.Data` encodings for the single-word and multi-limb layouts.

## Main results

* `Cslib.WordRAM.WordSize.AddressSpace.packAddressSpace_packed`,
  `Cslib.WordRAM.WordSize.AddressSpace.packAddressSpace_bounded`,
  `Cslib.WordRAM.WordSize.AddressSpace.packAddressSpace_mem_lt`: packing, boundedness, and
  below-`base` header preservation for `packAddressSpace`.
* `Cslib.WordRAM.WordSize.AddressSpace.eq_packAddressSpace_of_packed`: uniqueness of a packed target
  address space (zeroed at and above its frontier) given its width, frontier, and header below
  `base`.
* `Cslib.WordRAM.WordSize.AddressSpace.unpackAddressSpace_of_packed`: exact recovery of a `w₁`-wide
  source address space (zeroed at and above its frontier) from any `PackedMem` image.
* `Cslib.WordRAM.WordSize.AddressSpace.eq_encodeSingleData`,
  `Cslib.WordRAM.WordSize.AddressSpace.eq_encodeMultiData`: uniqueness of zero-scratch target
  machine states satisfying `ASSingleRel` or `ASMultiRel`.
-/

public section

namespace Cslib.WordRAM.WordSize.AddressSpace

open Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.Multiword (radix)

/-! ## Canonical packed address spaces and unpacking -/

/-- Canonical `w₂`-wide address space placing `hdr` on `[0, base)`, tightly packing the first
`b.frontier` `w₁`-bit words of `b` into `[base, base + packedWords b.frontier w₁ w₂)`, and zeroing
all cells at or above the resulting frontier. -/
@[expose] def packAddressSpace (base w₁ w₂ : ℕ) (hdr : ℕ → ℕ) (b : WordRAM.AddressSpace) :
    WordRAM.AddressSpace where
  width := w₂
  frontier := base + packedWords b.frontier w₁ w₂
  mem a :=
    if a < base + packedWords b.frontier w₁ w₂ then
      packMemPrefix base b.frontier w₁ w₂ b.mem (fun k => if k < base then hdr k else 0)
        b.frontier a
    else 0

/-- Unpack `len` consecutive `w₁`-bit logical words starting at `base` from `b`, returning a
`w₁`-wide address space of frontier `len` zero-filled at and above `len`. -/
@[expose] def unpackAddressSpace (base w₁ w₂ len : ℕ) (b : WordRAM.AddressSpace) :
    WordRAM.AddressSpace :=
  ⟨w₁, len, fun i => if i < len then readWord base w₁ w₂ b.mem i else 0⟩

private theorem packAddressSpace_spec {base w₁ w₂ : ℕ} {hdr : ℕ → ℕ} {b : WordRAM.AddressSpace}
    (hw₂ : 0 < w₂) :
    ((∀ i < b.frontier, Fits w₁ (b.mem i)) →
      PackedMem base b.frontier w₁ w₂ b.mem (packAddressSpace base w₁ w₂ hdr b).mem) ∧
      ((∀ a < base, Fits w₂ (hdr a)) → (packAddressSpace base w₁ w₂ hdr b).Bounded) ∧
      ∀ a < base, (packAddressSpace base w₁ w₂ hdr b).mem a = hdr a := by
  let bg : ℕ → ℕ := fun k => if k < base then hdr k else 0
  obtain ⟨hp, hf, hout⟩ :=
    packMemPrefix_spec (base := base) (w₁ := w₁) (srcMem := b.mem) (bgMem := bg)
      hw₂ b.frontier le_rfl
  refine ⟨fun hsrc => ?_,
    fun hhdr => ⟨fun a ha => ?_, fun a ha => ite_eq_right (Nat.not_lt.mpr ha)⟩,
    fun a ha => ?_⟩
  · have hp' := (hp hsrc).congr (mem₂ := (packAddressSpace base w₁ w₂ hdr b).mem) hw₂
      fun a _ hhi => (ite_eq_left hhi).symm
    exact ⟨fun i hi => (hp'.read_eq i hi).trans (ite_eq_left hi), hp'.mem_lt, hp'.trailing⟩
  · have hbg : ∀ k, k < base ∨ base + packedWords b.frontier w₁ w₂ ≤ k → Fits w₂ (bg k) := by
      intro k _
      dsimp only [bg]
      split_ifs with hk
      · exact hhdr k hk
      · exact fits_zero w₂
    dsimp only [packAddressSpace] at ha ⊢
    rw [ite_eq_left ha]
    exact hf hbg a
  · have hlt : a < base + packedWords b.frontier w₁ w₂ :=
      Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)
    dsimp only [packAddressSpace]
    rw [ite_eq_left hlt, hout a (.inl ha)]
    exact ite_eq_left ha

/-- `packAddressSpace` tightly packs the live `w₁`-bit words of `b` above `base`. -/
theorem packAddressSpace_packed {base w₁ w₂ : ℕ} (hdr : ℕ → ℕ) {b : WordRAM.AddressSpace}
    (hw₂ : 0 < w₂) (hsrc : ∀ i < b.frontier, Fits w₁ (b.mem i)) :
    PackedMem base b.frontier w₁ w₂ b.mem (packAddressSpace base w₁ w₂ hdr b).mem :=
  (packAddressSpace_spec hw₂).1 hsrc

/-- `packAddressSpace` is bounded whenever `0 < w₂` and every header cell below `base` fits in
`w₂` bits. -/
theorem packAddressSpace_bounded {base w₁ w₂ : ℕ} {hdr : ℕ → ℕ} {b : WordRAM.AddressSpace}
    (hw₂ : 0 < w₂) (hhdr : ∀ a < base, Fits w₂ (hdr a)) :
    (packAddressSpace base w₁ w₂ hdr b).Bounded :=
  (packAddressSpace_spec hw₂).2.1 hhdr

/-- `packAddressSpace` retains `hdr` strictly below `base`. -/
theorem packAddressSpace_mem_lt {base w₁ w₂ : ℕ} (hdr : ℕ → ℕ) {b : WordRAM.AddressSpace}
    (hw₂ : 0 < w₂) {a : ℕ} (ha : a < base) :
    (packAddressSpace base w₁ w₂ hdr b).mem a = hdr a :=
  (packAddressSpace_spec hw₂).2.2 a ha

/-- A `w₂`-wide address space of frontier `base + packedWords src.frontier w₁ w₂`, zeroed at and
above its frontier, that tightly packs `src` above `base` and matches `hdr` below `base` equals
`packAddressSpace base w₁ w₂ hdr src`. -/
theorem eq_packAddressSpace_of_packed {base w₁ w₂ : ℕ} {hdr : ℕ → ℕ}
    {src tgt : WordRAM.AddressSpace} (hw₂ : 0 < w₂)
    (htz : ∀ a, tgt.frontier ≤ a → tgt.mem a = 0)
    (htw : tgt.width = w₂) (htf : tgt.frontier = base + packedWords src.frontier w₁ w₂)
    (hpack : PackedMem base src.frontier w₁ w₂ src.mem tgt.mem)
    (hhdr : ∀ a < base, tgt.mem a = hdr a) :
    tgt = packAddressSpace base w₁ w₂ hdr src := by
  have hsrc : ∀ i < src.frontier, Fits w₁ (src.mem i) := fun i hi =>
    hpack.read_eq i hi ▸ readWord_lt base w₁ w₂ tgt.mem i
  refine WordRAM.AddressSpace.ext_of_zero_above htz
    (fun _ ha => ite_eq_right (Nat.not_lt.mpr ha)) htw htf fun a ha => ?_
  by_cases hlt : a < base
  · exact (hhdr a hlt).trans (packAddressSpace_mem_lt hdr hw₂ hlt).symm
  · exact hpack.unique (packAddressSpace_packed hdr hw₂ hsrc) (Nat.not_lt.mp hlt) (htf ▸ ha)

/-- Unpacking `src.frontier` words from any `PackedMem` image of a `w₁`-wide `src` zeroed at and
above its frontier recovers `src` exactly. -/
theorem unpackAddressSpace_of_packed {base w₁ w₂ : ℕ} {src tgt : WordRAM.AddressSpace}
    (hsz : ∀ a, src.frontier ≤ a → src.mem a = 0) (hsw : src.width = w₁)
    (hpack : PackedMem base src.frontier w₁ w₂ src.mem tgt.mem) :
    unpackAddressSpace base w₁ w₂ src.frontier tgt = src :=
  WordRAM.AddressSpace.ext_of_zero_above
    (fun _ ha => ite_eq_right (Nat.not_lt.mpr ha)) hsz hsw.symm rfl
    fun i hi => (ite_eq_left hi).trans (hpack.read_eq i hi)

/-! ## Canonical target machine-data encodings -/

private theorem sizeReg_eq_elim {ι : Type*} {k R : ℕ} {portIdx : ι → Fin k}
    {portOf : Fin k → Option ι} {sizeReg : Fin k → Fin R} {regs : Fin R → ℕ} {fr : ι → ℕ}
    (hinv : ∀ q p, portOf q = some p ↔ portIdx p = q)
    (hsz : ∀ p, regs (sizeReg (portIdx p)) = fr p)
    (hunused : ∀ q : Fin k, q ∉ Set.range portIdx → regs (sizeReg q) = 0) (q : Fin k) :
    regs (sizeReg q) = (portOf q).elim 0 fr := by
  cases hq : portOf q with
  | none =>
    refine hunused q fun ⟨p, hp⟩ => ?_
    have hsome := (hinv q p).mpr hp
    rw [hq] at hsome
    cases hsome
  | some p =>
    exact (hinv q p).mp hq ▸ hsz p

/-- Canonical zero-scratch target `AddressSpace.Data` for the growing single-word layout
(`asSingleRegs r k`), placing `src.regs` in `asSingleReg`, `w₁` in `asSingleWidthReg`, each mapped
port's logical frontier in `asSingleSizeReg` (`0` for `none` slots), `0` in all scratch registers,
and `packAddressSpace` on every port. -/
@[expose] def encodeSingleData {ι : Type*} {r k : ℕ} (w₁ w₂ : ℕ)
    (portOf : Fin k → Option ι) (baseOf : ι → ℕ) (hdrOf : ι → ℕ → ℕ)
    (src : AddressSpace.Data ι r) : AddressSpace.Data ι (asSingleRegs r k) where
  regs j :=
    if h : j.val < r then src.regs ⟨j.val, h⟩
    else if j.val = r + 1 then w₁
    else if hs : singleRegs r ≤ j.val ∧ j.val < singleRegs r + k then
      (portOf ⟨j.val - singleRegs r, Nat.sub_lt_left_of_lt_add hs.1 hs.2⟩).elim 0
        fun p => (src.addressSpaces p).frontier
    else 0
  addressSpaces p := packAddressSpace (baseOf p) w₁ w₂ (hdrOf p) (src.addressSpaces p)

/-- Canonical zero-scratch target `AddressSpace.Data` for the multi-limb layout
(`asMultiRegs r d k`), delegating the first `multiRegs r d` registers to
`multiEncodeRegs r d 0 w₁ w₂ src.regs` (little-endian base-`radix w₂` digits in `asMultiLimb`, `w₁`
in `asMultiWidthReg`, and `0` in base, flag, and scratch registers), placing each mapped port's
logical frontier in `asMultiSizeReg` (`0` for `none` slots), and storing `packAddressSpace` on every
port. -/
@[expose] def encodeMultiData {ι : Type*} {r k : ℕ} (d w₁ w₂ : ℕ)
    (portOf : Fin k → Option ι) (baseOf : ι → ℕ) (hdrOf : ι → ℕ → ℕ)
    (src : AddressSpace.Data ι r) : AddressSpace.Data ι (asMultiRegs r d k) where
  regs j :=
    if hs : multiRegs r d ≤ j.val then
      (portOf ⟨j.val - multiRegs r d, Nat.sub_lt_left_of_lt_add hs j.isLt⟩).elim 0
        fun p => (src.addressSpaces p).frontier
    else multiEncodeRegs r d 0 w₁ w₂ src.regs j.val
  addressSpaces p := packAddressSpace (baseOf p) w₁ w₂ (hdrOf p) (src.addressSpaces p)

/-- Any zero-scratch target state satisfying `ASSingleRel` with zeroed unused size slots and
matching per-port headers below `baseOf` equals `encodeSingleData`. -/
theorem eq_encodeSingleData {ι : Type*} {r k w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {portOf : Fin k → Option ι} {baseOf : ι → ℕ} {hdrOf : ι → ℕ → ℕ}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    (hw₂ : 0 < w₂) (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hscr : ASSingleScratchZero r k tgt)
    (hinv : ∀ q p, portOf q = some p ↔ portIdx p = q)
    (hunused : ∀ q : Fin k, q ∉ Set.range portIdx → tgt.regs (asSingleSizeReg r k q) = 0)
    (hhdr : ∀ p a, a < baseOf p → (tgt.addressSpaces p).mem a = hdrOf p a) :
    tgt = encodeSingleData w₁ w₂ portOf baseOf hdrOf src := by
  refine AddressSpace.Data.ext (funext fun j => ?_) (funext fun p =>
    eq_packAddressSpace_of_packed hw₂ (hrel.tgt_bounded.2 p).2 (hrel.tgt_width p)
      (hrel.frontier_eq p) (hrel.packed p) (hhdr p))
  dsimp only [encodeSingleData]
  split_ifs with h1 h2 h3
  · exact (congrArg tgt.regs (Fin.ext rfl)).trans (hrel.reg_eq ⟨j.val, h1⟩)
  · exact (congrArg tgt.regs (Fin.ext h2)).trans hrel.width_eq
  · have hj : j = asSingleSizeReg r k
        ⟨j.val - singleRegs r, Nat.sub_lt_left_of_lt_add h3.1 h3.2⟩ :=
      Fin.ext (Nat.add_sub_cancel' h3.1).symm
    exact (congrArg tgt.regs hj).trans (sizeReg_eq_elim hinv hrel.size_eq hunused _)
  · have hjlt := j.isLt
    dsimp only [asSingleRegs, singleRegs] at h3 hjlt
    by_cases hb : j.val = r
    · exact (congrArg tgt.regs (Fin.ext hb)).trans hscr.1
    · by_cases hs : j.val < r + 12
      · have hm : j.val - (r + 2) < 10 := by omega
        have hj : j = asSingleResizeMap r k ⟨j.val - (r + 2), by omega⟩ := by
          apply Fin.ext
          simp only [asSingleResizeMap, hm, ↓reduceDIte, asSingleEmbed, Fin.val_castAdd,
            singleScratch]
          omega
        exact (congrArg tgt.regs hj).trans (hscr.2 _)
      · by_cases h10 : j.val = r + 12 + k
        · have hj : j = asSingleResizeMap r k 10 :=
            Fin.ext (by simp [asSingleResizeMap, singleRegs, h10])
          exact (congrArg tgt.regs hj).trans (hscr.2 10)
        · have h11 : j.val = r + 12 + k + 1 := by omega
          have hj : j = asSingleResizeMap r k 11 :=
            Fin.ext (by simp [asSingleResizeMap, singleRegs, h11])
          exact (congrArg tgt.regs hj).trans (hscr.2 11)

/-- Any zero-scratch target state satisfying `ASMultiRel` with zeroed unused size slots and
matching per-port headers below `baseOf` equals `encodeMultiData`. -/
theorem eq_encodeMultiData {ι : Type*} {r d k w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {portOf : Fin k → Option ι} {baseOf : ι → ℕ} {hdrOf : ι → ℕ → ℕ}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asMultiRegs r d k)}
    (hw₂ : 0 < w₂) (hrel : ASMultiRel r d k w₁ w₂ portIdx baseOf src tgt)
    (hscr : ASMultiScratchZero r d k tgt)
    (hinv : ∀ q p, portOf q = some p ↔ portIdx p = q)
    (hunused : ∀ q : Fin k, q ∉ Set.range portIdx → tgt.regs (asMultiSizeReg r d k q) = 0)
    (hhdr : ∀ p a, a < baseOf p → (tgt.addressSpaces p).mem a = hdrOf p a) :
    tgt = encodeMultiData d w₁ w₂ portOf baseOf hdrOf src := by
  refine AddressSpace.Data.ext (funext fun j => ?_) (funext fun p =>
    eq_packAddressSpace_of_packed hw₂ (hrel.tgt_bounded.2 p).2 (hrel.tgt_width p)
      (hrel.frontier_eq p) (hrel.packed p) (hhdr p))
  dsimp only [encodeMultiData, multiEncodeRegs]
  split_ifs with h3 h1 hb h2
  · have hj : j = asMultiSizeReg r d k
        ⟨j.val - multiRegs r d, Nat.sub_lt_left_of_lt_add h3 j.isLt⟩ :=
      Fin.ext (Nat.add_sub_cancel' h3).symm
    exact (congrArg tgt.regs hj).trans (sizeReg_eq_elim hinv hrel.size_eq hunused _)
  · have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
    let i : Fin r := ⟨j.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm r d ▸ h1)⟩
    let l : Fin d := ⟨j.val % d, Nat.mod_lt _ hd⟩
    have hj : j = asMultiLimb r d k i l := Fin.ext (Nat.div_add_mod' j.val d).symm
    refine (congrArg tgt.regs hj).trans ?_
    change tgt.regs (asMultiLimb r d k i l) = src.regs i / radix w₂ ^ l.val % radix w₂
    rw [← hrel.reg_eq i]
    exact (Nat.ofDigits_ofFn_div_mod _ (hrel.limbs_bounded i) l).symm
  · exact (congrArg tgt.regs (Fin.ext hb)).trans hscr.2.2.1
  · exact (congrArg tgt.regs (Fin.ext h2)).trans hrel.width_eq
  · dsimp only [multiRegs, multiScratchCount] at h3
    by_cases hc : j.val = r * d + 2
    · exact (congrArg tgt.regs (Fin.ext hc)).trans hscr.1
    · by_cases ho : j.val = r * d + 3
      · exact (congrArg tgt.regs (Fin.ext ho)).trans hscr.2.1
      · have hm : j.val - (r * d + 4) < multiScratchCount d := by
          dsimp only [multiScratchCount]
          omega
        have hj : j = asMultiScratch r d k ⟨j.val - (r * d + 4), hm⟩ := by
          apply Fin.ext
          simp only [asMultiScratch, asMultiEmbed, Fin.val_castAdd, multiScratch]
          omega
        exact (congrArg tgt.regs hj).trans (hscr.2.2.2 _)

end Cslib.WordRAM.WordSize.AddressSpace

end
