/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Overflow-Free Paged Bit-Slice Addressing

This module provides overflow-free Word-RAM bit-slice addressing (`PageSliceAddr`,
`pageSliceWordOff`, `pageSliceBitOff`, `pageSliceAddrProg`) for paged bit arenas whose total bit
capacity `pageIdx * pageBits + bitInPage` may exceed `2 ^ w` while total word capacity fits in
`w` bits, feeding `(a.base, (a.wordOff, a.bitOff))` directly into
`BitPackedArray.readBitSliceGenProg` and `BitPackedArray.writeBitSliceGenProg`.

## Main definitions

* `PageSliceAddr`, `pageSliceAddrWords`: 5-word page-slice descriptor.
* `PageSliceAddr.wordOff`, `PageSliceAddr.bitOff`, `PageSliceAddr.Valid`: word/bit offset
  projections and validity predicate.
* `pageSliceWordOff`, `pageSliceBitOff`, `pageSliceAddrProg`: overflow-free `(wOff, bOff)`
  computation for `(pageIdx, pageBits, bitInPage)`.

## Main results

* `pageSliceWordOff_eq_div`, `pageSliceBitOff_eq_mod`: exactness of overflow-free addressing.
* `realizesBounded_pageSliceAddr`: `RealizesBounded .exact` certificate for `pageSliceAddrProg`.

## Implementation notes

* `framedTriple_pageSliceAddr`: zero-cost `Memory.FramedTriple` specification for
  `pageSliceAddrProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure.Memory

/-! ## Section 1: Overflow-free paged bit-slice addressing -/

/-- Five-word descriptor for reading or writing a `width`-bit (`≤ w`) slice inside a paged bit
arena at word offset `pageWordOff` plus bit offset `bitInPage`. -/
structure PageSliceAddr where
  /-- Base word address of the bit arena. -/
  base : ℕ
  /-- Pre-scaled word offset from `base`. -/
  pageWordOff : ℕ
  /-- Bit offset relative to `base + pageWordOff`. -/
  bitInPage : ℕ
  /-- Slice width in bits (`≤ w`). -/
  width : ℕ
  /-- Machine word width in bits (`0 < w`). -/
  w : ℕ
  deriving DecidableEq, Repr

/-- Explicit 5-word encoding of `PageSliceAddr`. -/
word_enc_structure pageSliceAddrWords : PageSliceAddr where
  base : wordWords,
  pageWordOff : wordWords,
  bitInPage : wordWords,
  width : wordWords,
  w : wordWords

/-- Combined word offset `a.pageWordOff + a.bitInPage / a.w` relative to `a.base`. -/
@[expose, wram_arith] def PageSliceAddr.wordOff (a : PageSliceAddr) : ℕ :=
  a.pageWordOff + a.bitInPage / a.w

/-- Bit offset `a.bitInPage % a.w` within word `a.base + a.wordOff`. -/
@[expose, wram_arith] def PageSliceAddr.bitOff (a : PageSliceAddr) : ℕ :=
  a.bitInPage % a.w

/-- Validity predicate for `PageSliceAddr` against memory state `s`. -/
structure PageSliceAddr.Valid (a : PageSliceAddr) (s : Memory.State) : Prop where
  /-- Word width is positive. -/
  w_pos : 0 < a.w
  /-- Slice width fits in one word. -/
  width_le : a.width ≤ a.w
  /-- Both accessed words lie strictly below `s.frontier`. -/
  in_bounds : a.base + a.wordOff + 1 < s.frontier

/-- Overflow-free word offset equal to `(pageIdx * pageBits + bitInPage) / w`. -/
@[expose, wram_arith] def pageSliceWordOff (w pageBits pageIdx bitInPage : ℕ) : ℕ :=
  let prodR := (pageIdx % w) * (pageBits % w)
  let sumMod := prodR % w + bitInPage % w
  (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) + prodR / w +
    bitInPage / w + sumMod / w

/-- Overflow-free bit offset equal to `(pageIdx * pageBits + bitInPage) % w`. -/
@[expose, wram_arith] def pageSliceBitOff (w pageBits pageIdx bitInPage : ℕ) : ℕ :=
  (((pageIdx % w) * (pageBits % w)) % w + bitInPage % w) % w

private theorem pageIdx_mul_pageBits_decomp (w pageBits pageIdx : ℕ) :
    pageIdx * pageBits =
      ((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
        ((pageIdx % w) * (pageBits % w)) / w) * w +
      ((pageIdx % w) * (pageBits % w)) % w := by
  have h1 : pageIdx = (pageIdx / w) * w + pageIdx % w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h2 : pageBits = (pageBits / w) * w + pageBits % w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h3 : (pageIdx % w) * (pageBits % w) =
      (((pageIdx % w) * (pageBits % w)) / w) * w + ((pageIdx % w) * (pageBits % w)) % w := by
    rw [Nat.mul_comm _ w, Nat.div_add_mod]
  calc pageIdx * pageBits
      = ((pageIdx / w) * w + pageIdx % w) * pageBits := by rw [← h1]
    _ = (pageIdx / w) * pageBits * w + (pageIdx % w) * ((pageBits / w) * w + pageBits % w) := by
        conv_lhs => rw [Nat.add_mul]
        conv_lhs =>
          arg 2
          rw [h2]
        ring
    _ = (pageIdx / w) * pageBits * w + (pageIdx % w) * (pageBits / w) * w +
        ((pageIdx % w) * (pageBits % w)) := by ring
    _ = ((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w)) * w +
        ((((pageIdx % w) * (pageBits % w)) / w) * w +
          ((pageIdx % w) * (pageBits % w)) % w) := by
        rw [← h3]
        ring
    _ = _ := by ring

/-- Exact global bit identity `pageSliceWordOff * w + pageSliceBitOff =
pageIdx * pageBits + bitInPage`. -/
theorem pageSliceWordOff_mul_add_bitOff (w pageBits pageIdx bitInPage : ℕ) :
    pageSliceWordOff w pageBits pageIdx bitInPage * w +
      pageSliceBitOff w pageBits pageIdx bitInPage =
    pageIdx * pageBits + bitInPage := by
  unfold pageSliceWordOff pageSliceBitOff
  set prodR := (pageIdx % w) * (pageBits % w)
  set sumMod := prodR % w + bitInPage % w
  have hb : bitInPage = (bitInPage / w) * w + bitInPage % w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hs : sumMod = (sumMod / w) * w + sumMod % w := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hp := pageIdx_mul_pageBits_decomp w pageBits pageIdx
  calc ((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) + prodR / w +
        bitInPage / w + sumMod / w) * w + sumMod % w
      = (((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) + prodR / w) * w) +
          (bitInPage / w) * w + ((sumMod / w) * w + sumMod % w) := by ring
    _ = (((pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) + prodR / w) * w +
          prodR % w) + ((bitInPage / w) * w + bitInPage % w) := by
        rw [← hs]
        dsimp only [sumMod]
        ring
    _ = pageIdx * pageBits + bitInPage := by rw [← hp, ← hb]

/-- `pageSliceWordOff` equals `(pageIdx * pageBits + bitInPage) / w`. -/
theorem pageSliceWordOff_eq_div {w : ℕ} (hw : 0 < w)
    (pageBits pageIdx bitInPage : ℕ) :
    pageSliceWordOff w pageBits pageIdx bitInPage = (pageIdx * pageBits + bitInPage) / w := by
  rw [← pageSliceWordOff_mul_add_bitOff w]
  stride_omega [show pageSliceBitOff w pageBits pageIdx bitInPage < w from Nat.mod_lt _ hw]

/-- `pageSliceBitOff` equals `(pageIdx * pageBits + bitInPage) % w`. -/
theorem pageSliceBitOff_eq_mod {w : ℕ} (hw : 0 < w)
    (pageBits pageIdx bitInPage : ℕ) :
    pageSliceBitOff w pageBits pageIdx bitInPage = (pageIdx * pageBits + bitInPage) % w := by
  rw [← pageSliceWordOff_mul_add_bitOff w]
  stride_omega [show pageSliceBitOff w pageBits pageIdx bitInPage < w from Nat.mod_lt _ hw]

/-- Overflow-free Word-RAM program computing `PageSliceAddr` from
`((base, (pageBits, pageIdx)), (bitInPage, (width, w)))`. -/
@[expose] def pageSliceAddrProg : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) → Memory.Prog PageSliceAddr
  | ((base, (pageBits, pageIdx)), (bitInPage, (width, w))) => do
    let qp ← pure (pageBits / w)
    let rp ← pure (pageBits % w)
    let qid ← pure (pageIdx / w)
    let rid ← pure (pageIdx % w)
    let prodR ← pure (rid * rp)
    let qb ← pure (bitInPage / w)
    let rb ← pure (bitInPage % w)
    let sumMod ← pure (prodR % w + rb)
    let wOff ← pure (qid * pageBits + rid * qp + prodR / w + qb + sumMod / w)
    let bOff ← pure (sumMod % w)
    pure ⟨base, wOff, bOff, width, w⟩

/-- Precondition for `pageSliceAddrProg`: `2 ≤ w` and the resulting word offset fits in `w`. -/
@[expose] def PageSliceCoordPre (w : ℕ) :
    (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | ((_, (pageBits, pageIdx)), (bitInPage, (_, wVal))), _ =>
    w = wVal ∧ 2 ≤ w ∧ Fits w (pageSliceWordOff w pageBits pageIdx bitInPage)

/-- `pageSliceAddrProg` leaves memory unchanged at zero memory cost. -/
theorem clientState_pageSliceAddrProg (d : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    (Memory.spec 0).clientState s (pageSliceAddrProg d) = s := by
  rcases d with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rfl

/-- `pageSliceAddrProg` returns the pure `PageSliceAddr` with `pageSliceWordOff` and
`pageSliceBitOff`. -/
@[simp] theorem clientResult_pageSliceAddrProg (base pageBits pageIdx bitInPage width w : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (pageSliceAddrProg ((base, (pageBits, pageIdx)), (bitInPage, (width, w)))) =
      ⟨base, pageSliceWordOff w pageBits pageIdx bitInPage,
        pageSliceBitOff w pageBits pageIdx bitInPage, width, w⟩ := rfl

/-- Framed zero-cost specification of `pageSliceAddrProg`. -/
theorem framedTriple_pageSliceAddr {w base pageBits pageIdx bitInPage width wVal : ℕ}
    {s : Memory.State} :
    Memory.FramedTriple w s
      (pageSliceAddrProg ((base, (pageBits, pageIdx)), (bitInPage, (width, wVal)))) 0 ∅
      fun res s' => s' = s ∧ res = ⟨base, pageSliceWordOff wVal pageBits pageIdx bitInPage,
        pageSliceBitOff wVal pageBits pageIdx bitInPage, width, wVal⟩ := by
  unfold pageSliceAddrProg
  simp only [pure_bind]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem pageSliceCoord_arith {w : ℕ} (hw2 : 2 ≤ w) {pageBits pageIdx bitInPage : ℕ}
    (hfit : Fits w (pageSliceWordOff w pageBits pageIdx bitInPage)) :
    (pageIdx % w) * (pageBits % w) < 2 ^ w ∧
      ((pageIdx % w) * (pageBits % w)) % w + bitInPage % w < 2 ^ w ∧
      (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
        ((pageIdx % w) * (pageBits % w)) / w + bitInPage / w < 2 ^ w ∧
      (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
        ((pageIdx % w) * (pageBits % w)) / w < 2 ^ w ∧
      (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) < 2 ^ w := by
  have hw : 0 < w := by omega
  have h1 : (pageIdx % w) * (pageBits % w) < 2 ^ w :=
    mod_mul_lt_two_pow hw (Nat.mod_lt _ hw).le pageIdx
  have h2w : 2 * w ≤ 2 ^ w := Nat.mul_le_pow (a := 2) (by decide) w
  have h2 : ((pageIdx % w) * (pageBits % w)) % w + bitInPage % w < 2 ^ w := by stride_omega
  have hwo : pageSliceWordOff w pageBits pageIdx bitInPage < 2 ^ w := hfit
  unfold pageSliceWordOff at hwo
  dsimp only at hwo
  have hlt3 : (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
      ((pageIdx % w) * (pageBits % w)) / w + bitInPage / w < 2 ^ w :=
    (Nat.le_add_right _ _).trans_lt hwo
  have hlt4 : (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) +
      ((pageIdx % w) * (pageBits % w)) / w < 2 ^ w :=
    (Nat.le_add_right _ _).trans_lt hlt3
  have hlt5 : (pageIdx / w) * pageBits + (pageIdx % w) * (pageBits / w) < 2 ^ w :=
    (Nat.le_add_right _ _).trans_lt hlt4
  exact ⟨h1, h2, hlt3, hlt4, hlt5⟩

/-- Frontier-bounded `RealizesBounded .exact` certificate for `pageSliceAddrProg`. -/
theorem realizesBounded_pageSliceAddr :
    RealizesBounded .exact pageSliceAddrProg
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)))) pageSliceAddrWords
      PageSliceCoordPre (fun _ _ => 0) := by
  realize
  all_goals (
    rcases d with ⟨⟨base, ⟨pageBits, pageIdx⟩⟩, ⟨bitInPage, ⟨width, wVal⟩⟩⟩
    obtain ⟨hwEq, hw2, hfit⟩ := h
    subst hwEq
    have har := pageSliceCoord_arith hw2 hfit
    have hw0 : w ≠ 0 := by omega
    have hwo : pageSliceWordOff w pageBits pageIdx bitInPage < 2 ^ w := hfit
    unfold pageSliceWordOff at hwo
    dsimp only at hwo
    try unfold Fits)
  all_goals first
    | exact hw0
    | exact har.1
    | exact har.2.1
    | omega

end Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

end
