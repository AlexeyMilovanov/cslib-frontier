/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SplitPairProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Unified 3-Mode Slot I/O Over Contiguous, Split, and Paged Pair Streams (`SlotIoProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations; it does not yet expose the top-level dictionary state
or query operations. It defines the unified 14-word `SlotIoLayout` descriptor (`slotIoLayoutWords`)
covering direct pair streams (`usePaged = 0, sideBit = 0`), incremental split-pair slides
(`usePaged = 0, sideBit ≠ 0`), and two-sided concurrent `PageArenaLayout` arenas (`usePaged ≠ 0`)
for the SOSA 2024 resizable dictionary ([BenderFarachColtonKuszmaulKuszmaul2024]).

All five operations (`slotIoReadProg`, `slotIoWriteProg`, `slotIoSwapProg`, `slotIoAppendProg`,
`slotIoPopBackProg`) are certified with `RealizesBounded .exact` (`¬ReadsWidth`),
`Memory.RWConfined`, and `Memory.FramedTriple` (`cost ≤ 18` read, `22` write, `80` swap, `1400`
append and pop-back).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SlotIoLayout`,
  `slotIoLayoutWords`, `directSlotIo`, `splitSlotIo`, `pagedSlotIo`,
  `SlotIoLayout.Valid`, `SlotIoLayout.ownedSet`, `SlotIoLayout.inFrontier`,
  `SlotIoLayout.StateInvWithSlack`, `SlotIoLayout.StateInv`, `SlotIoLayout.AppendCap`,
  `slotIoPairAt`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.slotIoReadProg`,
  `slotIoWriteProg`, `slotIoSwapProg`, `slotIoAppendProg`, `slotIoPopBackProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SlotIoLayout.congr_of_outside`,
  `SlotIoLayout.partner_congr_of_outside`, `SlotIoLayout.partner_trans`,
  `SlotIoLayout.partner_trans_add_one`, `SlotIoLayout.partner_trans_sub_one`,
  `SlotIoLayout.slack_eq_of_unperm_eq`, `SlotIoLayout.AppendCap.of_unperm_eq`,
  `SlotIoLayout.StateInvWithSlack.len_le_nCap`,
  `SlotIoLayout.StateInvWithSlack.lt_nCap_of_appendCap`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slotIoRead`,
  `rwConfined_slotIoReadProg`, `slotIoReadProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slotIoWrite`,
  `rwConfined_slotIoWriteProg`, `slotIoWriteProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slotIoSwap`,
  `rwConfined_slotIoSwapProg`, `slotIoSwapProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slotIoAppend`,
  `rwConfined_slotIoAppendProg`, `slotIoAppendProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slotIoPopBack`,
  `rwConfined_slotIoPopBackProg`, `slotIoPopBackProg_framedTriple`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: Unified `SlotIoLayout`, Constructors, Validity, and Regions -/

/-- Unified 3-mode 14-word slot I/O descriptor:
* `usePaged = 0, sideBit = 0`: direct contiguous `PairStreamCfg` at `pgL.itemBase`;
* `usePaged = 0, sideBit ≠ 0`: split `SplitPairCfg` with low slice `(offDir, qBits, vBits)`,
  high slice `(itemBase, offTail, vBits)`, and split cursor at `metaBase`;
* `usePaged ≠ 0`: side `decide (sideBit ≠ 0)` of concurrent two-sided `pgL`. -/
structure SlotIoLayout where
  /-- `0` for direct or split mode; nonzero for paged mode. -/
  usePaged : ℕ
  /-- Selector (`0` direct vs nonzero split when unpaged; side `false`/`true` when paged). -/
  sideBit : ℕ
  /-- Underlying 12-word `PageArenaLayout`. -/
  pgL : PageArenaLayout
  deriving DecidableEq

/-- Faithful 14-word register encoding of `SlotIoLayout`. -/
word_enc_structure slotIoLayoutWords : SlotIoLayout where
  usePaged : wordWords, sideBit : wordWords, pgL : encPageArenaLayout

instance : WordEncoding SlotIoLayout := ⟨14, slotIoLayoutWords⟩

namespace SlotIoLayout

/-- Boolean side selected by `L.sideBit` when `L.usePaged ≠ 0`. -/
@[expose] def side (L : SlotIoLayout) : Bool :=
  decide (L.sideBit ≠ 0)

private theorem sideBit_ite_eq (L : SlotIoLayout) :
    (if L.sideBit = 0 then 0 else 1) = if L.side then 1 else 0 := by
  unfold side
  by_cases hs : L.sideBit = 0 <;> simp [hs]

/-- Partner view selecting the opposite side `!L.side` of the same `PageArenaLayout`. -/
@[expose] def partner (L : SlotIoLayout) : SlotIoLayout :=
  { L with sideBit := if L.sideBit = 0 then 1 else 0 }

@[simp] theorem partner_usePaged (L : SlotIoLayout) : L.partner.usePaged = L.usePaged := rfl

@[simp] theorem partner_pgL (L : SlotIoLayout) : L.partner.pgL = L.pgL := rfl

@[simp] theorem partner_side (L : SlotIoLayout) : L.partner.side = !L.side := by
  unfold partner side
  by_cases h : L.sideBit = 0 <;> simp [h]

private theorem partner_side_ne (L : SlotIoLayout) : L.partner.side ≠ L.side := by
  rw [partner_side]
  cases L.side <;> decide

/-- `SplitPairCfg` view embedded in `L` when `L.usePaged = 0 ∧ L.sideBit ≠ 0`. -/
@[expose] def splitCfg (L : SlotIoLayout) : SplitPairCfg where
  baseLo := L.pgL.offDir
  qBitsLo := L.pgL.qBits
  vBitsLo := L.pgL.vBits
  baseHi := L.pgL.itemBase
  qBitsHi := L.pgL.offTail
  vBitsHi := L.pgL.vBits
  w := L.pgL.w

/-- Low-slice `PairStreamCfg` used for split slots `< mem L.pgL.metaBase`. -/
private def splitCfgLo (L : SlotIoLayout) : PairStreamCfg where
  itemBase := L.pgL.offDir
  qBits := L.pgL.qBits
  vBits := L.pgL.vBits
  w := L.pgL.w

/-- High-slice `PairStreamCfg` used for split slots `≥ mem L.pgL.metaBase`. -/
private def splitCfgHi (L : SlotIoLayout) : PairStreamCfg where
  itemBase := L.pgL.itemBase
  qBits := L.pgL.offTail
  vBits := L.pgL.vBits
  w := L.pgL.w

/-- Word set owned by `L`. -/
@[expose] def ownedSet (L : SlotIoLayout) : Set ℕ :=
  if L.usePaged = 0 then
    if L.sideBit = 0 then
      L.pgL.itemSet
    else
      {L.pgL.metaBase} ∪
        Set.Ico L.pgL.offDir
          (L.pgL.offDir + packedWords L.pgL.nCap (L.pgL.qBits + L.pgL.vBits) L.pgL.w) ∪
        Set.Ico L.pgL.itemBase
          (L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.offTail + L.pgL.vBits) L.pgL.w)
  else
    L.pgL.ownedSet

/-- Frontier upper-bound predicate for `L`. -/
@[expose] def inFrontier (L : SlotIoLayout) (frontier : ℕ) : Prop :=
  if L.usePaged = 0 then
    if L.sideBit = 0 then
      L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.qBits + L.pgL.vBits) L.pgL.w ≤ frontier
    else
      L.pgL.metaBase < frontier ∧
      L.pgL.offDir + packedWords L.pgL.nCap (L.pgL.qBits + L.pgL.vBits) L.pgL.w ≤ frontier ∧
      L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.offTail + L.pgL.vBits) L.pgL.w ≤ frontier
  else
    L.pgL.inFrontier frontier

/-- Static width and layout validity predicate for `SlotIoLayout`. -/
structure Valid (L : SlotIoLayout) (w : ℕ) : Prop where
  /-- Machine word width is positive. -/
  hw : 0 < w
  /-- Underlying `PageArenaLayout` matches `w`. -/
  hwEq : w = L.pgL.w
  /-- Quotient bit-width fits in `w`. -/
  hqBits : L.pgL.qBits ≤ w
  /-- Value bit-width fits in `w`. -/
  hvBits : L.pgL.vBits ≤ w
  /-- Split-mode bit-width and low/high base separation bounds (`baseLo + 2 ≤ baseHi`). -/
  hsplit : L.usePaged = 0 → L.sideBit ≠ 0 →
    L.pgL.qBits ≤ L.pgL.offTail ∧ L.pgL.offTail ≤ w ∧
    L.pgL.metaBase < L.pgL.offDir ∧
    L.pgL.offDir + 2 ≤ L.pgL.itemBase
  /-- Paged-mode validity delegates to `L.pgL.Valid w`. -/
  hpaged : L.usePaged ≠ 0 → L.pgL.Valid w

theorem inFrontier.mem_owned_lt {L : SlotIoLayout} {fr a : ℕ}
    (hf : L.inFrontier fr) (ha : a ∈ L.ownedSet) : a < fr := by
  unfold inFrontier at hf
  unfold ownedSet at ha
  split_ifs at hf ha with h0 hs
  · simp only [PageArenaLayout.itemSet, Set.mem_Ico] at ha
    omega
  · rcases ha with (hm | hlo) | hhi
    · rw [Set.mem_singleton_iff] at hm
      omega
    · simp only [Set.mem_Ico] at hlo
      omega
    · simp only [Set.mem_Ico] at hhi
      omega
  · exact hf.mem_owned_lt ha

theorem inFrontier.of_split {L : SlotIoLayout} {w fr : ℕ} (hv : L.Valid w)
    (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0)
    (hhi : L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.offTail + L.pgL.vBits) L.pgL.w ≤ fr) :
    L.inFrontier fr := by
  obtain ⟨hq_ot, _, hmb, hod⟩ := hv.hsplit h0 hs
  have hpw := packedWords_mono (le_refl L.pgL.nCap) (Nat.add_le_add_right hq_ot L.pgL.vBits)
    (w := L.pgL.w)
  have hle : L.pgL.itemBase ≤
      L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.offTail + L.pgL.vBits) L.pgL.w :=
    Nat.le_add_right _ _
  unfold inFrontier
  rw [ite_eq_left h0, ite_eq_right hs]
  exact ⟨by omega, by omega, hhi⟩

/-- Dynamic invariant with `PageUnpermState` drift slack `slack` coupling `L` to `len` live
virtual slots. -/
@[expose] def StateInvWithSlack (L : SlotIoLayout) (mem : ℕ → ℕ) (len slack : ℕ) : Prop :=
  if L.usePaged = 0 then
    len ≤ L.pgL.nCap
  else
    let u := extractPageUnperm L.pgL mem
    u.InvWithSlack slack ∧
    u.st.pageSize = L.pgL.pgB ∧
    u.st.totalItems ≤ L.pgL.nCap ∧
    u.st.virtLen L.side = len ∧
    (0 < u.cleanPhase → L.side = true) ∧
    u.cleanPhase < 4

/-- Resting dynamic invariant (`slack = 0`) coupling `L` to `len` live virtual slots. -/
abbrev StateInv (L : SlotIoLayout) (mem : ℕ → ℕ) (len : ℕ) : Prop :=
  L.StateInvWithSlack mem len 0

theorem StateInvWithSlack.mono {L : SlotIoLayout} {mem : ℕ → ℕ} {len s₁ s₂ : ℕ}
    (h : L.StateInvWithSlack mem len s₁) (hle : s₁ ≤ s₂) (hs₂ : s₂ ≤ 24) :
    L.StateInvWithSlack mem len s₂ := by
  unfold StateInvWithSlack at h ⊢
  split_ifs at h ⊢
  · exact h
  · exact ⟨h.1.mono hle hs₂, h.2⟩

/-- Capacity room to append one slot to `L` at virtual length `len`. -/
@[expose] def AppendCap (L : SlotIoLayout) (mem : ℕ → ℕ) (len : ℕ) : Prop :=
  if L.usePaged = 0 then len + 1 ≤ L.pgL.nCap
  else (extractPagePair L.pgL mem).totalItems + 1 ≤ L.pgL.nCap

end SlotIoLayout

/-- Construct a direct contiguous-array `SlotIoLayout`. -/
@[expose] def directSlotIo (w qBits vBits nCap itemBase : ℕ) : SlotIoLayout :=
  ⟨0, 0, ⟨w, qBits, vBits, 0, 0, 0, nCap, 0, 0, 0, 0, itemBase⟩⟩

/-- Construct an incremental split-pair `SlotIoLayout` with low slice `(baseLo, qBits, vBits)`
for slots `< mem splitAddr` and high slice `(baseHi, qBitsHi, vBits)` for slots `≥ mem splitAddr`,
masking high-slice quotient reads down to `qBits ≤ qBitsHi` bits. -/
@[expose] def splitSlotIo (w qBits vBits qBitsHi nCap baseLo baseHi splitAddr : ℕ) :
    SlotIoLayout :=
  ⟨0, 1, ⟨w, qBits, vBits, 0, 0, 0, nCap, splitAddr, 0, baseLo, qBitsHi, baseHi⟩⟩

/-- Construct a two-sided paged `SlotIoLayout` on side `decide (sideBit ≠ 0)` of `pgL`. -/
@[expose] def pagedSlotIo (sideBit : ℕ) (pgL : PageArenaLayout) : SlotIoLayout :=
  ⟨1, sideBit, pgL⟩

/-- Logical `(quotient, value)` pair at virtual index `idx` of `L`. -/
@[expose] def slotIoPairAt (L : SlotIoLayout) (mem : ℕ → ℕ) (idx : ℕ) : ℕ × ℕ :=
  if L.usePaged = 0 then
    if L.sideBit = 0 then
      arenaPairAt L.pgL mem idx
    else
      let p := splitPairRead L.splitCfg (mem L.pgL.metaBase) mem idx
      (p.1 % 2 ^ L.pgL.qBits, p.2)
  else
    (extractPageUnperm L.pgL mem).virtAt (arenaPairAt L.pgL mem) L.side idx

theorem slotIoPairAt_bounds {L : SlotIoLayout} (mem : ℕ → ℕ) (idx : ℕ) :
    (slotIoPairAt L mem idx).1 < 2 ^ L.pgL.qBits ∧
    (slotIoPairAt L mem idx).2 < 2 ^ L.pgL.vBits := by
  unfold slotIoPairAt PageUnpermState.virtAt arenaPairAt
  split_ifs with h0 hs
  · exact ⟨pairQuotAt_lt .., pairValAt_lt ..⟩
  · refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    unfold splitPairRead SlotIoLayout.splitCfg
    split_ifs <;> exact pairValAt_lt ..
  · exact ⟨pairQuotAt_lt .., pairValAt_lt ..⟩

private theorem pairAt_congr_ico {base qB vB w n idx : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hw : 0 < w) (hidx : idx < n)
    (heq : ∀ a ∈ Set.Ico base (base + packedWords n (qB + vB) w), m₂ a = m₁ a) :
    pairQuotAt base qB vB w m₂ idx = pairQuotAt base qB vB w m₁ idx ∧
    pairValAt base qB vB w m₂ idx = pairValAt base qB vB w m₁ idx := by
  have hq := wOffQ_add_one_lt_packedWords (n := n) (q_bits := qB) (v_bits := vB) hw hidx
  have hv := wOffV_add_one_lt_packedWords (n := n) (q_bits := qB) (v_bits := vB) hw hidx
  have hle : wOffQ qB vB w idx ≤ wOffV qB vB w idx := Nat.le_add_right _ _
  unfold pairQuotAt pairValAt readBitSlice
  dsimp only
  exact ⟨by rw [heq _ ⟨by omega, by omega⟩, heq _ ⟨by omega, by omega⟩],
    by rw [heq _ ⟨by omega, by omega⟩, heq _ ⟨by omega, by omega⟩]⟩

/-- Any memory agreeing with `mem₁` on `L.ownedSet` preserves `StateInvWithSlack` and all
virtual pairs `slotIoPairAt L · idx` for `idx < len`. -/
theorem SlotIoLayout.congr_of_outside {L : SlotIoLayout} {len slack : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hw : 0 < L.pgL.w) (hinv : L.StateInvWithSlack mem₁ len slack)
    (heq : ∀ a ∈ L.ownedSet, mem₂ a = mem₁ a) :
    L.StateInvWithSlack mem₂ len slack ∧
    ∀ idx < len, slotIoPairAt L mem₂ idx = slotIoPairAt L mem₁ idx := by
  by_cases h0 : L.usePaged = 0
  · simp only [StateInvWithSlack, ownedSet, h0, ↓reduceIte] at hinv heq ⊢
    refine ⟨hinv, fun idx hidx => ?_⟩
    unfold slotIoPairAt
    rw [ite_eq_left h0, ite_eq_left h0]
    by_cases hs : L.sideBit = 0
    · simp only [hs, ↓reduceIte] at heq ⊢
      exact arenaPairAt_congr hw (fun a ha => heq a ha) (hidx.trans_le hinv)
    · simp only [hs, ↓reduceIte] at heq ⊢
      rw [heq _ (Or.inl (Or.inl rfl))]
      unfold splitPairRead splitCfg
      dsimp only
      by_cases hsp : idx < mem₁ L.pgL.metaBase
      · rw [ite_eq_left hsp, ite_eq_left hsp]
        have ⟨hq, hv⟩ := pairAt_congr_ico hw (hidx.trans_le hinv)
          fun a ha => heq a (Or.inl (Or.inr ha))
        rw [hq, hv]
      · rw [ite_eq_right hsp, ite_eq_right hsp]
        have ⟨hq, hv⟩ := pairAt_congr_ico hw (hidx.trans_le hinv)
          fun a ha => heq a (Or.inr ha)
        rw [hq, hv]
  · simp only [StateInvWithSlack, ownedSet, h0, ↓reduceIte] at hinv heq ⊢
    have hu := extractPageUnperm_congr hw fun a ha => heq a (Or.inl ha)
    refine ⟨by
      rw [hu]
      exact hinv, fun idx hidx => ?_⟩
    unfold slotIoPairAt
    rw [ite_eq_right h0, ite_eq_right h0, hu]
    obtain ⟨hi, _, hti, hvl, _, _⟩ := hinv
    have hp_lt := (hi.toPhys_lt (hvl.symm ▸ hidx)).trans_le hti
    exact arenaPairAt_congr hw (fun a ha => heq a (Or.inr ha)) hp_lt

/-- Any active virtual prefix length `len` under `L.StateInvWithSlack mem len slack` satisfies
`len ≤ L.pgL.nCap`. -/
theorem SlotIoLayout.StateInvWithSlack.len_le_nCap {L : SlotIoLayout} {mem : ℕ → ℕ}
    {len slack : ℕ} (h : L.StateInvWithSlack mem len slack) : len ≤ L.pgL.nCap := by
  unfold SlotIoLayout.StateInvWithSlack at h
  split_ifs at h
  · exact h
  · refine le_trans ?_ h.2.2.1
    rw [← h.2.2.2.1]
    cases L.side <;> simp only [PagePairState.totalItems] <;> omega

/-- Any active virtual prefix length `len` with `L.StateInvWithSlack mem len slack` and
`L.AppendCap mem len` satisfies `len < L.pgL.nCap`. -/
theorem SlotIoLayout.StateInvWithSlack.lt_nCap_of_appendCap {L : SlotIoLayout} {mem : ℕ → ℕ}
    {len slack : ℕ} (h : L.StateInvWithSlack mem len slack) (hcap : L.AppendCap mem len) :
    len < L.pgL.nCap := by
  unfold SlotIoLayout.StateInvWithSlack at h
  unfold SlotIoLayout.AppendCap at hcap
  split_ifs at h hcap
  · exact hcap
  · refine lt_of_le_of_lt ?_ hcap
    rw [← h.2.2.2.1]
    cases L.side <;> simp only [PagePairState.totalItems, extractPageUnperm] <;> omega

/-- When `L.usePaged ≠ 0`, preserving `L.ownedSet` leaves `extractPageUnperm L.pgL` and all live
partner pairs `slotIoPairAt L.partner · idx` unchanged. -/
theorem SlotIoLayout.partner_congr_of_outside {L : SlotIoLayout} {len slack : ℕ}
    {mem₁ mem₂ : ℕ → ℕ} (hw : 0 < L.pgL.w) (hinv : L.StateInvWithSlack mem₁ len slack)
    (heq : ∀ a ∈ L.ownedSet, mem₂ a = mem₁ a) (hnz : L.usePaged ≠ 0) :
    extractPageUnperm L.pgL mem₂ = extractPageUnperm L.pgL mem₁ ∧
    ∀ idx < (extractPagePair L.pgL mem₁).virtLen L.partner.side,
      slotIoPairAt L.partner mem₂ idx = slotIoPairAt L.partner mem₁ idx := by
  have hown_pg : ∀ a ∈ L.pgL.ownedSet, mem₂ a = mem₁ a := fun a ha => by
    apply heq a
    unfold SlotIoLayout.ownedSet
    rwa [ite_eq_right hnz]
  have hu_eq : extractPageUnperm L.pgL mem₂ = extractPageUnperm L.pgL mem₁ :=
    extractPageUnperm_congr hw fun a ha => hown_pg a (Or.inl ha)
  refine ⟨hu_eq, fun idx hidx => ?_⟩
  simp only [SlotIoLayout.StateInvWithSlack, hnz, ↓reduceIte] at hinv
  have hp_lt : (extractPageUnperm L.pgL mem₁).toPhys L.partner.side idx < L.pgL.nCap :=
    (hinv.1.toPhys_lt hidx).trans_le hinv.2.2.1
  unfold slotIoPairAt
  have hp_nz : L.partner.usePaged ≠ 0 := hnz
  rw [ite_eq_right hp_nz, ite_eq_right hp_nz, SlotIoLayout.partner_pgL, hu_eq]
  exact arenaPairAt_congr hw (fun a ha => hown_pg a (Or.inr ha)) hp_lt

/-- Compose two partner-preservation witnesses along `m₀ → m₁ → m₂` when `L.usePaged ≠ 0`. -/
theorem SlotIoLayout.partner_trans {L : SlotIoLayout} {m₀ m₁ m₂ : ℕ → ℕ}
    (h1 : extractPageUnperm L.pgL m₁ = extractPageUnperm L.pgL m₀ ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₁ idx = slotIoPairAt L.partner m₀ idx)
    (h2 : extractPageUnperm L.pgL m₂ = extractPageUnperm L.pgL m₁ ∧
      ∀ idx < (extractPagePair L.pgL m₁).virtLen L.partner.side,
        slotIoPairAt L.partner m₂ idx = slotIoPairAt L.partner m₁ idx) :
    extractPageUnperm L.pgL m₂ = extractPageUnperm L.pgL m₀ ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₂ idx = slotIoPairAt L.partner m₀ idx :=
  ⟨h2.1.trans h1.1, fun idx hi =>
    (h2.2 idx ((congrArg (fun u => u.st.virtLen L.partner.side) h1.1).symm ▸ hi)).trans
      (h1.2 idx hi)⟩

/-- Any memory transition preserving `extractPageUnperm L.pgL` when `L.usePaged ≠ 0` preserves
the paged clean-phase slack choice (`0` vs `24`). -/
theorem SlotIoLayout.slack_eq_of_unperm_eq {L : SlotIoLayout} {m₀ m₁ : ℕ → ℕ}
    (h : L.usePaged ≠ 0 → extractPageUnperm L.pgL m₁ = extractPageUnperm L.pgL m₀) :
    (if L.usePaged = 0 ∨ (extractPageUnperm L.pgL m₁).cleanPhase = 0 then 0 else 24) =
      if L.usePaged = 0 ∨ (extractPageUnperm L.pgL m₀).cleanPhase = 0 then 0 else 24 := by
  by_cases h0 : L.usePaged = 0
  · simp only [h0, true_or, ↓reduceIte]
  · simp only [h0, false_or, h h0]

/-- Transfer `SlotIoLayout.AppendCap` across equal virtual lengths and equal page-unpermutation
states. -/
theorem SlotIoLayout.AppendCap.of_unperm_eq {L : SlotIoLayout} {m₀ m₁ : ℕ → ℕ} {len₀ len₁ : ℕ}
    (hcap : L.AppendCap m₀ len₀) (hlen : len₁ = len₀)
    (hpg : L.usePaged ≠ 0 → extractPageUnperm L.pgL m₁ = extractPageUnperm L.pgL m₀) :
    L.AppendCap m₁ len₁ := by
  by_cases h0 : L.usePaged = 0
  · simpa only [SlotIoLayout.AppendCap, h0, ↓reduceIte, hlen] using hcap
  · have hst : extractPagePair L.pgL m₁ = extractPagePair L.pgL m₀ :=
      congrArg PageUnpermState.st (hpg h0)
    simpa only [SlotIoLayout.AppendCap, h0, ↓reduceIte, hst] using hcap

private theorem partner_trans_rel {L : SlotIoLayout} {P : ℕ → ℕ → Prop} {m₀ m₁ m₂ m₃ : ℕ → ℕ}
    (h1 : extractPageUnperm L.pgL m₁ = extractPageUnperm L.pgL m₀ ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₁ idx = slotIoPairAt L.partner m₀ idx)
    (h2 : (extractPagePair L.pgL m₂).virtLen L.partner.side =
        (extractPagePair L.pgL m₁).virtLen L.partner.side ∧
      P (extractPagePair L.pgL m₂).totalItems (extractPagePair L.pgL m₁).totalItems ∧
      ∀ idx < (extractPagePair L.pgL m₁).virtLen L.partner.side,
        slotIoPairAt L.partner m₂ idx = slotIoPairAt L.partner m₁ idx)
    (h3 : extractPageUnperm L.pgL m₃ = extractPageUnperm L.pgL m₂ ∧
      ∀ idx < (extractPagePair L.pgL m₂).virtLen L.partner.side,
        slotIoPairAt L.partner m₃ idx = slotIoPairAt L.partner m₂ idx) :
    (extractPagePair L.pgL m₃).virtLen L.partner.side =
        (extractPagePair L.pgL m₀).virtLen L.partner.side ∧
      P (extractPagePair L.pgL m₃).totalItems (extractPagePair L.pgL m₀).totalItems ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₃ idx = slotIoPairAt L.partner m₀ idx := by
  have hst₁ : extractPagePair L.pgL m₁ = extractPagePair L.pgL m₀ :=
    congrArg PageUnpermState.st h1.1
  have hst₃ : extractPagePair L.pgL m₃ = extractPagePair L.pgL m₂ :=
    congrArg PageUnpermState.st h3.1
  refine ⟨?_, ?_, fun idx hidx => ?_⟩
  · rw [hst₃, h2.1, hst₁]
  · rw [hst₃, ← hst₁]
    exact h2.2.1
  exact (h3.2 idx (h2.1.symm ▸ hst₁.symm ▸ hidx)).trans
    ((h2.2.2 idx (hst₁.symm ▸ hidx)).trans (h1.2 idx hidx))

/-- Compose a no-op partner step `m₀ → m₁`, a `+1` append partner step `m₁ → m₂`, and a no-op
partner step `m₂ → m₃` when `L.usePaged ≠ 0`. -/
theorem SlotIoLayout.partner_trans_add_one {L : SlotIoLayout} {m₀ m₁ m₂ m₃ : ℕ → ℕ}
    (h1 : extractPageUnperm L.pgL m₁ = extractPageUnperm L.pgL m₀ ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₁ idx = slotIoPairAt L.partner m₀ idx)
    (h2 : (extractPagePair L.pgL m₂).virtLen L.partner.side =
        (extractPagePair L.pgL m₁).virtLen L.partner.side ∧
      (extractPagePair L.pgL m₂).totalItems = (extractPagePair L.pgL m₁).totalItems + 1 ∧
      ∀ idx < (extractPagePair L.pgL m₁).virtLen L.partner.side,
        slotIoPairAt L.partner m₂ idx = slotIoPairAt L.partner m₁ idx)
    (h3 : extractPageUnperm L.pgL m₃ = extractPageUnperm L.pgL m₂ ∧
      ∀ idx < (extractPagePair L.pgL m₂).virtLen L.partner.side,
        slotIoPairAt L.partner m₃ idx = slotIoPairAt L.partner m₂ idx) :
    (extractPagePair L.pgL m₃).virtLen L.partner.side =
        (extractPagePair L.pgL m₀).virtLen L.partner.side ∧
      (extractPagePair L.pgL m₃).totalItems = (extractPagePair L.pgL m₀).totalItems + 1 ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₃ idx = slotIoPairAt L.partner m₀ idx :=
  partner_trans_rel (P := fun a b => a = b + 1) h1 h2 h3

/-- Compose a no-op partner step `m₀ → m₁`, a `-1` pop partner step `m₁ → m₂`, and an
outside-`L.ownedSet` step `m₂ → m₃` when `L.usePaged ≠ 0`. -/
theorem SlotIoLayout.partner_trans_sub_one {L : SlotIoLayout} {len slack' : ℕ}
    {m₀ m₁ m₂ m₃ : ℕ → ℕ} (hw : 0 < L.pgL.w) (hio₂ : L.StateInvWithSlack m₂ len slack')
    (hioEq : ∀ a ∈ L.ownedSet, m₃ a = m₂ a) (hnz : L.usePaged ≠ 0)
    (h1 : extractPageUnperm L.pgL m₁ = extractPageUnperm L.pgL m₀ ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₁ idx = slotIoPairAt L.partner m₀ idx)
    (h2 : (extractPagePair L.pgL m₂).virtLen L.partner.side =
        (extractPagePair L.pgL m₁).virtLen L.partner.side ∧
      (extractPagePair L.pgL m₂).totalItems + 1 = (extractPagePair L.pgL m₁).totalItems ∧
      ∀ idx < (extractPagePair L.pgL m₁).virtLen L.partner.side,
        slotIoPairAt L.partner m₂ idx = slotIoPairAt L.partner m₁ idx) :
    (extractPagePair L.pgL m₃).virtLen L.partner.side =
        (extractPagePair L.pgL m₀).virtLen L.partner.side ∧
      (extractPagePair L.pgL m₃).totalItems + 1 = (extractPagePair L.pgL m₀).totalItems ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₃ idx = slotIoPairAt L.partner m₀ idx :=
  partner_trans_rel (P := fun a b => a + 1 = b) h1 h2
    (L.partner_congr_of_outside hw hio₂ hioEq hnz)

/-! ## Section 2: `slotIoReadProg` and `slotIoWriteProg` -/

/-- Read `(q, v)` at virtual index `idx` from `L : SlotIoLayout` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 18`). -/
def slotIoReadProg : SlotIoLayout × ℕ → Memory.Prog (ℕ × ℕ)
  | (L, idx) =>
    if L.usePaged = 0 then
      if idx < L.pgL.nCap then
        if L.sideBit = 0 then
          readPairGenProg (L.pgL.pairCfg, idx)
        else do
          let sp ← Memory.read L.pgL.metaBase
          if idx < sp then
            readPairGenProg (L.splitCfgLo, idx)
          else do
            let p ← readPairGenProg (L.splitCfgHi, idx)
            if L.pgL.qBits < L.pgL.w then
              let mask ← pure ((1 <<< L.pgL.qBits) - 1)
              pure (p.1 &&& mask, p.2)
            else
              pure p
      else
        pure (0, 0)
    else
      pageReadVirtBoundedProg (L.pgL, (if L.sideBit = 0 then 0 else 1, idx))

private theorem rwConfined_slotIoRead_split {L : SlotIoLayout} {idx : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.pgL.w) (hidx : idx < L.pgL.nCap) (hR : L.ownedSet ⊆ R)
    (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0) :
    Memory.RWConfined R ∅ s (do
      let sp ← Memory.read L.pgL.metaBase
      if idx < sp then readPairGenProg (L.splitCfgLo, idx)
      else do
        let p ← readPairGenProg (L.splitCfgHi, idx)
        if L.pgL.qBits < L.pgL.w then
          let mask ← pure ((1 <<< L.pgL.qBits) - 1)
          pure (p.1 &&& mask, p.2)
        else pure p) := by
  have hmR : L.pgL.metaBase ∈ R := by
    apply hR
    simp [SlotIoLayout.ownedSet, h0, hs]
  refine Memory.RWConfined.read_bind hmR (Memory.RWConfined.ite (fun _ => ?_) (fun _ => ?_))
  · refine rwConfined_readPairGen hw hidx fun a ha => hR ?_
    simp only [SlotIoLayout.ownedSet, h0, ↓reduceIte, hs]
    exact Or.inl (Or.inr ha)
  · refine Memory.RWConfined.bind_same (rwConfined_readPairGen hw hidx fun a ha => hR ?_) ?_
    · simp only [SlotIoLayout.ownedSet, h0, ↓reduceIte, hs]
      exact Or.inr ha
    · exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _)
        (fun _ => Memory.RWConfined.pure _)

theorem rwConfined_slotIoReadProg {L : SlotIoLayout} {idx : ℕ} {R : Set ℕ} {s : Memory.State}
    (hw : 0 < L.pgL.w) (hR : L.ownedSet ⊆ R) :
    Memory.RWConfined R ∅ s (slotIoReadProg (L, idx)) := by
  unfold slotIoReadProg
  dsimp only
  by_cases h0 : L.usePaged = 0
  · rw [ite_eq_left h0]
    refine Memory.RWConfined.ite (fun hidx => ?_) (fun _ => Memory.RWConfined.pure _)
    by_cases hs : L.sideBit = 0
    · rw [ite_eq_left hs]
      exact rwConfined_readPairGen hw hidx fun a ha => hR (by
        simp only [SlotIoLayout.ownedSet, h0, ↓reduceIte, hs]
        exact ha)
    · rw [ite_eq_right hs]
      exact rwConfined_slotIoRead_split hw hidx hR h0 hs
  · rw [ite_eq_right h0]
    exact rwConfined_pageReadVirtBoundedProg hw fun a ha => hR (by
      simp only [SlotIoLayout.ownedSet, h0, ↓reduceIte]
      exact ha)

private theorem readPairPre_split_of_bounds {L : SlotIoLayout} {w idx : ℕ} {s : Memory.State}
    (base qB : ℕ) (hv : L.Valid w) (hq_fit : qB ≤ w)
    (hfr_b : base + packedWords L.pgL.nCap (qB + L.pgL.vBits) L.pgL.w ≤ s.frontier)
    (hidx : idx < L.pgL.nCap) :
    ReadPairPre w (⟨base, qB, L.pgL.vBits, L.pgL.w⟩, idx) s := by
  have hw := hv.hwEq ▸ hv.hw
  have hlt := wOffV_add_one_lt_packedWords (n := L.pgL.nCap) (q_bits := qB)
    (v_bits := L.pgL.vBits) hw hidx
  refine ⟨hv.hw, hv.hwEq, hq_fit, hv.hvBits, ?_⟩
  dsimp only
  rw [hv.hwEq]
  omega

private theorem readPairPre_pairCfg {L : SlotIoLayout} {w idx : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (h0 : L.usePaged = 0) (hs : L.sideBit = 0)
    (hidx : idx < L.pgL.nCap) : ReadPairPre w (L.pgL.pairCfg, idx) s :=
  readPairPre_split_of_bounds L.pgL.itemBase L.pgL.qBits hv hv.hqBits
    (by simpa [SlotIoLayout.inFrontier, h0, hs] using hfr) hidx

private theorem inFrontier_split_elim {L : SlotIoLayout} {fr : ℕ}
    (hfr : L.inFrontier fr) (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0) :
    L.pgL.metaBase < fr ∧
    L.pgL.offDir + packedWords L.pgL.nCap (L.pgL.qBits + L.pgL.vBits) L.pgL.w ≤ fr ∧
    L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.offTail + L.pgL.vBits) L.pgL.w ≤ fr := by
  simpa [SlotIoLayout.inFrontier, h0, hs] using hfr

private theorem readPairPre_splitLo {L : SlotIoLayout} {w idx : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0)
    (hidx : idx < L.pgL.nCap) : ReadPairPre w (L.splitCfgLo, idx) s :=
  readPairPre_split_of_bounds L.pgL.offDir L.pgL.qBits hv hv.hqBits
    (inFrontier_split_elim hfr h0 hs).2.1 hidx

private theorem readPairPre_splitHi {L : SlotIoLayout} {w idx : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0)
    (hidx : idx < L.pgL.nCap) : ReadPairPre w (L.splitCfgHi, idx) s :=
  readPairPre_split_of_bounds L.pgL.itemBase L.pgL.offTail hv (hv.hsplit h0 hs).2.1
    (inFrontier_split_elim hfr h0 hs).2.2 hidx

theorem realizesBounded_slotIoRead :
    RealizesBounded .exact slotIoReadProg
      (WordEncoding.encode (α := SlotIoLayout × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrp := realizesBounded_readPairGen
  have hrv := realizesBounded_pageReadVirt
  realize
  all_goals (
    rcases d with ⟨L, idx⟩
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw
    dsimp only [Fits] at *
    first
    | exact readPairPre_pairCfg hv hfr ‹_› ‹_› ‹_›
    | exact readPairPre_splitLo hv hfr ‹_› ‹_› ‹_›
    | exact readPairPre_splitHi hv hfr ‹_› ‹_› ‹_›
    | exact hv.hpaged ‹_›
    | exact (by simpa [SlotIoLayout.inFrontier, ‹L.usePaged ≠ 0›] using hfr)
    | exact Nat.one_lt_two_pow hw.ne'
    | (simp only [Nat.shiftLeft_eq, one_mul]
       exact Nat.one_le_two_pow)
    | (have h2q : 2 ^ L.pgL.qBits < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two (hv.hwEq ▸ ‹_›)
       have h1 : 1 ≤ 2 ^ L.pgL.qBits := Nat.one_le_two_pow
       simp only [Nat.shiftLeft_eq, one_mul]
       omega))

/-- `Memory.FramedTriple` specification for `slotIoReadProg` (`cost ≤ 18`, read-only `S = ∅`). -/
theorem slotIoReadProg_framedTriple {L : SlotIoLayout} {s : Memory.State} {len slack idx : ℕ}
    (hvL : L.Valid L.pgL.w) (hfr : L.inFrontier s.frontier)
    (hinv : L.StateInvWithSlack s.mem len slack) (hidx : idx < len) :
    Memory.FramedTriple L.pgL.w s (slotIoReadProg (L, idx)) 18 ∅ fun r t =>
      r = slotIoPairAt L s.mem idx ∧ t = s := by
  unfold slotIoReadProg
  dsimp only
  by_cases h0 : L.usePaged = 0
  · simp only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] at hinv
    have hlt : idx < L.pgL.nCap := hidx.trans_le hinv
    have hw := hvL.hwEq ▸ hvL.hw
    rw [ite_eq_left h0, ite_eq_left hlt]
    by_cases hs : L.sideBit = 0
    · rw [ite_eq_left hs]
      have hfr_b : L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.qBits + L.pgL.vBits) L.pgL.w ≤
          s.frontier := by simpa [SlotIoLayout.inFrontier, h0, hs] using hfr
      have hltV := wOffV_add_one_lt_packedWords (n := L.pgL.nCap) (q_bits := L.pgL.qBits)
        (v_bits := L.pgL.vBits) hw hlt
      refine (readPairGenProg_framedTriple (cfg := L.pgL.pairCfg) (d := idx) (s := s) (by
          dsimp [PageArenaLayout.pairCfg]
          omega)).mono (by decide) fun _ _ ⟨hr, ht⟩ =>
        ⟨hr.trans (by simp [slotIoPairAt, arenaPairAt, PageArenaLayout.pairCfg, h0, hs]), ht⟩
    · rw [ite_eq_right hs]
      have hfr_sp := inFrontier_split_elim hfr h0 hs
      refine (Memory.FramedTriple.read_bind (c := 4) hfr_sp.1 ?_).mono (by decide) fun _ _ h => h
      unfold slotIoPairAt splitPairRead SlotIoLayout.splitCfg
      rw [ite_eq_left h0, ite_eq_right hs]
      by_cases hsp : idx < s.mem L.pgL.metaBase
      · rw [ite_eq_left hsp, ite_eq_left hsp]
        have hltV := wOffV_add_one_lt_packedWords (n := L.pgL.nCap) (q_bits := L.pgL.qBits)
          (v_bits := L.pgL.vBits) hw hlt
        refine (readPairGenProg_framedTriple (cfg := L.splitCfgLo) (d := idx) (s := s) (by
            dsimp [SlotIoLayout.splitCfgLo]
            omega)).mono le_rfl fun _ _ ⟨hr, ht⟩ =>
          ⟨hr.trans (Prod.ext (Nat.mod_eq_of_lt (pairQuotAt_lt ..)).symm rfl), ht⟩
      · rw [ite_eq_right hsp, ite_eq_right hsp]
        have hltV := wOffV_add_one_lt_packedWords (n := L.pgL.nCap) (q_bits := L.pgL.offTail)
          (v_bits := L.pgL.vBits) hw hlt
        refine (readPairGenProg_framedTriple (cfg := L.splitCfgHi) (d := idx) (s := s) (by
            dsimp [SlotIoLayout.splitCfgHi]
            omega)).call_eq (c₂ := 0) (Set.empty_subset _) ?_
        obtain ⟨_, hot_w, _, _⟩ := hvL.hsplit h0 hs
        by_cases hqw : L.pgL.qBits < L.pgL.w
        · rw [ite_eq_left hqw]
          refine (Memory.FramedTriple.pure (Q := fun m t => m = (1 <<< L.pgL.qBits) - 1 ∧ t = s)
            ⟨rfl, rfl⟩).call_eq (c₂ := 0) (Set.empty_subset _) (Memory.FramedTriple.pure ⟨?_, rfl⟩)
          simp only [SlotIoLayout.splitCfgHi, Nat.shiftLeft_eq, one_mul,
            Nat.and_two_pow_sub_one_eq_mod]
        · rw [ite_eq_right hqw]
          have hlt_q : pairQuotAt L.pgL.itemBase L.pgL.offTail L.pgL.vBits L.pgL.w s.mem idx <
              2 ^ L.pgL.qBits :=
            (pairQuotAt_lt ..).trans_le (Nat.pow_le_pow_right two_pos (by omega))
          exact Memory.FramedTriple.pure
            ⟨Prod.ext (Nat.mod_eq_of_lt hlt_q).symm rfl, rfl⟩
  · simp only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] at hinv
    obtain ⟨hi, hps, hti, hvl, _, _⟩ := hinv
    have hfr_pg : L.pgL.inFrontier s.frontier := by
      simpa [SlotIoLayout.inFrontier, h0] using hfr
    rw [ite_eq_right h0, L.sideBit_ite_eq]
    refine (pageReadVirtBoundedProg_framedTriple (hvL.hwEq ▸ hvL.hpaged h0) hfr_pg hi hps hti
      L.side (hvl.symm ▸ hidx)).mono le_rfl fun _ _ ⟨hr, ht⟩ => ?_
    simpa [slotIoPairAt, h0] using And.intro hr ht

/-- Write `(q, v)` at virtual index `idx` in `L : SlotIoLayout` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 22`). -/
def slotIoWriteProg : SlotIoLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (idx, qv)) =>
    if L.usePaged = 0 then
      if idx < L.pgL.nCap then
        if L.sideBit = 0 then
          writePairGenProg ((L.pgL.pairCfg, idx), qv)
        else do
          let sp ← Memory.read L.pgL.metaBase
          if idx < sp then
            writePairGenProg ((L.splitCfgLo, idx), qv)
          else
            writePairGenProg ((L.splitCfgHi, idx), qv)
      else
        pure ()
    else
      pageWriteVirtBoundedProg (L.pgL, ((if L.sideBit = 0 then 0 else 1, idx), qv))

theorem rwConfined_slotIoWriteProg {L : SlotIoLayout} {idx q v : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.pgL.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (slotIoWriteProg (L, (idx, (q, v)))) := by
  unfold slotIoWriteProg
  dsimp only
  by_cases h0 : L.usePaged = 0
  · rw [ite_eq_left h0]
    refine Memory.RWConfined.ite (fun hidx => ?_) (fun _ => Memory.RWConfined.pure _)
    by_cases hs : L.sideBit = 0
    · rw [ite_eq_left hs]
      exact rwConfined_writePairGen hw hidx
        (fun a ha => hR (by
          simpa [SlotIoLayout.ownedSet, PageArenaLayout.itemSet,
            PageArenaLayout.pairCfg, h0, hs] using ha))
        (fun a ha => hW (by
          simpa [SlotIoLayout.ownedSet, PageArenaLayout.itemSet,
            PageArenaLayout.pairCfg, h0, hs] using ha))
    · rw [ite_eq_right hs]
      refine Memory.RWConfined.read_bind (hR (by simp [SlotIoLayout.ownedSet, h0, hs]))
        (Memory.RWConfined.ite
          (fun _ => rwConfined_writePairGen hw hidx
            (fun a ha => hR (by
              simpa [SlotIoLayout.ownedSet, SlotIoLayout.splitCfgLo, h0, hs]
                using Or.inl (Or.inr ha)))
            (fun a ha => hW (by
              simpa [SlotIoLayout.ownedSet, SlotIoLayout.splitCfgLo, h0, hs]
                using Or.inl (Or.inr ha))))
          (fun _ => rwConfined_writePairGen hw hidx
            (fun a ha => hR (by
              simpa [SlotIoLayout.ownedSet, SlotIoLayout.splitCfgHi, h0, hs]
                using Or.inr ha))
            (fun a ha => hW (by
              simpa [SlotIoLayout.ownedSet, SlotIoLayout.splitCfgHi, h0, hs]
                using Or.inr ha))))
  · rw [ite_eq_right h0]
    exact rwConfined_pageWriteVirtBoundedProg hw
      (fun a ha => hR (by simpa [SlotIoLayout.ownedSet, h0] using ha))
      (fun a ha => hW (by
        simpa [SlotIoLayout.ownedSet, PageArenaLayout.ownedSet, h0] using Or.inr ha))

theorem realizesBounded_slotIoWrite :
    RealizesBounded .exact slotIoWriteProg
      (WordEncoding.encode (α := SlotIoLayout × (ℕ × (ℕ × ℕ)))) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hwp := realizesBounded_writePairGen
  have hwv := realizesBounded_pageWriteVirt
  realize
  all_goals (
    rcases d with ⟨L, idx, ⟨q, v⟩⟩
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hw
    dsimp only [Fits] at *
    first
    | exact readPairPre_pairCfg hv hfr ‹_› ‹_› ‹_›
    | exact readPairPre_splitLo hv hfr ‹_› ‹_› ‹_›
    | exact readPairPre_splitHi hv hfr ‹_› ‹_› ‹_›
    | exact hv.hpaged ‹_›
    | exact (by simpa [SlotIoLayout.inFrontier, ‹L.usePaged ≠ 0›] using hfr)
    | exact Nat.one_lt_two_pow hw.ne')

private theorem slotIoWriteProg_split_base {L : SlotIoLayout} {s : Memory.State}
    {len slack idx q v : ℕ} (base qB : ℕ)
    (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w)
    (hle_nc : len ≤ L.pgL.nCap) (h0 : L.usePaged = 0) (hidx : idx < len)
    (hq_fit : qB ≤ L.pgL.w)
    (hfr_b : base + packedWords L.pgL.nCap (qB + L.pgL.vBits) L.pgL.w ≤ s.frontier)
    (howned : ∀ a ∈ Set.Ico base (base + packedWords L.pgL.nCap (qB + L.pgL.vBits) L.pgL.w),
      a ∈ L.ownedSet)
    (hpost : ∀ idx₂ < len,
      slotIoPairAt L (writePair base qB L.pgL.vBits L.pgL.w s.mem idx q v) idx₂ =
        if idx₂ = idx then (q, v) else slotIoPairAt L s.mem idx₂) :
    Memory.FramedTriple L.pgL.w s
      (writePairGenProg ((⟨base, qB, L.pgL.vBits, L.pgL.w⟩, idx), (q, v))) 8 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem len slack ∧
        ∀ idx₂ < len,
          slotIoPairAt L t.mem idx₂ = if idx₂ = idx then (q, v) else slotIoPairAt L s.mem idx₂ := by
  have hlt : idx < L.pgL.nCap := hidx.trans_le hle_nc
  have hltV := wOffV_add_one_lt_packedWords (n := L.pgL.nCap) (q_bits := qB)
    (v_bits := L.pgL.vBits) hvL.hw hlt
  have hwp := writePairGenProg_framedTriple (cfg := ⟨base, qB, L.pgL.vBits, L.pgL.w⟩)
    (n := L.pgL.nCap) (d := idx) (q := q) (v := v) hwf hq_fit hvL.hvBits hlt (by
      dsimp only
      omega)
  refine hwp.weaken howned fun _ t ⟨hr, ht⟩ _ => ?_
  subst ht
  exact ⟨hr, wellFormed_writePair (cfg := ⟨base, qB, L.pgL.vBits, L.pgL.w⟩) hwf hq_fit hvL.hvBits,
    rfl, by simpa [SlotIoLayout.StateInvWithSlack, h0] using hle_nc, hpost⟩

private theorem slotIoWriteProg_split_framed {L : SlotIoLayout} {s : Memory.State}
    {len slack idx q v : ℕ} (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w)
    (hfr : L.inFrontier s.frontier) (hle_nc : len ≤ L.pgL.nCap)
    (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0) (hidx : idx < len)
    (hq : q < 2 ^ L.pgL.qBits) (hv_lt : v < 2 ^ L.pgL.vBits) :
    Memory.FramedTriple L.pgL.w s
      (do
        let sp ← Memory.read L.pgL.metaBase
        if idx < sp then writePairGenProg ((L.splitCfgLo, idx), (q, v))
        else writePairGenProg ((L.splitCfgHi, idx), (q, v))) 9 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem len slack ∧
        ∀ idx₂ < len,
          slotIoPairAt L t.mem idx₂ = if idx₂ = idx then (q, v) else slotIoPairAt L s.mem idx₂ := by
  have hw := hvL.hw
  obtain ⟨hq_ot, hot_w, hmb_od, hod_ib⟩ := hvL.hsplit h0 hs
  have hfr_sp := inFrontier_split_elim hfr h0 hs
  refine Memory.FramedTriple.read_bind (c := 8) hfr_sp.1 ?_
  let base := if idx < s.mem L.pgL.metaBase then L.pgL.offDir else L.pgL.itemBase
  let qB := if idx < s.mem L.pgL.metaBase then L.pgL.qBits else L.pgL.offTail
  rw [show (if idx < s.mem L.pgL.metaBase then writePairGenProg ((L.splitCfgLo, idx), q, v)
      else writePairGenProg ((L.splitCfgHi, idx), q, v)) =
        writePairGenProg ((⟨base, qB, L.pgL.vBits, L.pgL.w⟩, idx), q, v) by
    by_cases hsp : idx < s.mem L.pgL.metaBase <;>
      simp [base, qB, hsp, SlotIoLayout.splitCfgLo, SlotIoLayout.splitCfgHi]]
  refine slotIoWriteProg_split_base base qB hwf hvL hle_nc h0 hidx
    (by by_cases hsp : idx < s.mem L.pgL.metaBase <;> simp [qB, hsp, hvL.hqBits, hot_w])
    (by by_cases hsp : idx < s.mem L.pgL.metaBase <;>
      simp [base, qB, hsp, hfr_sp.2.1, hfr_sp.2.2])
    (fun a ha => by
      by_cases hsp : idx < s.mem L.pgL.metaBase <;>
        simp [base, qB, hsp, SlotIoLayout.ownedSet, h0, hs] at ha ⊢ <;> tauto)
    fun idx₂ _ => ?_
  have hm_mb : writePair base qB L.pgL.vBits L.pgL.w s.mem idx q v L.pgL.metaBase =
      s.mem L.pgL.metaBase :=
    writePair_apply_of_outside s.mem (Or.inl (by
      by_cases hsp : idx < s.mem L.pgL.metaBase <;> simp [base, hsp] <;> omega))
  unfold slotIoPairAt splitPairRead SlotIoLayout.splitCfg
  simp only [h0, ↓reduceIte, hs, hm_mb]
  by_cases heq : idx₂ = idx
  · simp only [heq, ↓reduceIte]
    by_cases hsp : idx < s.mem L.pgL.metaBase
    · simp [base, qB, hsp, pairQuotAt_writePair_self hw s.mem hq, Nat.mod_eq_of_lt hq,
        pairValAt_writePair_self s.mem hv_lt]
    · simp [base, qB, hsp,
        pairQuotAt_writePair_self hw s.mem (hq.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
        Nat.mod_eq_of_lt hq, pairValAt_writePair_self s.mem hv_lt]
  · rw [ite_eq_right heq]
    by_cases hsp : idx < s.mem L.pgL.metaBase <;> by_cases hsp₂ : idx₂ < s.mem L.pgL.metaBase
    · simp [base, qB, hsp, hsp₂, pairQuotAt_writePair_of_ne hw s.mem heq,
        pairValAt_writePair_of_ne hw s.mem heq]
    · simp only [base, qB, hsp, hsp₂, ↓reduceIte]
      have ⟨hq', hv'⟩ := Prod.mk.inj (pair_eq_of_writePair_outside (q := q) (v := v) s.mem
        (Or.inr (splitPair_word_lt (v_lo := L.pgL.vBits) (v_hi := L.pgL.vBits) hw
          (Nat.add_le_add_right hq_ot L.pgL.vBits) hod_ib (by omega : idx < idx₂))))
      exact Prod.ext (congrArg (· % 2 ^ L.pgL.qBits) hq') hv'
    · simp only [base, qB, hsp, hsp₂, ↓reduceIte]
      have ⟨hq', hv'⟩ := Prod.mk.inj (pair_eq_of_writePair_outside (q := q) (v := v) s.mem
        (Or.inl (splitPair_word_lt (v_lo := L.pgL.vBits) (v_hi := L.pgL.vBits) hw
          (Nat.add_le_add_right hq_ot L.pgL.vBits) hod_ib (by omega : idx₂ < idx))))
      exact Prod.ext (congrArg (· % 2 ^ L.pgL.qBits) hq') hv'
    · simp [base, qB, hsp, hsp₂, pairQuotAt_writePair_of_ne hw s.mem heq,
        pairValAt_writePair_of_ne hw s.mem heq]

private theorem slotIoWriteProg_paged_framed {L : SlotIoLayout} {s : Memory.State}
    {len slack idx q v : ℕ} (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w)
    (hfr : L.inFrontier s.frontier) (hinv : L.StateInvWithSlack s.mem len slack)
    (h0 : L.usePaged ≠ 0) (hidx : idx < len)
    (hq : q < 2 ^ L.pgL.qBits) (hv_lt : v < 2 ^ L.pgL.vBits) :
    Memory.FramedTriple L.pgL.w s
      (pageWriteVirtBoundedProg (L.pgL, ((if L.sideBit = 0 then 0 else 1, idx), (q, v))))
      22 L.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem len slack ∧
        (∀ idx₂ < len,
          slotIoPairAt L t.mem idx₂ = if idx₂ = idx then (q, v) else slotIoPairAt L s.mem idx₂) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem = extractPageUnperm L.pgL s.mem ∧
          ∀ idx₂ < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx₂ = slotIoPairAt L.partner s.mem idx₂) := by
  simp only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] at hinv
  obtain ⟨hi, hps, hti, hvl, hcs, hph⟩ := hinv
  rw [L.sideBit_ite_eq]
  have hwp := pageWriteVirtBoundedProg_framedTriple (hwf := hvL.hwEq ▸ hwf)
    (hvL := hvL.hwEq ▸ hvL.hpaged h0) (by simpa [SlotIoLayout.inFrontier, h0] using hfr)
    hi hps hti L.side (hvl.symm ▸ hidx) hq hv_lt
  refine hwp.weaken (fun a ha => by
    simpa [SlotIoLayout.ownedSet, PageArenaLayout.ownedSet, h0] using Or.inr ha)
    fun _ t ⟨hr, hwft, hft, hu, hvirt⟩ _ => ?_
  refine ⟨hr, (hvL.hwEq ▸ hwft), hft, ?_, fun idx₂ hidx₂ => ?_, fun _ => ⟨hu, fun idx₂ hidx₂ => ?_⟩⟩
  · simp only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte, hu]
    exact ⟨hi, hps, hti, hvl, hcs, hph⟩
  · unfold slotIoPairAt
    rw [ite_eq_right h0, ite_eq_right h0, hvirt L.side idx₂ (hvl.symm ▸ hidx₂)]
    by_cases heq : idx₂ = idx <;> simp [heq]
  · unfold slotIoPairAt
    rw [ite_eq_right (show L.partner.usePaged ≠ 0 from h0),
      ite_eq_right (show L.partner.usePaged ≠ 0 from h0), SlotIoLayout.partner_pgL,
      hvirt L.partner.side idx₂ hidx₂, ite_eq_right fun h => L.partner_side_ne h.1]

/-- `Memory.FramedTriple` specification for `slotIoWriteProg` (`cost ≤ 22`, modifies at most
`L.ownedSet`). -/
theorem slotIoWriteProg_framedTriple {L : SlotIoLayout} {s : Memory.State} {len slack idx q v : ℕ}
    (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w) (hfr : L.inFrontier s.frontier)
    (hinv : L.StateInvWithSlack s.mem len slack) (hidx : idx < len)
    (hq : q < 2 ^ L.pgL.qBits) (hv_lt : v < 2 ^ L.pgL.vBits) :
    Memory.FramedTriple L.pgL.w s (slotIoWriteProg (L, (idx, (q, v)))) 22 L.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem len slack ∧
        (∀ idx₂ < len,
          slotIoPairAt L t.mem idx₂ = if idx₂ = idx then (q, v) else slotIoPairAt L s.mem idx₂) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem = extractPageUnperm L.pgL s.mem ∧
          ∀ idx₂ < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx₂ = slotIoPairAt L.partner s.mem idx₂) := by
  unfold slotIoWriteProg
  dsimp only
  by_cases h0 : L.usePaged = 0
  · simp only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] at hinv
    rw [ite_eq_left h0, ite_eq_left (hidx.trans_le hinv)]
    by_cases hs : L.sideBit = 0
    · rw [ite_eq_left hs]
      refine (slotIoWriteProg_split_base L.pgL.itemBase L.pgL.qBits hwf hvL hinv h0 hidx
          hvL.hqBits (by simpa [SlotIoLayout.inFrontier, h0, hs] using hfr)
          (fun a ha => by simpa [SlotIoLayout.ownedSet, PageArenaLayout.itemSet, h0, hs] using ha)
          fun idx₂ _ => by
        unfold slotIoPairAt arenaPairAt
        by_cases heq : idx₂ = idx
        · simp [h0, hs, heq, pairQuotAt_writePair_self hvL.hw s.mem hq,
            pairValAt_writePair_self s.mem hv_lt]
        · simp [h0, hs, heq, pairQuotAt_writePair_of_ne hvL.hw s.mem heq,
            pairValAt_writePair_of_ne hvL.hw s.mem heq]).mono (by decide)
          fun _ _ ⟨hr, hwf', hft, hinv', hp⟩ => ⟨hr, hwf', hft, hinv', hp, fun hne => absurd h0 hne⟩
    · rw [ite_eq_right hs]
      exact (slotIoWriteProg_split_framed hwf hvL hfr hinv h0 hs hidx hq hv_lt).mono
        (by decide) fun _ _ ⟨hr, hwf', hft, hinv', hp⟩ =>
          ⟨hr, hwf', hft, hinv', hp, fun hne => absurd h0 hne⟩
  · rw [ite_eq_right h0]
    exact slotIoWriteProg_paged_framed hwf hvL hfr hinv h0 hidx hq hv_lt

/-! ## Section 3: `slotIoSwapProg` -/

/-- Swap virtual slots `p₁` and `p₂` in `L : SlotIoLayout` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 80`). -/
def slotIoSwapProg : SlotIoLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (p₁, p₂)) =>
    if p₁ = p₂ then
      pure ()
    else do
      let qv₁ ← slotIoReadProg (L, p₁)
      let qv₂ ← slotIoReadProg (L, p₂)
      slotIoWriteProg (L, (p₁, qv₂))
      slotIoWriteProg (L, (p₂, qv₁))

theorem rwConfined_slotIoSwapProg {L : SlotIoLayout} {p₁ p₂ : ℕ} {R W : Set ℕ} {s : Memory.State}
    (hw : 0 < L.pgL.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (slotIoSwapProg (L, (p₁, p₂))) := by
  unfold slotIoSwapProg
  dsimp only
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) fun _ => ?_
  refine Memory.RWConfined.bind_same
    ((rwConfined_slotIoReadProg hw hR).mono Set.Subset.rfl (Set.empty_subset _)) ?_
  refine Memory.RWConfined.bind_same
    ((rwConfined_slotIoReadProg hw hR).mono Set.Subset.rfl (Set.empty_subset _)) ?_
  exact Memory.RWConfined.bind_same (rwConfined_slotIoWriteProg hw hR hW)
    (rwConfined_slotIoWriteProg hw hR hW)

theorem realizesBounded_slotIoSwap :
    RealizesBounded .exact slotIoSwapProg
      (WordEncoding.encode (α := SlotIoLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hrr := realizesBounded_slotIoRead
  have hwr := realizesBounded_slotIoWrite
  realize
  all_goals (
    rcases d with ⟨L, p₁, p₂⟩
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hwEq ▸ hv.hw
    have hfr1 := (rwConfined_slotIoReadProg (L := L) (idx := p₁) hw Set.Subset.rfl).frontier_eq
      (w := 0) (s := s)
    have hfr2 := (rwConfined_slotIoReadProg (L := L) (idx := p₂) hw Set.Subset.rfl).frontier_eq
      (w := 0) (s := (Memory.spec 0).clientState s (slotIoReadProg (L, p₁)))
    dsimp only [Fits] at *
    try exact hv
    try exact hfr)
  · exact hfr1 ▸ hfr
  · rw [hfr1] at hfr2
    exact hfr2 ▸ hfr
  · have hfr3 := (rwConfined_slotIoWriteProg (L := L) (idx := p₁)
      (q := ((Memory.spec 0).clientResult ((Memory.spec 0).clientState s (slotIoReadProg (L, p₁)))
        (slotIoReadProg (L, p₂))).1)
      (v := ((Memory.spec 0).clientResult ((Memory.spec 0).clientState s (slotIoReadProg (L, p₁)))
        (slotIoReadProg (L, p₂))).2)
      hw Set.Subset.rfl Set.Subset.rfl).frontier_eq
      (w := 0) (s := (Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (slotIoReadProg (L, p₁))) (slotIoReadProg (L, p₂)))
    rw [hfr1] at hfr2
    rw [hfr2] at hfr3
    exact hfr3 ▸ hfr

/-- `Memory.FramedTriple` specification for `slotIoSwapProg` (`cost ≤ 80`, modifies at most
`L.ownedSet`). -/
theorem slotIoSwapProg_framedTriple {L : SlotIoLayout} {s : Memory.State}
    {len slack p₁ p₂ : ℕ} (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w)
    (hfr : L.inFrontier s.frontier) (hinv : L.StateInvWithSlack s.mem len slack)
    (hp₁ : p₁ < len) (hp₂ : p₂ < len) :
    Memory.FramedTriple L.pgL.w s (slotIoSwapProg (L, (p₁, p₂))) 80 L.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem len slack ∧
        (∀ idx < len,
          slotIoPairAt L t.mem idx = (PhysSwap.mk p₁ p₂).apply (slotIoPairAt L s.mem) idx) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem = extractPageUnperm L.pgL s.mem ∧
          ∀ idx < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx = slotIoPairAt L.partner s.mem idx) := by
  unfold slotIoSwapProg
  dsimp only
  by_cases heq : p₁ = p₂
  · rw [ite_eq_left heq]
    refine Memory.FramedTriple.pure
      ⟨rfl, hwf, rfl, hinv, fun idx _ => ?_, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
    simp [PhysSwap.apply, heq]
  · rw [ite_eq_right heq]
    have hr1 := slotIoReadProg_framedTriple hvL hfr hinv hp₁
    have hr2 := slotIoReadProg_framedTriple hvL hfr hinv hp₂
    obtain ⟨hq1, hv1⟩ := slotIoPairAt_bounds (L := L) s.mem p₁
    obtain ⟨hq2, hv2⟩ := slotIoPairAt_bounds (L := L) s.mem p₂
    have hw1 := slotIoWriteProg_framedTriple hwf hvL hfr hinv hp₁ hq2 hv2
    refine ((hr1.call_eq (Set.empty_subset _) (hr2.call_eq (Set.empty_subset _)
      (hw1.call (c₂ := 22) Set.Subset.rfl
        fun _ t₁ ⟨_, hwft1, hft1, hinv1, harr1, hpart1⟩ _ => ?_))).mono
      (by decide) fun _ _ h => h)
    have hw2 := slotIoWriteProg_framedTriple hwft1 hvL (hft1 ▸ hfr) hinv1 hp₂ hq1 hv1
    refine hw2.mono le_rfl fun _ t₂ ⟨hr, hwft2, hft2, hinv2, harr2, hpart2⟩ =>
      ⟨hr, hwft2, hft2.trans hft1, hinv2, fun idx hidx => ?_, fun hnz => ?_⟩
    · rw [harr2 idx hidx]
      by_cases hi2 : idx = p₂
      · subst hi2
        rw [ite_eq_left rfl, PhysSwap.apply_p₂]
      · rw [ite_eq_right hi2, harr1 idx hidx]
        by_cases hi1 : idx = p₁
        · subst hi1
          rw [ite_eq_left rfl, PhysSwap.apply_p₁]
        · rw [ite_eq_right hi1, PhysSwap.apply_of_ne _ _ hi1 hi2]
    · exact L.partner_trans (hpart1 hnz) (hpart2 hnz)

/-! ## Section 4: `slotIoAppendProg` and `slotIoPopBackProg` -/

/-- Append `(q, v)` at slot `len` in `L : SlotIoLayout` (`RealizesBounded .exact`, `¬ReadsWidth`,
cost `≤ 1400`). -/
def slotIoAppendProg : SlotIoLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (len, qv)) =>
    if L.usePaged = 0 then
      slotIoWriteProg (L, (len, qv))
    else
      pageAppendBoundedProg (L.pgL, (if L.sideBit = 0 then 0 else 1, qv))

theorem rwConfined_slotIoAppendProg {L : SlotIoLayout} {len q v : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.pgL.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (slotIoAppendProg (L, (len, (q, v)))) := by
  unfold slotIoAppendProg
  dsimp only
  by_cases h0 : L.usePaged = 0
  · rw [ite_eq_left h0]
    exact rwConfined_slotIoWriteProg hw hR hW
  · rw [ite_eq_right h0]
    exact rwConfined_pageAppendBoundedProg hw
      (fun a ha => hR (by
        simp only [SlotIoLayout.ownedSet, h0, ↓reduceIte]
        exact ha))
      (fun a ha => hW (by
        simp only [SlotIoLayout.ownedSet, h0, ↓reduceIte]
        exact ha))

theorem realizesBounded_slotIoAppend :
    RealizesBounded .exact slotIoAppendProg
      (WordEncoding.encode (α := SlotIoLayout × (ℕ × (ℕ × ℕ)))) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hwr := realizesBounded_slotIoWrite
  have hap := realizesBounded_pageAppendBounded
  realize
  all_goals (
    rcases d with ⟨L, len, ⟨q, v⟩⟩
    obtain ⟨hv, hfr⟩ := h
    dsimp only [Fits] at *
    first
    | exact hv
    | exact hfr
    | exact hv.hpaged ‹_›
    | exact (by simpa [SlotIoLayout.inFrontier, ‹L.usePaged ≠ 0›] using hfr)
    | exact Nat.one_lt_two_pow hv.hw.ne')

private theorem pageUnperm_virtAt_congr {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) {arr₁ arr₂ : ℕ → ℕ × ℕ} {s : Bool} {idx : ℕ}
    (hidx : idx < u.st.virtLen s) (heq : ∀ p < u.st.totalItems, arr₁ p = arr₂ p) :
    u.virtAt arr₁ s idx = u.virtAt arr₂ s idx :=
  heq _ (hi.toPhys_lt hidx)

private theorem slotIoPaged_partner_invariant {L : SlotIoLayout} {mem mem' : ℕ → ℕ}
    {res : PageUnpermState × List PhysSwap} {slack' : ℕ} (arr₁ : ℕ → ℕ × ℕ)
    (h0 : L.usePaged ≠ 0) (hi : (extractPageUnperm L.pgL mem).InvWithSlack 0)
    (hi_res : res.1.InvWithSlack slack')
    (hvl_o : ∀ s ≠ L.side, res.1.st.virtLen s = (extractPageUnperm L.pgL mem).st.virtLen s)
    (hu : extractPageUnperm L.pgL mem' = res.1)
    (har : ∀ d < L.pgL.nCap, arenaPairAt L.pgL mem' d = applySwaps res.2 arr₁ d)
    (harr₁ : ∀ p < (extractPageUnperm L.pgL mem).st.totalItems,
      arr₁ p = arenaPairAt L.pgL mem p)
    (hti_le : res.1.st.totalItems ≤ L.pgL.nCap)
    (hvirt_o : ∀ idx < res.1.st.virtLen L.partner.side, L.partner.side ≠ L.side →
      res.1.virtAt (applySwaps res.2 arr₁) L.partner.side idx =
        (extractPageUnperm L.pgL mem).virtAt arr₁ L.partner.side idx) :
    (extractPagePair L.pgL mem').virtLen L.partner.side =
      (extractPagePair L.pgL mem).virtLen L.partner.side ∧
    ∀ idx < (extractPagePair L.pgL mem).virtLen L.partner.side,
      slotIoPairAt L.partner mem' idx = slotIoPairAt L.partner mem idx := by
  have hst_t : extractPagePair L.pgL mem' = res.1.st := congrArg PageUnpermState.st hu
  refine ⟨by
    rw [hst_t]
    exact hvl_o L.partner.side L.partner_side_ne, fun idx hidx => ?_⟩
  unfold slotIoPairAt
  have hp0 : L.partner.usePaged ≠ 0 := h0
  rw [ite_eq_right hp0, ite_eq_right hp0, SlotIoLayout.partner_pgL, hu]
  have hidx' : idx < res.1.st.virtLen L.partner.side := by
    rw [hvl_o L.partner.side L.partner_side_ne]
    exact hidx
  rw [pageUnperm_virtAt_congr hi_res hidx' fun p hp => har p (hp.trans_le hti_le),
    hvirt_o idx hidx' L.partner_side_ne]
  exact pageUnperm_virtAt_congr hi hidx harr₁

private theorem slotIoPaged_stateInv_step {L : SlotIoLayout} {mem mem' : ℕ → ℕ}
    {res : PageUnpermState × List PhysSwap} {newLen : ℕ} (h0 : L.usePaged ≠ 0)
    (hi_res : res.1.InvWithSlack (if (extractPageUnperm L.pgL mem).cleanPhase = 0 then 0 else 24))
    (hp0 : (extractPageUnperm L.pgL mem).cleanPhase = 0 → res.1.cleanPhase = 0)
    (hph : res.1.cleanPhase < 4)
    (hps : res.1.st.pageSize = L.pgL.pgB) (hti : res.1.st.totalItems ≤ L.pgL.nCap)
    (hvl : res.1.st.virtLen L.side = newLen)
    (hcs : 0 < (extractPageUnperm L.pgL mem).cleanPhase → L.side = true)
    (hu : extractPageUnperm L.pgL mem' = res.1) :
    L.StateInvWithSlack mem' newLen
      (if L.usePaged = 0 ∨ (extractPageUnperm L.pgL mem).cleanPhase = 0 then 0 else 24) := by
  simp only [SlotIoLayout.StateInvWithSlack, h0, false_or, ↓reduceIte]
  exact ⟨hu ▸ hi_res, hu ▸ hps, hu ▸ hti, by rw [hu, hvl],
    fun hpos' => hcs (Nat.pos_of_ne_zero fun hz => Nat.ne_of_gt hpos' (hu.symm ▸ hp0 hz)),
    hu ▸ hph⟩

private theorem slotIoAppendProg_paged_framed {L : SlotIoLayout} {s : Memory.State}
    {len q v : ℕ} (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w)
    (hfr : L.inFrontier s.frontier) (hinv : L.StateInv s.mem len)
    (hcap : L.AppendCap s.mem len) (h0 : L.usePaged ≠ 0)
    (hq : q < 2 ^ L.pgL.qBits) (hv_lt : v < 2 ^ L.pgL.vBits) :
    let slack' :=
      if L.usePaged = 0 ∨ (extractPageUnperm L.pgL s.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple L.pgL.w s
      (pageAppendBoundedProg (L.pgL, (if L.sideBit = 0 then 0 else 1, (q, v))))
      1400 L.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem (len + 1) slack' ∧
        (∀ idx < len + 1,
          slotIoPairAt L t.mem idx = if idx = len then (q, v) else slotIoPairAt L s.mem idx) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem =
            ((extractPageUnperm L.pgL s.mem).appendSlot L.side).1 ∧
          (extractPagePair L.pgL t.mem).virtLen L.partner.side =
            (extractPagePair L.pgL s.mem).virtLen L.partner.side ∧
          (extractPagePair L.pgL t.mem).totalItems =
            (extractPagePair L.pgL s.mem).totalItems + 1 ∧
          ∀ idx < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx = slotIoPairAt L.partner s.mem idx) := by
  dsimp only
  have hvPg := hvL.hwEq ▸ hvL.hpaged h0
  simp only [SlotIoLayout.StateInv, SlotIoLayout.StateInvWithSlack, SlotIoLayout.AppendCap, h0,
    ↓reduceIte] at hinv hcap
  obtain ⟨hi, hps, hti, hvl, hcs, hph⟩ := hinv
  have hfr_pg : L.pgL.inFrontier s.frontier := by
    simpa [SlotIoLayout.inFrontier, h0] using hfr
  rw [L.sideBit_ite_eq]
  have hap := pageAppendBoundedProg_framedTriple (hwf := hvL.hwEq ▸ hwf) hvPg hfr_pg
    hi hps hcap L.side hph hq hv_lt
  obtain ⟨hi_a, hp0_a, _, hph_a, hps_a, hvl_a, hvl_o, hti_a, _, _, hvirt_a⟩ :=
    PageUnpermState.appendSlot_spec hi hcs hph
  refine (hap.weaken (fun a ha => by
    simp only [SlotIoLayout.ownedSet, h0, ↓reduceIte]
    exact ha) fun _ t ⟨hr, hwft, hft, hu, har⟩ _ => ?_).mono (by decide) fun _ _ h => h
  have hti_a' : ((extractPageUnperm L.pgL s.mem).appendSlot L.side).1.st.totalItems ≤
      L.pgL.nCap := hti_a ▸ hcap
  obtain ⟨hvl_p, hpair_p⟩ := slotIoPaged_partner_invariant _ h0 hi hi_a hvl_o hu har
    (fun _ hp => ite_eq_right hp.ne) hti_a' fun idx hidx hne => by
      rw [hvirt_a _ L.partner.side idx hidx, ite_eq_right fun h => hne h.1]
  refine ⟨hr, hvL.hwEq ▸ hwft, hft, slotIoPaged_stateInv_step h0 hi_a hp0_a hph_a
    (hps_a.trans hps) hti_a' (hvl_a.trans (congrArg (· + 1) hvl)) hcs hu, fun idx hidx => ?_,
    fun _ => ⟨hu, hvl_p, ?_, hpair_p⟩⟩
  · unfold slotIoPairAt
    rw [ite_eq_right h0, ite_eq_right h0, hu]
    have hidx' : idx < ((extractPageUnperm L.pgL s.mem).appendSlot L.side).1.st.virtLen L.side := by
      rw [hvl_a, hvl]
      exact hidx
    rw [pageUnperm_virtAt_congr hi_a hidx' fun p hp => har p (hp.trans_le hti_a'),
      hvirt_a _ L.side idx hidx']
    by_cases heq : idx = len
    · subst heq
      rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hvl.symm⟩, ite_eq_left rfl]
    · rw [ite_eq_right heq, ite_eq_right fun h => heq (h.2.trans hvl)]
      have hlt_len : idx < len := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hidx) heq
      exact pageUnperm_virtAt_congr hi (hvl.symm ▸ hlt_len) fun p hp => ite_eq_right hp.ne
  · change (extractPageUnperm L.pgL t.mem).st.totalItems =
      (extractPageUnperm L.pgL s.mem).st.totalItems + 1
    rw [hu, hti_a]

/-- `Memory.FramedTriple` specification for `slotIoAppendProg` (`cost ≤ 1400`, modifies at most
`L.ownedSet`). -/
theorem slotIoAppendProg_framedTriple {L : SlotIoLayout} {s : Memory.State} {len q v : ℕ}
    (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w) (hfr : L.inFrontier s.frontier)
    (hinv : L.StateInv s.mem len) (hcap : L.AppendCap s.mem len)
    (hq : q < 2 ^ L.pgL.qBits) (hv_lt : v < 2 ^ L.pgL.vBits) :
    let slack' :=
      if L.usePaged = 0 ∨ (extractPageUnperm L.pgL s.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple L.pgL.w s (slotIoAppendProg (L, (len, (q, v)))) 1400 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem (len + 1) slack' ∧
        (∀ idx < len + 1,
          slotIoPairAt L t.mem idx = if idx = len then (q, v) else slotIoPairAt L s.mem idx) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem =
            ((extractPageUnperm L.pgL s.mem).appendSlot L.side).1 ∧
          (extractPagePair L.pgL t.mem).virtLen L.partner.side =
            (extractPagePair L.pgL s.mem).virtLen L.partner.side ∧
          (extractPagePair L.pgL t.mem).totalItems =
            (extractPagePair L.pgL s.mem).totalItems + 1 ∧
          ∀ idx < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx = slotIoPairAt L.partner s.mem idx) := by
  dsimp only
  unfold slotIoAppendProg
  dsimp only
  by_cases h0 : L.usePaged = 0
  · rw [ite_eq_left h0]
    have hcap' : len + 1 ≤ L.pgL.nCap := by simpa [SlotIoLayout.AppendCap, h0] using hcap
    have hinv1 : L.StateInvWithSlack s.mem (len + 1) 0 := by
      simpa [SlotIoLayout.StateInvWithSlack, h0] using hcap'
    have hwr := slotIoWriteProg_framedTriple hwf hvL hfr hinv1 (Nat.lt_succ_self len) hq hv_lt
    refine hwr.mono (by decide) fun _ t ⟨hr, hwft, hft, hinv', hp, _⟩ =>
      ⟨hr, hwft, hft, ?_, hp, fun hne => absurd h0 hne⟩
    simp only [h0, true_or, ↓reduceIte]
    exact hinv'
  · rw [ite_eq_right h0]
    exact slotIoAppendProg_paged_framed hwf hvL hfr hinv hcap h0 hq hv_lt

/-- Pop the last virtual slot (`len - 1`) from `L : SlotIoLayout` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 1400`). -/
def slotIoPopBackProg : SlotIoLayout → Memory.Prog Unit
  | L =>
    if L.usePaged = 0 then
      pure ()
    else
      pagePopBackBoundedProg (L.pgL, if L.sideBit = 0 then 0 else 1)

theorem rwConfined_slotIoPopBackProg {L : SlotIoLayout} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.pgL.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (slotIoPopBackProg L) := by
  unfold slotIoPopBackProg
  by_cases h0 : L.usePaged = 0
  · rw [ite_eq_left h0]
    exact Memory.RWConfined.pure ()
  · rw [ite_eq_right h0]
    exact rwConfined_pagePopBackBoundedProg hw
      (fun a ha => hR (by simp [SlotIoLayout.ownedSet, h0, ha]))
      (fun a ha => hW (by simp [SlotIoLayout.ownedSet, h0, ha]))

theorem realizesBounded_slotIoPopBack :
    RealizesBounded .exact slotIoPopBackProg
      (WordEncoding.encode (α := SlotIoLayout)) (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hpb := realizesBounded_pagePopBackBounded
  realize
  all_goals (
    obtain ⟨hv, hfr⟩ := h
    dsimp only [Fits] at *
    first
    | exact hv.hpaged ‹_›
    | exact (by simpa [SlotIoLayout.inFrontier, ‹d.usePaged ≠ 0›] using hfr)
    | exact Nat.one_lt_two_pow hv.hw.ne')

private theorem slotIoPopBackProg_paged_framed {L : SlotIoLayout} {s : Memory.State} {len : ℕ}
    (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w) (hfr : L.inFrontier s.frontier)
    (hinv : L.StateInv s.mem len) (hpos : 0 < len) (h0 : L.usePaged ≠ 0) :
    let slack' :=
      if L.usePaged = 0 ∨ (extractPageUnperm L.pgL s.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple L.pgL.w s
      (pagePopBackBoundedProg (L.pgL, if L.sideBit = 0 then 0 else 1))
      1400 L.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem (len - 1) slack' ∧
        (∀ idx < len - 1, slotIoPairAt L t.mem idx = slotIoPairAt L s.mem idx) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem =
            ((extractPageUnperm L.pgL s.mem).popBackSlot L.side).1 ∧
          (extractPagePair L.pgL t.mem).virtLen L.partner.side =
            (extractPagePair L.pgL s.mem).virtLen L.partner.side ∧
          (extractPagePair L.pgL t.mem).totalItems + 1 =
            (extractPagePair L.pgL s.mem).totalItems ∧
          ∀ idx < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx = slotIoPairAt L.partner s.mem idx) := by
  dsimp only
  have hvPg := hvL.hwEq ▸ hvL.hpaged h0
  simp only [SlotIoLayout.StateInv, SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] at hinv
  obtain ⟨hi, hps, hti, hvl, hcs, hph⟩ := hinv
  have hfr_pg : L.pgL.inFrontier s.frontier := by
    simpa [SlotIoLayout.inFrontier, h0] using hfr
  rw [L.sideBit_ite_eq]
  have hpb := pagePopBackBoundedProg_framedTriple (hwf := hvL.hwEq ▸ hwf) hvPg hfr_pg
    hi hps hti L.side hph (hvl.symm ▸ hpos)
  obtain ⟨hi_p, hp0_p, _, hph_p, hps_p, hvl_p, hvl_o, hti_p, _, _, hvirt_p⟩ :=
    PageUnpermState.popBackSlot_spec hi (hvl.symm ▸ hpos) hph
  refine (hpb.weaken (fun a ha => by
    simp only [SlotIoLayout.ownedSet, h0, ↓reduceIte]
    exact ha) fun _ t ⟨hr, hwft, hft, hu, har⟩ _ => ?_).mono (by decide) fun _ _ h => h
  have hti_p' : ((extractPageUnperm L.pgL s.mem).popBackSlot L.side).1.st.totalItems ≤
      L.pgL.nCap := by
    rw [hti_p]
    omega
  obtain ⟨hvl_partner, hpair_partner⟩ := slotIoPaged_partner_invariant _ h0 hi hi_p hvl_o hu har
    (fun _ _ => rfl) hti_p' fun idx hidx _ =>
      hvirt_p (arenaPairAt L.pgL s.mem) L.partner.side idx hidx
  refine ⟨hr, hvL.hwEq ▸ hwft, hft, slotIoPaged_stateInv_step h0 hi_p hp0_p hph_p
    (hps_p.trans hps) hti_p' (hvl_p.trans (by rw [hvl])) hcs hu, fun idx hidx => ?_,
    fun _ => ⟨hu, hvl_partner, ?_, hpair_partner⟩⟩
  · unfold slotIoPairAt
    rw [ite_eq_right h0, ite_eq_right h0, hu]
    have hidx' : idx < ((extractPageUnperm L.pgL s.mem).popBackSlot L.side).1.st.virtLen
        L.side := by
      rw [hvl_p, hvl]
      exact hidx
    rw [pageUnperm_virtAt_congr hi_p hidx' fun p hp => har p (hp.trans_le hti_p')]
    exact hvirt_p (arenaPairAt L.pgL s.mem) L.side idx hidx'
  · have htot_pos : 0 < (extractPageUnperm L.pgL s.mem).st.totalItems :=
      lt_of_le_of_lt (Nat.zero_le _) (hi.toPhys_lt (hvl.symm ▸ hpos))
    change ((extractPageUnperm L.pgL t.mem).st.totalItems) + 1 =
      (extractPageUnperm L.pgL s.mem).st.totalItems
    rw [hu, hti_p]
    omega

/-- `Memory.FramedTriple` specification for `slotIoPopBackProg` (`cost ≤ 1400`, modifies at most
`L.ownedSet`). -/
theorem slotIoPopBackProg_framedTriple {L : SlotIoLayout} {s : Memory.State} {len : ℕ}
    (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w) (hfr : L.inFrontier s.frontier)
    (hinv : L.StateInv s.mem len) (hpos : 0 < len) :
    let slack' :=
      if L.usePaged = 0 ∨ (extractPageUnperm L.pgL s.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple L.pgL.w s (slotIoPopBackProg L) 1400 L.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem (len - 1) slack' ∧
        (∀ idx < len - 1, slotIoPairAt L t.mem idx = slotIoPairAt L s.mem idx) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem =
            ((extractPageUnperm L.pgL s.mem).popBackSlot L.side).1 ∧
          (extractPagePair L.pgL t.mem).virtLen L.partner.side =
            (extractPagePair L.pgL s.mem).virtLen L.partner.side ∧
          (extractPagePair L.pgL t.mem).totalItems + 1 =
            (extractPagePair L.pgL s.mem).totalItems ∧
          ∀ idx < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx = slotIoPairAt L.partner s.mem idx) := by
  dsimp only
  unfold slotIoPopBackProg
  by_cases h0 : L.usePaged = 0
  · rw [ite_eq_left h0]
    simp only [SlotIoLayout.StateInv, SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] at hinv
    refine Memory.FramedTriple.pure ⟨rfl, hwf, rfl, ?_, fun _ _ => rfl, fun hne => absurd h0 hne⟩
    simp only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte]
    exact (Nat.sub_le len 1).trans hinv
  · rw [ite_eq_right h0]
    exact slotIoPopBackProg_paged_framed hwf hvL hfr hinv hpos h0

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
