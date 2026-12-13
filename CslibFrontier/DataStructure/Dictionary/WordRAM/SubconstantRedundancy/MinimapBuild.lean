/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapBuildSubidx
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Bulk Leaf `Minimap` Builder on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024, Sections 3.4 (Lemma 3.7),
5.2, and 5.5 (Algorithm 4, line 9)], [arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1)):
implements and verifies the bulk leaf `Minimap` encoder (`minimapBuildLeafGenProg`) atop
`MinimapBuildSubidx`, `LeafSpillover`, `LeafMinimap`, and the repository's original `Realizes` /
`Memory.FramedTriple` infrastructure. Given a sorted-and-ranked leaf state from
`minimapBuildSubidxProg`, a `(quot, val)` payload array, and precomputed `powK`, `subTab`, and
`chooseTab` tables, `minimapBuildLeafGenProg` packs each active element's `(quot, val)` spillover
slot into `env.loc.slotsBitOff`, accumulates the base-`K` spillover index vector, and writes the
combined leaf header to `env.loc.hdrBitOff`, establishing `LeafMinimapRep` for `Minimap.encode`
while leaving the outer dynamic dictionary open under `#5349`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapBuildEnv`: 34-word
  runtime descriptor pairing `LeafBuildEnv`, `(quot, val)` payload offsets/widths,
  `LeafSpillParams`, and `LeafLoc`, with `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapBuildEnv.qvLayout`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapBuildEnv.slotsEndBit`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapBuildEnv.writeReg`:
  payload table layout view, leaf slot upper bit bound, and combined write region.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapBuildLayout`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapBuildEnv.Valid`:
  parameter, bit-width, layout-disjointness, and input-representation validity predicates.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.leafBuildDict`: abstract
  `Dictionary.State` corresponding to `S` and `f`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.minimapBuildLeafCost`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.minimapBuildLeafGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapBuildLeafPre`: worst-case
  cost bound, parameter-free Word-RAM bulk leaf encoder, and realization safety domain.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.minimapBuildLeafProg_ft`:
  `Memory.FramedTriple` specification certifying `Memory.WellFormed`, `s₁.frontier = s₀.frontier`,
  `MinimapTablesRep` preservation, `LeafMinimapRep` for `Minimap.encode`, and disjoint bitstream
  preservation.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_minimapBuildLeaf`:
  uniform parameter-free `Realizes .exact` (`work = 0`) certificate.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.Tactic

/-! ## Environment, Layout, Validity, and Dictionary Helpers -/

/-- Extended runtime descriptor for bulk leaf `Minimap` construction (`minimapBuildLeafGenProg`),
pairing `LeafBuildEnv` (`24` words), `(quot, val)` payload offset and widths (`3` words),
`LeafSpillParams` (`5` words), and target `LeafLoc` (`2` words). -/
structure LeafMinimapBuildEnv where
  /-- Phase 1 sort-and-rank environment (`24` words). -/
  sub : LeafBuildEnv
  /-- Bit offset of the `(quot, val)` payload scratch array in `sub.mm.streamBase`. -/
  qvBitOff : ℕ
  /-- Bit width of each `quot` entry (`≤ w`). -/
  qBits : ℕ
  /-- Bit width of each `val` entry (`≤ w`). -/
  vBits : ℕ
  /-- Leaf spillover packing parameters (`5` words). -/
  sp : LeafSpillParams
  /-- Bitstream destination offsets (`hdrBitOff`, `slotsBitOff`) for the built leaf (`2` words). -/
  loc : LeafLoc
  deriving DecidableEq

/-- Faithful 34-word encoding of `LeafMinimapBuildEnv`. -/
word_enc_structure encLeafMinimapBuildEnv : LeafMinimapBuildEnv where
  sub : encLeafBuildEnv,
  qvBitOff : wordWords,
  qBits : wordWords,
  vBits : wordWords,
  sp : encLeafSpillParams,
  loc : encLeafLoc

instance : WordEncoding LeafMinimapBuildEnv := ⟨34, encLeafMinimapBuildEnv⟩

namespace LeafMinimapBuildEnv

/-- Spec-only `LeafQvLayout` view combining the runtime payload offsets/widths with `qvLen`. -/
@[expose] def qvLayout (env : LeafMinimapBuildEnv) (qvLen : ℕ) : LeafQvLayout :=
  ⟨env.qvBitOff, qvLen, env.qBits, env.vBits⟩

/-- End bit offset of the `nLeaf` leaf spillover slots. -/
@[expose] def slotsEndBit (env : LeafMinimapBuildEnv) : ℕ :=
  env.loc.slotsBitOff + env.sub.mm.nLeaf * env.sp.memBits

/-- Combined word write region modified by `minimapBuildLeafGenProg`. -/
@[expose, region_simps] def writeReg (env : LeafMinimapBuildEnv) (totalBits : ℕ) : Set ℕ :=
  env.sub.re.workReg ∪ env.sub.streamReg totalBits

end LeafMinimapBuildEnv

/-- Spillover, payload-width, target-slice, and disjointness bundle for `LeafMinimapBuildEnv`. -/
structure LeafMinimapBuildLayout (env : LeafMinimapBuildEnv) (w totalBits Q V qvLen : ℕ) :
    Prop where
  /-- Spillover parameter word width equals `w`. -/
  sp_w : env.sp.w = w
  /-- Machine word width `w ≥ 11` for two-word spillover arithmetic. -/
  w_ge : 11 ≤ w
  /-- Spillover value bound equals `V`. -/
  sp_valBound : env.sp.valBound = V
  /-- Spillover memory bit width equals `Spillover.memBits (Q * V) nLeaf`. -/
  sp_memBits : env.sp.memBits = Spillover.memBits (Q * V) env.sub.mm.nLeaf
  /-- Value bound `V` fits strictly in `w` bits. -/
  V_lt : V < 2 ^ w
  /-- Quotient bound `Q` fits within `2 ^ w`. -/
  Q_le : Q ≤ 2 ^ w
  /-- Quotient payload field width fits in `w` bits. -/
  qBits_le : env.qBits ≤ w
  /-- Value payload field width fits in `w` bits. -/
  vBits_le : env.vBits ≤ w
  /-- `(quot, val)` payload scratch array lies within `[0, totalBits)`. -/
  qv_bd : (env.qvLayout qvLen).endBit ≤ totalBits
  /-- Target leaf header lies within `[0, totalBits)`. -/
  hdr_bd : env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ totalBits
  /-- Target leaf spillover slots lie within `[0, totalBits)`. -/
  slots_bd : env.slotsEndBit ≤ totalBits
  /-- Target leaf slots are disjoint from `powK` and `subTab`. -/
  slots_tables_disj : env.slotsEndBit ≤ env.sub.mm.mmTabBitOff ∨
    mmLookupEndOff env.sub.mm ≤ env.loc.slotsBitOff
  /-- Target leaf slots are disjoint from the `(quot, val)` payload scratch array. -/
  slots_qv_disj : env.slotsEndBit ≤ env.qvBitOff ∨
    (env.qvLayout qvLen).endBit ≤ env.loc.slotsBitOff
  /-- Target leaf header is disjoint from `powK` and `subTab`. -/
  hdr_tables_disj : env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ env.sub.mm.mmTabBitOff ∨
    mmLookupEndOff env.sub.mm ≤ env.loc.hdrBitOff
  /-- Target leaf header is disjoint from the target leaf slots. -/
  hdr_slots_disj : env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ env.loc.slotsBitOff ∨
    env.slotsEndBit ≤ env.loc.hdrBitOff

/-- Spillover memory bit width fits strictly in `2 * w` under `LeafMinimapBuildLayout`. -/
theorem LeafMinimapBuildLayout.memBits_lt {env : LeafMinimapBuildEnv}
    {w totalBits Q V qvLen : ℕ} (h : LeafMinimapBuildLayout env w totalBits Q V qvLen) :
    env.sp.memBits < 2 * w := by
  have hw := h.w_ge
  have h2w : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add, two_mul]
  have hQV : Q * V < 2 ^ (2 * w) := by
    rw [h2w]
    exact (Nat.mul_le_mul_right V h.Q_le).trans_lt
      (Nat.mul_lt_mul_of_pos_left h.V_lt (Nat.two_pow_pos w))
  exact h.sp_memBits ▸ memBits_lt_of_lt_two_pow (by omega) hQV

/-- Full validity bundle for `minimapBuildLeafGenProg` combining `LeafMinimapBuildLayout`,
Phase 1 validity `env.sub.Valid`, and the `(quot, val)` payload input invariant. -/
structure LeafMinimapBuildEnv.Valid (env : LeafMinimapBuildEnv) (w totalBits Q V qvLen : ℕ)
    (l : MinimapReplaceLayout) (scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf)
    (S : Finset (Fin env.sub.mm.uLeaf)) (hS : S.card = env.sub.mm.nLeaf)
    (f : Fin env.sub.mm.uLeaf → Fin Q × Fin V) (s : Memory.State) : Prop extends
    toLayout : LeafMinimapBuildLayout env w totalBits Q V qvLen where
  /-- Phase 1 sort-and-rank validity on `env.sub`. -/
  sub_valid : env.sub.Valid w totalBits (Q * V) l scheme S hS s
  /-- Each input pair's payload index points to `(f k).1` and `(f k).2` in the payload array. -/
  qv_in : ∀ p ∈ extractPairs env.sub.re.keysBase env.sub.re.valsBase env.sub.re.keyBits
      env.sub.re.valBits w env.sub.re.len s.mem,
    ∃ (hp : p.1 < env.sub.mm.uLeaf), p.2 < qvLen ∧
      readBitsAt env.sub.mm.streamBase (env.qvBitOff + p.2 * (env.qBits + env.vBits))
        env.qBits env.sub.mm.w s.mem = (f ⟨p.1, hp⟩).1.val ∧
      readBitsAt env.sub.mm.streamBase
        (env.qvBitOff + p.2 * (env.qBits + env.vBits) + env.qBits)
        env.vBits env.sub.mm.w s.mem = (f ⟨p.1, hp⟩).2.val

/-- Abstract `Dictionary.State` encoded into the leaf from active set `S` and payload map `f`. -/
@[expose] def leafBuildDict {U' Q V : ℕ} (S : Finset (Fin U'))
    (f : Fin U' → Fin Q × Fin V) : Dictionary.State U' :=
  fun k => if k ∈ S then some ((f k).1.val * V + (f k).2.val) else none

/-- Values of `leafBuildDict S f` lie strictly below `Q * V`. -/
theorem leafBuildDict_valuesBounded {U' Q V : ℕ} (S : Finset (Fin U'))
    (f : Fin U' → Fin Q × Fin V) : Dictionary.ValuesBounded (Q * V) (leafBuildDict S f) := by
  intro k val hkv
  dsimp only [leafBuildDict] at hkv
  split_ifs at hkv
  exact (Option.some.inj hkv) ▸
    Nat.mul_comm (f k).1.val V ▸ Nat.mul_add_lt_mul_of_lt_of_lt (f k).1.isLt (f k).2.isLt

/-- Domain cardinality of `leafBuildDict S f` equals `S.card`. -/
theorem leafBuildDict_dom_card {U' Q V n' : ℕ} (S : Finset (Fin U')) (hS : S.card = n')
    (f : Fin U' → Fin Q × Fin V) : (Dictionary.dom (leafBuildDict S f)).card = n' := by
  have hd : Dictionary.dom (leafBuildDict S f) = S := by
    ext k
    rw [Dictionary.mem_dom_iff_isSome]
    by_cases hk : k ∈ S
    · simp only [leafBuildDict, hk, ↓reduceIte, Option.isSome_some]
    · simp only [leafBuildDict, hk, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
  exact hd.symm ▸ hS

private def leafQvFin {Q V : ℕ} (p : Fin Q × Fin V) : Fin (Q * V) :=
  ⟨p.1.val * V + p.2.val,
    Nat.mul_comm p.1.val V ▸ Nat.mul_add_lt_mul_of_lt_of_lt p.1.isLt p.2.isLt⟩

private theorem spillUniv_le_pow_w_of_rep {e : MinimapEnv} {X w : ℕ}
    {scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf} {mem : ℕ → ℕ}
    (hew : e.w = w) (htab : MinimapTablesRep e X scheme mem) :
    Spillover.spillUniv X e.nLeaf ≤ 2 ^ w := by
  have hc : 1 ≤ e.uLeaf.choose e.nLeaf := Nat.choose_pos htab.nLeaf_le_uLeaf
  have hnl := htab.nLeaf_pos
  have hpow : Spillover.spillUniv X e.nLeaf ≤ (Spillover.spillUniv X e.nLeaf) ^ e.nLeaf :=
    Nat.le_self_pow (by omega) _
  exact ((hpow.trans (Nat.le_mul_of_pos_left _ hc)).trans htab.hdrUniv_le_pow).trans
    (Nat.pow_le_pow_right two_pos (hew ▸ htab.hdrBits_le_w))

private theorem subTab_entry_lt_totalBits {e : MinimapEnv} {totalBits subIdx a : ℕ}
    (hso : e.subTabOff = mmSubTabOff e) (hseb1 : 1 ≤ e.subEntryBits)
    (htab_bd : mmLookupEndOff e ≤ totalBits)
    (hsub : subIdx < e.uLeaf.choose e.nLeaf) (ha : a < e.uLeaf) :
    e.subTabOff + (subIdx * e.uLeaf + a) * e.subEntryBits < totalBits := by
  have hs1 := Nat.mul_comm subIdx e.uLeaf ▸ Nat.mul_add_lt_mul_of_lt_of_lt hsub ha
  have hs2 := StrideOmega.mul_add_le_of_lt (s := e.subEntryBits) hs1
  have := Nat.le_mul_of_pos_right (e.uLeaf.choose e.nLeaf * e.uLeaf) hseb1
  dsimp only [mmLookupEndOff] at htab_bd
  omega

/-! ## Word-RAM Subprograms and Verification -/

private def leafPayloadIdxProg : RadixSortEnv × ℕ → Memory.Prog ℕ
  | (re, r) =>
    if re.valBits = 0 then pure 0
    else readPackedGenProg (((re.valsBase, 0), (re.valBits, re.w)), r)

private def LeafPayloadIdxPre (w : ℕ) : RadixSortEnv × ℕ → Memory.State → Prop
  | (re, r), s => RadixSortValid w re s ∧ r < re.len

private theorem realizes_leafPayloadIdx :
    Realizes .exact leafPayloadIdxProg WordEncoding.encode WordEncoding.encode
      LeafPayloadIdxPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  clear hwords
  rcases d with ⟨re, r⟩
  dsimp only at *
  obtain ⟨hrad, hr_lt⟩ := h
  obtain ⟨_, _, hval_bd, _⟩ := hrad.bounds
  have hv_fit : Fits w (re.valsBase + packedWords re.len re.valBits w) :=
    hmem.frontier_fits.of_le (hval_bd (by omega))
  dsimp only [Fits] at *
  exact ⟨re.len, hrad.w_eq.symm, Nat.zero_lt_of_lt hrad.radBits_lt, hrad.valBits_le, hr_lt,
    by simpa only [Nat.add_zero] using hv_fit⟩

private theorem leafPayloadIdx_ft {w : ℕ} {re : RadixSortEnv} {r : ℕ} {s : Memory.State}
    (hrad : RadixSortValid w re s) (hr : r < re.len) :
    Memory.FramedTriple w s (leafPayloadIdxProg (re, r)) 2 ∅ fun idx t =>
      idx = readPacked re.valsBase re.valBits w s.mem r ∧ t = s := by
  dsimp only [leafPayloadIdxProg]
  split_ifs with hv0
  · exact (Memory.FramedTriple.pure ⟨by rw [hv0, readPacked_zero_bits], rfl⟩).mono
      (Nat.zero_le _) fun _ _ h => h
  · obtain ⟨_, _, hval_bd, _⟩ := hrad.bounds
    have hft := framedTriple_readPacked0 (base := re.valsBase) (k := re.valBits) (N := re.len)
      (idx := r) (Nat.zero_lt_of_lt hrad.radBits_lt) hr (hval_bd (Nat.pos_of_ne_zero hv0))
    rw [hrad.w_eq]
    exact hft.mono le_rfl fun _ _ h => h

private theorem clientState_leafPayloadIdx (re : RadixSortEnv) (r : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (leafPayloadIdxProg (re, r)) = s := by
  dsimp only [leafPayloadIdxProg, readPackedGenProg]
  split_ifs <;> rfl

private theorem clientResult_leafPayloadIdx {w : ℕ} {re : RadixSortEnv} {r : ℕ}
    {s : Memory.State} (hrw : re.w = w) :
    (Memory.spec 0).clientResult s (leafPayloadIdxProg (re, r)) =
      readPacked re.valsBase re.valBits w s.mem r := by
  dsimp only [leafPayloadIdxProg, readPackedGenProg]
  split_ifs with hv0
  · rw [hv0, StateTransitionSpec.clientResult_pure, readPacked_zero_bits]
  · rw [hrw, clientResult_readPackedProg, Nat.add_zero]

private def readOptBitsGenProg (a : BitAccess) : Memory.Prog ℕ :=
  if a.width = 0 then pure 0 else readBitsAtGenProg a

private def ReadOptBitsPre (w : ℕ) (a : BitAccess) (s : Memory.State) : Prop :=
  ∃ totalBits, a.wordBits = w ∧ 0 < w ∧ a.width ≤ w ∧ a.bitPos + a.width ≤ totalBits ∧
    a.base + packedWords totalBits 1 w ≤ s.frontier

private theorem clientState_readOptBitsGenProg (a : BitAccess) (s : Memory.State) :
    (Memory.spec 0).clientState s (readOptBitsGenProg a) = s := by
  dsimp only [readOptBitsGenProg]
  split_ifs
  · rfl
  · exact clientState_readBitsAtGenProg a s

private theorem realizes_readOptBitsGen :
    Realizes .exact readOptBitsGenProg WordEncoding.encode WordEncoding.encode
      ReadOptBitsPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  obtain ⟨totalBits, hw_eq, hw, hkw, hbd, hfr⟩ := h
  exact ⟨totalBits, hw_eq, hw, hkw, by omega, hfr⟩

private theorem readOptBits_ft {w totalBits base off width ew : ℕ} {s : Memory.State}
    (hew : ew = w) (hw : 0 < w) (hbd : off + width ≤ totalBits)
    (hfr : base + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readOptBitsGenProg ⟨base, off, width, ew⟩) 2 ∅ fun v t =>
      v = readBitsAt base off width ew s.mem ∧ t = s := by
  subst hew
  dsimp only [readOptBitsGenProg]
  split_ifs with h0
  · subst h0
    have hlt := readBitsAt_lt base off 0 ew s.mem
    rw [pow_zero] at hlt
    exact (Memory.FramedTriple.pure ⟨(Nat.lt_one_iff.mp hlt).symm, rfl⟩).mono
      (Nat.zero_le _) fun _ _ h => h
  · exact readBitsAtGenProg_framedTriple rfl hw
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.pos_of_ne_zero h0) off) hbd) hfr

private def leafReadPayloadGenProg :
    (LeafMinimapBuildEnv × ℕ) × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((env, subIdx), r) => do
    let e := env.sub.mm
    let re := env.sub.re
    let a_r ← readPackedGenProg (((re.keysBase, 0), (re.keyBits, re.w)), r)
    let idx_r ← leafPayloadIdxProg (re, r)
    let qvOff := env.qvBitOff + idx_r * (env.qBits + env.vBits)
    let q_r ← readOptBitsGenProg ⟨e.streamBase, qvOff, env.qBits, e.w⟩
    let v_r ← readOptBitsGenProg ⟨e.streamBase, qvOff + env.qBits, env.vBits, e.w⟩
    let sOff := e.subTabOff + (subIdx * e.uLeaf + a_r) * e.subEntryBits
    let entry ← readBitsAtGenProg ⟨e.streamBase, sOff, e.subEntryBits, e.w⟩
    if entry = 0 then pure (0, (q_r, v_r))
    else pure ((entry - 1) / e.nLeaf, (q_r, v_r))

private def LeafReadPayloadPre (w : ℕ) :
    (LeafMinimapBuildEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, subIdx), r), s =>
    let e := env.sub.mm
    let re := env.sub.re
    ∃ totalBits qvLen,
      RadixSortValid w re s ∧
      e.w = w ∧ re.len = e.nLeaf ∧
      1 ≤ e.nLeaf ∧ e.nLeaf ≤ e.uLeaf ∧ 1 ≤ e.subEntryBits ∧ e.subEntryBits ≤ w ∧
      env.qBits ≤ w ∧ env.vBits ≤ w ∧
      e.subTabOff = mmSubTabOff e ∧
      mmLookupEndOff e ≤ totalBits ∧
      (env.qvLayout qvLen).endBit ≤ totalBits ∧
      Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      r < e.nLeaf ∧ readPacked re.keysBase re.keyBits w s.mem r < e.uLeaf ∧
      subIdx < e.uLeaf.choose e.nLeaf ∧
      readPacked re.valsBase re.valBits w s.mem r < qvLen

private theorem realizes_leafReadPayload :
    Realizes .exact leafReadPayloadGenProg WordEncoding.encode WordEncoding.encode
      LeafReadPayloadPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_leafPayloadIdx, realizes_readOptBitsGen,
    realizes_readBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, subIdx⟩, r⟩
    dsimp only at *
    obtain ⟨totalBits, qvLen, hrad, hew, hnl_eq, hn1, hnl_u, hseb1, hsebw, hqbw, hvbw, hso_eq,
      htab_bd, hqv_bd, hfit_tb, hfr_st, hr_lt, hkey_lt, hsub_lt, hidx_lt⟩ := h
    have hw : 0 < w := Nat.zero_lt_of_lt hrad.radBits_lt
    have hrw := hrad.w_eq
    have hw_fit : w < 2 ^ w := Nat.lt_two_pow_self
    have hfr_fit : s.frontier < 2 ^ w := hmem.frontier_fits
    have hidx_fit : readPacked env.sub.re.valsBase env.sub.re.valBits w s.mem r < 2 ^ w :=
      (readPacked_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hrad.valBits_le)
    have := StrideOmega.mul_add_le_of_lt (s := env.qBits + env.vBits) hidx_lt
    dsimp only [LeafMinimapBuildEnv.qvLayout, LeafQvLayout.endBit] at hqv_bd
    have hs_mul := Nat.mul_comm subIdx env.sub.mm.uLeaf ▸
      Nat.mul_add_lt_mul_of_lt_of_lt hsub_lt hkey_lt
    have := StrideOmega.mul_add_le_of_lt (s := env.sub.mm.subEntryBits) hs_mul
    have := Nat.le_mul_of_pos_right (env.sub.mm.uLeaf.choose env.sub.mm.nLeaf * env.sub.mm.uLeaf)
      hseb1
    have := Nat.le_mul_of_pos_left env.sub.mm.uLeaf (Nat.zero_lt_of_lt hsub_lt)
    have := Nat.le_mul_of_pos_right subIdx (Nat.zero_lt_of_lt hkey_lt)
    have hsOff_lt := subTab_entry_lt_totalBits hso_eq hseb1 htab_bd hsub_lt hkey_lt
    dsimp only [mmLookupEndOff] at htab_bd
    obtain ⟨hkey_bd, _⟩ := hrad.bounds
    have hst_rp : (Memory.spec 0).clientState s
        (readPackedProg env.sub.re.keysBase 0 env.sub.re.keyBits w r) = s := rfl
    try dsimp only [ReadOptBitsPre, BitAccessPre, LeafPayloadIdxPre, Fits, readPackedGenProg]
    dsimp only [Fits] at hfit_tb
    try rw [hrw]
    try rw [hst_rp]
    try rw [clientResult_readPackedProg]
    try rw [Nat.add_zero]
    try rw [clientState_leafPayloadIdx]
    try rw [clientResult_leafPayloadIdx hrw]
    repeat rw [clientState_readOptBitsGenProg]
    try rw [clientResult_readBitsAtGenProg]
    first
    | exact ⟨env.sub.re.len, rfl, hw, hrad.keyBits_le, hnl_eq.symm ▸ hr_lt, by
        simpa only [Nat.add_zero, Fits] using hmem.frontier_fits.of_le hkey_bd⟩
    | exact ⟨hrad, hnl_eq.symm ▸ hr_lt⟩
    | exact ⟨totalBits, hew, hw, hqbw, by omega, hfr_st⟩
    | exact ⟨totalBits, hew, hw, hvbw, by omega, hfr_st⟩
    | exact ⟨totalBits, hew, hw, hsebw, hsOff_lt, hfr_st⟩
    | (simp only [readPackedGenProg, hrw, hew, hst_rp, clientResult_readPackedProg,
         Nat.add_zero, clientResult_leafPayloadIdx hrw, clientResult_readBitsAtGenProg] at *
       repeat rw [clientState_readOptBitsGenProg] at *
       try rw [clientState_leafPayloadIdx] at *
       omega)

private theorem leafReadPayload_ft {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {l : MinimapReplaceLayout}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {s : Memory.State}
    (hlay : LeafMinimapBuildLayout env w totalBits Q V qvLen)
    (hsub_lay : LeafBuildLayout env.sub w totalBits l s.frontier)
    (hrad : RadixSortValid w env.sub.re s)
    (htab : MinimapTablesRep env.sub.mm (Q * V) scheme s.mem)
    (hsorted : ∀ r : Fin env.sub.mm.nLeaf,
      readPacked env.sub.re.keysBase env.sub.re.keyBits w s.mem r.val =
        (S.orderEmbOfFin hS r).val)
    (hqv : LeafQvMatch env.sub (env.qvLayout qvLen) w Q V S hS f s.mem)
    {r : ℕ} (hr : r < env.sub.mm.nLeaf) :
    let subIdx := (Cslib.BitString.subsetEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf ⟨S, hS⟩).val
    let aFin := S.orderEmbOfFin hS ⟨r, hr⟩
    let b_r := DynamicMatching.matching scheme S hS.le ⟨aFin, S.orderEmbOfFin_mem hS ⟨r, hr⟩⟩
    LeafReadPayloadPre w ((env, subIdx), r) s ∧
    Memory.FramedTriple w s (leafReadPayloadGenProg ((env, subIdx), r)) 10 ∅ fun res t =>
      t = s ∧ res = (b_r.val, ((f aFin).1.val, (f aFin).2.val)) := by
  intro subIdx aFin b_r
  have hw : 0 < w := Nat.zero_lt_of_lt hrad.radBits_lt
  obtain ⟨hidx_lt, hq_eq, hv_eq⟩ := hqv r hr
  dsimp only [LeafMinimapBuildEnv.qvLayout] at hidx_lt hq_eq hv_eq
  have ha_eq := hsorted ⟨r, hr⟩
  dsimp only at ha_eq
  have := StrideOmega.mul_add_le_of_lt (s := env.qBits + env.vBits) hidx_lt
  have hqv_bd : env.qvBitOff + qvLen * (env.qBits + env.vBits) ≤ totalBits := hlay.qv_bd
  have hst_eq := htab.subTab_eq ⟨subIdx, (Cslib.BitString.subsetEquiv _ _ ⟨S, hS⟩).isLt⟩ aFin
  dsimp only at hst_eq
  rw [Equiv.symm_apply_apply, dite_eq_left (S.orderEmbOfFin_mem hS ⟨r, hr⟩)] at hst_eq
  have hrank : ((S.orderIsoOfFin hS).symm ⟨aFin, S.orderEmbOfFin_mem hS ⟨r, hr⟩⟩).val = r :=
    congrArg Fin.val ((S.orderIsoOfFin hS).symm_apply_apply ⟨r, hr⟩)
  have hseb1 : 1 ≤ env.sub.mm.subEntryBits := Nat.pos_of_ne_zero fun h0 => by
    have hlt := hst_eq ▸ readBitsAt_lt _ _ env.sub.mm.subEntryBits env.sub.mm.w s.mem
    rw [h0, pow_zero] at hlt
    omega
  have hsOff_lt := subTab_entry_lt_totalBits htab.subTabOff_eq hseb1 hsub_lay.tables_bd
    (Cslib.BitString.subsetEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf ⟨S, hS⟩).isLt aFin.isLt
  obtain ⟨hkey_bd, _⟩ := hrad.bounds
  have hr_a := framedTriple_readPacked0 hw (hsub_lay.nLeaf_eq.symm ▸ hr) hkey_bd
  have hr_idx := leafPayloadIdx_ft hrad (hsub_lay.nLeaf_eq.symm ▸ hr)
  have hr_q := readOptBits_ft rfl hw (by omega) hsub_lay.frontier_le
    (off := env.qvBitOff + readPacked env.sub.re.valsBase env.sub.re.valBits w s.mem r *
      (env.qBits + env.vBits)) (width := env.qBits)
  have hr_v := readOptBits_ft rfl hw (by omega) hsub_lay.frontier_le
    (off := env.qvBitOff + readPacked env.sub.re.valsBase env.sub.re.valBits w s.mem r *
      (env.qBits + env.vBits) + env.qBits) (width := env.vBits)
  have hr_s := readBitsAtGenProg_framedTriple rfl hw hsOff_lt hsub_lay.frontier_le (a :=
    ⟨env.sub.mm.streamBase, env.sub.mm.subTabOff + (subIdx * env.sub.mm.uLeaf + aFin.val) *
      env.sub.mm.subEntryBits, env.sub.mm.subEntryBits, w⟩)
  refine ⟨⟨totalBits, qvLen, hrad, hsub_lay.mm_w, hsub_lay.nLeaf_eq, htab.nLeaf_pos,
      htab.nLeaf_le_uLeaf, hseb1, hsub_lay.mm_w ▸ htab.subEntryBits_le_w, hlay.qBits_le,
      hlay.vBits_le, htab.subTabOff_eq, hsub_lay.tables_bd, hlay.qv_bd,
      hsub_lay.totalBits_fits, hsub_lay.frontier_le, hr, ha_eq.symm ▸ aFin.isLt,
      (Cslib.BitString.subsetEquiv _ _ _).isLt, hidx_lt⟩, ?_⟩
  dsimp only [leafReadPayloadGenProg]
  rw [hrad.w_eq, hsub_lay.mm_w, show (10 : ℕ) = 2 + (2 + (2 + (2 + (2 + 0)))) from rfl]
  refine hr_a.call_eq subset_rfl <| hr_idx.call_eq subset_rfl <| hr_q.call_eq subset_rfl <|
    hr_v.call_eq subset_rfl <| (ha_eq ▸ hr_s).call_eq subset_rfl ?_
  dsimp only
  have hst_eq' : readBitsAt env.sub.mm.streamBase
      (env.sub.mm.subTabOff + (subIdx * env.sub.mm.uLeaf + aFin.val) * env.sub.mm.subEntryBits)
      env.sub.mm.subEntryBits w s.mem =
      1 + ((S.orderIsoOfFin hS).symm ⟨aFin, S.orderEmbOfFin_mem hS ⟨r, hr⟩⟩).val +
        env.sub.mm.nLeaf * b_r.val :=
    hsub_lay.mm_w ▸ hst_eq
  rw [ha_eq, hst_eq']
  rw [hrank, ite_eq_right (Nat.add_pos_left (Nat.add_pos_left Nat.one_pos _) _).ne']
  exact Memory.FramedTriple.pure (by
    refine ⟨rfl, Prod.ext ?_ (Prod.ext (hsub_lay.mm_w ▸ hq_eq) (hsub_lay.mm_w ▸ hv_eq))⟩
    rw [Nat.mul_comm env.sub.mm.nLeaf b_r.val,
      show 1 + r + b_r.val * env.sub.mm.nLeaf - 1 = r + b_r.val * env.sub.mm.nLeaf by omega,
      Nat.add_mul_div_right _ _ htab.nLeaf_pos, Nat.div_eq_zero_iff.mpr (.inr hr), zero_add])

private def leafPackAndWriteSlotProg :
    (LeafMinimapBuildEnv × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | ((env, (b_r, r)), ((q_r, v_r), spillAcc)) => do
    let e := env.sub.mm
    let sw ← packLeafSpilloverGenProg (env.sp, (q_r, v_r))
    let kPowR ← readBitsAtGenProg ⟨e.streamBase, e.mmTabBitOff + r * e.hdrBits, e.hdrBits, e.w⟩
    let slotOff := env.loc.slotsBitOff + b_r * env.sp.memBits
    writeLeafSlotGenProg (⟨e.streamBase, slotOff, env.sp.memBits, e.w⟩, (sw.mLo, sw.mHi))
    pure (spillAcc + sw.spill * kPowR)

private def LeafPackAndWriteSlotPre (w : ℕ) :
    (LeafMinimapBuildEnv × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) → Memory.State → Prop
  | ((env, (b_r, r)), ((q_r, v_r), spillAcc)), s =>
    let e := env.sub.mm
    ∃ totalBits,
      e.w = w ∧ env.sp.w = w ∧ 11 ≤ w ∧
      env.sp.memBits < 2 * w ∧ 1 ≤ e.hdrBits ∧ e.hdrBits ≤ w ∧
      PackLeafSpilloverPre w (env.sp, (q_r, v_r)) s ∧
      r < e.nLeaf ∧ b_r < e.nLeaf ∧
      mmLookupEndOff e ≤ totalBits ∧
      env.slotsEndBit ≤ totalBits ∧
      spillAcc + ((Memory.spec 0).clientResult s
          (packLeafSpilloverGenProg (env.sp, (q_r, v_r)))).spill *
        readBitsAt e.streamBase (e.mmTabBitOff + r * e.hdrBits) e.hdrBits e.w s.mem < 2 ^ w ∧
      Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem realizes_leafPackAndWriteSlot :
    Realizes .exact leafPackAndWriteSlotProg WordEncoding.encode WordEncoding.encode
      LeafPackAndWriteSlotPre (fun _ _ => 0) := by
  realize [realizes_packLeafSpilloverGen, realizes_readBitsAtGen, realizes_writeLeafSlotGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, ⟨b_r, r⟩⟩, ⟨⟨q_r, v_r⟩, spillAcc⟩⟩
    obtain ⟨totalBits, hew, hspw, hw11, hmSp_lt, hhb1, hhbw, hpck_pre,
      hr_lt, hb_lt, htab_bd, hsl_bd, hacc_lt, hfit_tb, hfr⟩ := h
    have hw : 0 < w := by omega
    have hw_fit : w < 2 ^ w := Nat.lt_two_pow_self
    have hfr_fit : s.frontier < 2 ^ w := hmem.frontier_fits
    have hr_pow_lt := minimap_powK_off_lt hhb1 hr_lt.le htab_bd
    have hb_mul := StrideOmega.mul_add_le_of_lt (s := env.sp.memBits) hb_lt
    dsimp only [LeafMinimapBuildEnv.slotsEndBit] at hsl_bd
    rcases hpck_eq : (Memory.spec 0).clientResult s
        (packLeafSpilloverGenProg (env.sp, (q_r, v_r))) with ⟨k_r, mLo, mHi⟩
    rw [hpck_eq] at hacc_lt
    dsimp only [BitAccessPre, LeafSlotPre, Fits] at *
    try rw [clientState_packLeafSpilloverGenProg] at *
    try rw [clientResult_readBitsAtGenProg] at *
    try rw [clientState_readBitsAtGenProg] at *
    try dsimp only at *
    first
    | exact hpck_pre
    | exact ⟨totalBits, hew, hw, hhbw, hr_pow_lt, hfr⟩
    | exact ⟨totalBits, hew, hw, hmSp_lt.le, by omega, fun _ => by omega, hfr⟩
    | omega

private theorem leafPackAndWriteSlot_ft {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {s : Memory.State} {b_r r q_r v_r spillAcc : ℕ}
    (hlay : LeafMinimapBuildLayout env w totalBits Q V qvLen)
    (hwf : Memory.WellFormed w s) (htab : MinimapTablesRep env.sub.mm (Q * V) scheme s.mem)
    (hew : env.sub.mm.w = w) (htab_bd : mmLookupEndOff env.sub.mm ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : env.sub.mm.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hr : r < env.sub.mm.nLeaf) (hb : b_r < env.sub.mm.nLeaf) (hq : q_r < Q) (hv : v_r < V)
    (hacc_lt : spillAcc +
      (Spillover.encode env.sub.mm.nLeaf (leafQvFin (⟨q_r, hq⟩, ⟨v_r, hv⟩))).1.val *
      (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ r < 2 ^ w) :
    let enc := Spillover.encode env.sub.mm.nLeaf (leafQvFin (⟨q_r, hq⟩, ⟨v_r, hv⟩))
    LeafPackAndWriteSlotPre w ((env, (b_r, r)), ((q_r, v_r), spillAcc)) s ∧
    Memory.FramedTriple w s (leafPackAndWriteSlotProg ((env, (b_r, r)), ((q_r, v_r), spillAcc)))
      10 (env.sub.streamReg totalBits) fun acc' t =>
      acc' = spillAcc + enc.1.val * (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ r ∧
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (∀ off width,
        (off + width ≤ env.loc.slotsBitOff + b_r * env.sp.memBits ∨
          env.loc.slotsBitOff + b_r * env.sp.memBits + env.sp.memBits ≤ off) →
        readBitsAt env.sub.mm.streamBase off width w t.mem =
          readBitsAt env.sub.mm.streamBase off width w s.mem) ∧
      (∀ b : Fin env.sub.mm.nLeaf, b.val ≠ b_r →
        readLeafSlotVal env.sub.mm.streamBase
          (env.loc.slotsBitOff + b.val * env.sp.memBits) env.sp.memBits w t.mem =
        readLeafSlotVal env.sub.mm.streamBase
          (env.loc.slotsBitOff + b.val * env.sp.memBits) env.sp.memBits w s.mem) ∧
      readLeafSlotVal env.sub.mm.streamBase
        (env.loc.slotsBitOff + b_r * env.sp.memBits) env.sp.memBits w t.mem = enc.2.val := by
  intro enc
  have hw : 0 < w := lt_of_lt_of_le (by decide) hlay.w_ge
  have hmSp_lt := hlay.memBits_lt
  obtain ⟨hpck_pre, hpck_ft⟩ := packLeafSpillover_framedTriple (s := s) hlay.sp_w hlay.w_ge
    hlay.sp_valBound hlay.V_lt hlay.sp_memBits hlay.Q_le hq hv
    (spillUniv_le_pow_w_of_rep hew htab)
  have hk_res := clientResult_width w (packLeafSpilloverGenProg (env.sp, (q_r, v_r))) s ▸
    And.left (And.right hpck_ft.post)
  have hk_rd := readBitsAtGenProg_framedTriple (a := ⟨env.sub.mm.streamBase,
    env.sub.mm.mmTabBitOff + r * env.sub.mm.hdrBits, env.sub.mm.hdrBits, env.sub.mm.w⟩)
    hew hw (minimap_powK_off_lt htab.hdrBits_pos hr.le htab_bd) hfr
  have hkPowR : readBitsAt env.sub.mm.streamBase
      (env.sub.mm.mmTabBitOff + r * env.sub.mm.hdrBits) env.sub.mm.hdrBits env.sub.mm.w s.mem =
      (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ r := by
    rw [htab.powK_eq r hr.le, htab.spillRadix_eq]
  have hsl_bd_r : env.loc.slotsBitOff + b_r * env.sp.memBits + env.sp.memBits ≤ totalBits := by
    have := StrideOmega.mul_add_le_of_lt (s := env.sp.memBits) hb
    have hsb := hlay.slots_bd
    dsimp only [LeafMinimapBuildEnv.slotsEndBit] at hsb
    omega
  refine ⟨⟨totalBits, hew, hlay.sp_w, hlay.w_ge, hmSp_lt, htab.hdrBits_pos,
      hew ▸ htab.hdrBits_le_w, hpck_pre, hr, hb, htab_bd, hlay.slots_bd,
      hk_res ▸ hkPowR ▸ hacc_lt, hfit_tb, hfr⟩, ?_⟩
  dsimp only [leafPackAndWriteSlotProg]
  rw [show (10 : ℕ) = 0 + (2 + (8 + 0)) from rfl]
  refine hpck_ft.call (Set.empty_subset _) fun out t ⟨ht, hsp, hm, hlo, hhi⟩ _ => ?_
  subst ht
  refine hk_rd.call (Set.empty_subset _) fun kPowR t₂ ⟨hk2, ht₂⟩ _ => ?_
  subst ht₂
  have hk2' : kPowR = (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ r := by
    dsimp only at hk2
    exact hk2.trans (hew ▸ hkPowR)
  refine ((writeLeafSlotGenProg_framedTriple (a := ⟨env.sub.mm.streamBase,
    env.loc.slotsBitOff + b_r * env.sp.memBits, env.sp.memBits, env.sub.mm.w⟩)
    (mLo := out.mLo) (mHi := out.mHi) hew hmSp_lt.le hsl_bd_r hwf hfr).frame_mono
      (fun _ ha => by simpa only [LeafBuildEnv.streamReg, hew] using ha :
        _ ⊆ env.sub.streamReg totalBits)).call subset_rfl fun _ t₃ ht₃ _ =>
    (Memory.FramedTriple.pure ?_).frame_mono (Set.empty_subset _)
  subst ht₃
  refine ⟨by
    rw [hsp, hk2']
    rfl, rfl,
    ⟨hwf.frontier_fits, fun a => writeLeafSlot_lt_two_pow hmSp_lt.le hwf.mem_fits a⟩,
    fun off width hdisj => readBitsAt_writeLeafSlot_of_disjoint hw hdisj.symm t₂.mem,
    fun b hne => ?_,
    by dsimp only [readLeafSlotVal]
       rw [readLeafSlot_writeLeafSlot_self hw hlo hhi t₂.mem, hm]
       rfl⟩
  have hdisj_b : env.loc.slotsBitOff + b_r * env.sp.memBits + env.sp.memBits ≤
      env.loc.slotsBitOff + b.val * env.sp.memBits ∨
      env.loc.slotsBitOff + b.val * env.sp.memBits + env.sp.memBits ≤
      env.loc.slotsBitOff + b_r * env.sp.memBits := by
    rcases lt_or_gt_of_ne hne.symm with hlt | hgt
    · exact Or.inl (by stride_omega)
    · exact Or.inr (by stride_omega)
  dsimp only [readLeafSlotVal]
  rw [readLeafSlot_writeLeafSlot_of_disjoint hw hdisj_b t₂.mem]

private def leafSlotStepProg : ((LeafMinimapBuildEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((env, subIdx), r), spillAcc) => do
    let (b_r, qv) ← leafReadPayloadGenProg ((env, subIdx), r)
    leafPackAndWriteSlotProg ((env, (b_r, r)), (qv, spillAcc))

private def LeafSlotStepPre (w : ℕ) : ((LeafMinimapBuildEnv × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((env, subIdx), r), spillAcc), s =>
    LeafReadPayloadPre w ((env, subIdx), r) s ∧
    let (b_r, qv) := (Memory.spec 0).clientResult s (leafReadPayloadGenProg ((env, subIdx), r))
    LeafPackAndWriteSlotPre w ((env, (b_r, r)), (qv, spillAcc)) s

private theorem realizes_leafSlotStep :
    Realizes .exact leafSlotStepProg WordEncoding.encode WordEncoding.encode
      LeafSlotStepPre (fun _ _ => 0) := by
  realize [realizes_leafReadPayload, realizes_leafPackAndWriteSlot]
  all_goals
    clear hwords
    rcases d with ⟨⟨⟨env, subIdx⟩, r⟩, spillAcc⟩
    obtain ⟨hpre1, hpre2⟩ := h
    have hcs : (Memory.spec 0).clientState s (leafReadPayloadGenProg ((env, subIdx), r)) = s := by
      dsimp only [leafReadPayloadGenProg, readPackedGenProg]
      rw [StateTransitionSpec.clientState_bind, clientState_readPackedProg,
        StateTransitionSpec.clientState_bind, clientState_leafPayloadIdx,
        StateTransitionSpec.clientState_bind, clientState_readOptBitsGenProg,
        StateTransitionSpec.clientState_bind, clientState_readOptBitsGenProg,
        StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
      split_ifs <;> rfl
    rcases hres : (Memory.spec 0).clientResult s
        (leafReadPayloadGenProg ((env, subIdx), r)) with ⟨b_r, ⟨q_r, v_r⟩⟩
    rw [hres] at hpre2
    dsimp only at hpre2
    first
    | exact hpre1
    | rw [hcs]
      exact hpre2

private theorem leafSlotStep_ft {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {l : MinimapReplaceLayout}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {s : Memory.State} {r spillAcc : ℕ}
    (hlay : LeafMinimapBuildLayout env w totalBits Q V qvLen)
    (hsub_lay : LeafBuildLayout env.sub w totalBits l s.frontier)
    (hwf : Memory.WellFormed w s) (hrad : RadixSortValid w env.sub.re s)
    (htab : MinimapTablesRep env.sub.mm (Q * V) scheme s.mem)
    (hsorted : ∀ j : Fin env.sub.mm.nLeaf,
      readPacked env.sub.re.keysBase env.sub.re.keyBits w s.mem j.val =
        (S.orderEmbOfFin hS j).val)
    (hqv : LeafQvMatch env.sub (env.qvLayout qvLen) w Q V S hS f s.mem) (hr : r < env.sub.mm.nLeaf)
    (hacc_lt : spillAcc +
      (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS ⟨r, hr⟩)))).1.val *
      (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ r < 2 ^ w) :
    let subIdx := (Cslib.BitString.subsetEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf ⟨S, hS⟩).val
    let aFin := S.orderEmbOfFin hS ⟨r, hr⟩
    let b_r := DynamicMatching.matching scheme S hS.le ⟨aFin, S.orderEmbOfFin_mem hS ⟨r, hr⟩⟩
    let enc := Spillover.encode env.sub.mm.nLeaf (leafQvFin (f aFin))
    LeafSlotStepPre w (((env, subIdx), r), spillAcc) s ∧
    Memory.FramedTriple w s (leafSlotStepProg (((env, subIdx), r), spillAcc)) 20
      (env.sub.streamReg totalBits) fun acc' t =>
      acc' = spillAcc + enc.1.val * (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ r ∧
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (∀ off width,
        (off + width ≤ env.loc.slotsBitOff + b_r.val * env.sp.memBits ∨
          env.loc.slotsBitOff + b_r.val * env.sp.memBits + env.sp.memBits ≤ off) →
        readBitsAt env.sub.mm.streamBase off width w t.mem =
          readBitsAt env.sub.mm.streamBase off width w s.mem) ∧
      (∀ b : Fin env.sub.mm.nLeaf, b.val ≠ b_r.val →
        readLeafSlotVal env.sub.mm.streamBase
          (env.loc.slotsBitOff + b.val * env.sp.memBits) env.sp.memBits w t.mem =
        readLeafSlotVal env.sub.mm.streamBase
          (env.loc.slotsBitOff + b.val * env.sp.memBits) env.sp.memBits w s.mem) ∧
      readLeafSlotVal env.sub.mm.streamBase
        (env.loc.slotsBitOff + b_r.val * env.sp.memBits) env.sp.memBits w t.mem = enc.2.val := by
  intro subIdx aFin b_r enc
  obtain ⟨hpre1, hft1⟩ := leafReadPayload_ft hlay hsub_lay hrad htab hsorted hqv hr
  obtain ⟨hpre2, hft2⟩ := leafPackAndWriteSlot_ft hlay hwf htab hsub_lay.mm_w hsub_lay.tables_bd
    hsub_lay.totalBits_fits hsub_lay.frontier_le hr b_r.isLt (f aFin).1.isLt (f aFin).2.isLt
    hacc_lt
  obtain ⟨hst1, hres1⟩ := hft1.post
  rw [clientState_width] at hst1
  rw [clientResult_width] at hres1
  refine ⟨⟨hpre1, hres1 ▸ hpre2⟩, ?_⟩
  unfold leafSlotStepProg
  dsimp only
  exact (hft1.call (Set.empty_subset _) fun _ t ⟨ht₀, hres⟩ _ => by
    rw [ht₀, hres]
    exact hft2).mono le_rfl fun _ _ h => h

private theorem slot_step_preserves_state {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {l : MinimapReplaceLayout}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {sSort t : Memory.State}
    (hlay : LeafMinimapBuildLayout env w totalBits Q V qvLen)
    (hsub_lay : LeafBuildLayout env.sub w totalBits l sSort.frontier)
    (hrad_sort : RadixSortValid w env.sub.re sSort)
    (htab_sort : MinimapTablesRep env.sub.mm (Q * V) scheme sSort.mem)
    (hsorted : ∀ j : Fin env.sub.mm.nLeaf,
      readPacked env.sub.re.keysBase env.sub.re.keyBits w sSort.mem j.val =
        (S.orderEmbOfFin hS j).val)
    (hqv_sort : LeafQvMatch env.sub (env.qvLayout qvLen) w Q V S hS f sSort.mem)
    (hfr_t : t.frontier = sSort.frontier)
    (hmod : Memory.Modifies (env.sub.streamReg totalBits) sSort t)
    (hbits_t : ∀ off width,
      (off + width ≤ env.loc.slotsBitOff ∨ env.slotsEndBit ≤ off) →
      readBitsAt env.sub.mm.streamBase off width w t.mem =
        readBitsAt env.sub.mm.streamBase off width w sSort.mem) :
    RadixSortValid w env.sub.re t ∧
    MinimapTablesRep env.sub.mm (Q * V) scheme t.mem ∧
    (∀ j : Fin env.sub.mm.nLeaf,
      readPacked env.sub.re.keysBase env.sub.re.keyBits w t.mem j.val =
        (S.orderEmbOfFin hS j).val) ∧
    LeafQvMatch env.sub (env.qvLayout qvLen) w Q V S hS f t.mem := by
  have hw_ge := hlay.w_ge
  have hw : 0 < w := by omega
  have hwk : ∀ a ∈ env.sub.re.workReg, t.mem a = sSort.mem a := fun a ha =>
    hmod.mem_eq_of_not_mem (hfr_t ▸ hrad_sort.work_lt a ha)
      (Set.disjoint_left.mp hsub_lay.stream_disj ha)
  have hst_disj := hlay.slots_tables_disj
  dsimp only [LeafMinimapBuildEnv.slotsEndBit] at hst_disj hbits_t
  have htab_t : MinimapTablesRep env.sub.mm (Q * V) scheme t.mem :=
    htab_sort.congr fun off width hlo hhi => hsub_lay.mm_w.symm ▸ hbits_t off width
      (hst_disj.elim (fun h1 => Or.inr (by omega)) (fun h2 => Or.inl (by omega)))
  have hsorted_t : ∀ j : Fin env.sub.mm.nLeaf,
      readPacked env.sub.re.keysBase env.sub.re.keyBits w t.mem j.val =
        (S.orderEmbOfFin hS j).val := fun j => by
    rw [readPacked_congr hw (fun a ha => hwk a (by
      simp only [region_simps, Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (by
        simpa only [region_simps, hrad_sort.w_eq] using ha))))))
        (lt_of_lt_of_eq j.isLt hsub_lay.nLeaf_eq.symm), hsorted j]
  have hqv_t : LeafQvMatch env.sub (env.qvLayout qvLen) w Q V S hS f t.mem := fun j hj => by
    obtain ⟨hjl, hqj, hvj⟩ := hqv_sort j hj
    dsimp only [LeafMinimapBuildEnv.qvLayout] at hjl hqj hvj ⊢
    have hidx_eq : readPacked env.sub.re.valsBase env.sub.re.valBits w t.mem j =
        readPacked env.sub.re.valsBase env.sub.re.valBits w sSort.mem j := by
      rcases Nat.eq_zero_or_pos env.sub.re.valBits with hv0 | hv0
      · rw [hv0, readPacked_zero_bits, readPacked_zero_bits]
      · exact readPacked_congr hw (fun a ha => hwk a (by
          simp only [region_simps, hv0, ↓reduceIte, Set.mem_union]
          exact Or.inl (Or.inl (Or.inr (by
            simpa only [region_simps, hrad_sort.w_eq] using ha)))))
          (lt_of_lt_of_eq hj hsub_lay.nLeaf_eq.symm)
    have hmul := StrideOmega.mul_add_le_of_lt (s := env.qBits + env.vBits) hjl
    have hqv_disj := hlay.slots_qv_disj
    dsimp only [LeafMinimapBuildEnv.qvLayout, LeafQvLayout.endBit,
      LeafMinimapBuildEnv.slotsEndBit] at hqv_disj
    rw [hsub_lay.mm_w] at hqj hvj
    rw [hidx_eq, hsub_lay.mm_w]
    set idx := readPacked env.sub.re.valsBase env.sub.re.valBits w sSort.mem j
    exact ⟨hjl,
      (hbits_t (env.qvBitOff + idx * (env.qBits + env.vBits)) env.qBits
        (hqv_disj.elim (fun h1 => Or.inr (by omega)) (fun h2 => Or.inl (by omega)))).trans hqj,
      (hbits_t (env.qvBitOff + idx * (env.qBits + env.vBits) + env.qBits) env.vBits
        (hqv_disj.elim (fun h1 => Or.inr (by omega)) (fun h2 => Or.inl (by omega)))).trans hvj⟩
  exact ⟨hrad_sort.of_frontier hfr_t, htab_t, hsorted_t, hqv_t⟩

private theorem leafSlotLoop_framed {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {l : MinimapReplaceLayout}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {sSort : Memory.State}
    (hlay : LeafMinimapBuildLayout env w totalBits Q V qvLen)
    (hsub_lay : LeafBuildLayout env.sub w totalBits l sSort.frontier)
    (hwf_sort : Memory.WellFormed w sSort) (hrad_sort : RadixSortValid w env.sub.re sSort)
    (htab_sort : MinimapTablesRep env.sub.mm (Q * V) scheme sSort.mem)
    (hsorted : ∀ j : Fin env.sub.mm.nLeaf,
      readPacked env.sub.re.keysBase env.sub.re.keyBits w sSort.mem j.val =
        (S.orderEmbOfFin hS j).val)
    (hqv_sort : LeafQvMatch env.sub (env.qvLayout qvLen) w Q V S hS f sSort.mem) :
    let subIdx := (Cslib.BitString.subsetEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf ⟨S, hS⟩).val
    let K := Spillover.spillUniv (Q * V) env.sub.mm.nLeaf
    let sv' (r : Fin env.sub.mm.nLeaf) : Fin K :=
      (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).1
    let slotWord (r : Fin env.sub.mm.nLeaf) :
        Fin (2 ^ Spillover.memBits (Q * V) env.sub.mm.nLeaf) :=
      (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).2
    let bOf (r : Fin env.sub.mm.nLeaf) : Fin env.sub.mm.nLeaf :=
      DynamicMatching.matching scheme S hS.le ⟨S.orderEmbOfFin hS r, S.orderEmbOfFin_mem hS r⟩
    forRangeFoldSafe leafSlotStepProg LeafSlotStepPre w (env, subIdx) env.sub.mm.nLeaf 0 sSort ∧
    Memory.FramedTriple w sSort
      (forRangeFoldProg leafSlotStepProg (env, subIdx) env.sub.mm.nLeaf 0)
      (20 * env.sub.mm.nLeaf) (env.sub.streamReg totalBits) fun spillAcc sSlot =>
      spillAcc = (finFunctionFinEquiv sv').val ∧
      sSlot.frontier = sSort.frontier ∧ Memory.WellFormed w sSlot ∧
      MinimapTablesRep env.sub.mm (Q * V) scheme sSlot.mem ∧
      (∀ off width,
        (off + width ≤ env.loc.slotsBitOff ∨ env.slotsEndBit ≤ off) →
        readBitsAt env.sub.mm.streamBase off width w sSlot.mem =
          readBitsAt env.sub.mm.streamBase off width w sSort.mem) ∧
      (∀ r : Fin env.sub.mm.nLeaf,
        readLeafSlotVal env.sub.mm.streamBase
          (env.loc.slotsBitOff + (bOf r).val * env.sp.memBits) env.sp.memBits w sSlot.mem =
          (slotWord r).val) := by
  intro subIdx K sv' slotWord bOf
  have hKn_le_w : K ^ env.sub.mm.nLeaf ≤ 2 ^ w :=
    ((Nat.le_mul_of_pos_left (K ^ env.sub.mm.nLeaf)
      (Nat.choose_pos htab_sort.nLeaf_le_uLeaf)).trans htab_sort.hdrUniv_le_pow).trans
      (Nat.pow_le_pow_right two_pos (hsub_lay.mm_w ▸ htab_sort.hdrBits_le_w))
  let ps (k : ℕ) : ℕ := ∑ j ∈ Finset.range k,
    (if hj : j < env.sub.mm.nLeaf then (sv' ⟨j, hj⟩).val else 0) * K ^ j
  have hps_fin : ps env.sub.mm.nLeaf = (finFunctionFinEquiv sv').val := by
    dsimp only [ps]
    rw [finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range (fun j =>
      (if hj : j < env.sub.mm.nLeaf then (sv' ⟨j, hj⟩).val else 0) * K ^ j)]
    exact Finset.sum_congr rfl fun j _ => by rw [dite_eq_left j.isLt]
  have hbOf_inj : Function.Injective bOf := fun r₁ r₂ heq =>
    (S.orderEmbOfFin hS).injective (congrArg Subtype.val
      ((DynamicMatching.matching scheme S hS.le).injective heq))
  let inv (k acc : ℕ) (t : Memory.State) : Prop :=
    acc = ps k ∧ t.frontier = sSort.frontier ∧ Memory.WellFormed w t ∧
    (∀ off width, (off + width ≤ env.loc.slotsBitOff ∨ env.slotsEndBit ≤ off) →
      readBitsAt env.sub.mm.streamBase off width w t.mem =
        readBitsAt env.sub.mm.streamBase off width w sSort.mem) ∧
    (∀ j, j < k → (hj : j < env.sub.mm.nLeaf) →
      readLeafSlotVal env.sub.mm.streamBase
        (env.loc.slotsBitOff + (bOf ⟨j, hj⟩).val * env.sp.memBits) env.sp.memBits w t.mem =
        (slotWord ⟨j, hj⟩).val)
  refine forRangeFoldProg_framed inv ⟨rfl, rfl, hwf_sort, fun _ _ _ => rfl,
      fun _ hj _ => False.elim (Nat.not_lt_zero _ hj)⟩
    (fun r hr acc t ⟨hacc, hfr_t, hwf_t, hbits_t, hslots_t⟩ hmod => by
      subst acc
      obtain ⟨hrad_t, htab_t, hsorted_t, hqv_t⟩ := slot_step_preserves_state hlay hsub_lay
        hrad_sort htab_sort hsorted hqv_sort hfr_t hmod hbits_t
      have hps_succ : ps (r + 1) = ps r + (sv' ⟨r, hr⟩).val * K ^ r := by
        dsimp only [ps]
        rw [Finset.sum_range_succ, dite_eq_left hr]
      have hle : ps (r + 1) ≤ ps env.sub.mm.nLeaf :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hr)
      have hps_lt_w : ps r + (sv' ⟨r, hr⟩).val * K ^ r < 2 ^ w :=
        hps_succ ▸ hle.trans_lt ((hps_fin ▸ (finFunctionFinEquiv sv').isLt).trans_le hKn_le_w)
      obtain ⟨hsf, hft⟩ := leafSlotStep_ft hlay
        { hsub_lay with frontier_le := hfr_t.symm ▸ hsub_lay.frontier_le } hwf_t hrad_t htab_t
        hsorted_t hqv_t hr hps_lt_w
      refine ⟨hsf, hft.mono le_rfl fun acc' t' ⟨hacc', hfr', hwf', hbits', hpres', hslot'⟩ =>
        ⟨hacc'.trans hps_succ.symm, hfr'.trans hfr_t, hwf', fun off width hdisj => ?_,
          fun j hj1 hjn => ?_⟩⟩
      · have hbm := StrideOmega.mul_add_le_of_lt (s := env.sp.memBits) (bOf ⟨r, hr⟩).isLt
        dsimp only [bOf, LeafMinimapBuildEnv.slotsEndBit] at hbm hdisj
        rw [hbits' off width (hdisj.elim (fun h1 => Or.inl (by omega))
          (fun h2 => Or.inr (by omega)))]
        exact hbits_t off width hdisj
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj1) with rfl | hlt_j
        · exact hslot'
        · have hne : (bOf ⟨j, hjn⟩).val ≠ (bOf ⟨r, hr⟩).val := fun hv =>
            hlt_j.ne (congrArg Fin.val (hbOf_inj (Fin.ext hv)))
          exact (hpres' (bOf ⟨j, hjn⟩) hne).trans (hslots_t j hlt_j hjn))
    fun acc sSlot ⟨hacc, hfr_slot, hwf_slot, hbits_slot, hslots_fin⟩ _ => by
      have hst := hlay.slots_tables_disj
      dsimp only [LeafMinimapBuildEnv.slotsEndBit] at hst hbits_slot
      exact ⟨hacc.trans hps_fin, hfr_slot, hwf_slot,
        htab_sort.congr (fun off width hlo hhi => hsub_lay.mm_w.symm ▸ hbits_slot off width
          (hst.elim (fun h1 => Or.inr (by omega)) (fun h2 => Or.inl (by omega)))),
        hbits_slot, fun r => hslots_fin r.val r.isLt r.isLt⟩

private def leafWriteHdrProg : LeafMinimapBuildEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (env, (subIdx, spillAcc)) => do
    let e := env.sub.mm
    let kPowN ← readBitsAtGenProg
      ⟨e.streamBase, e.mmTabBitOff + e.nLeaf * e.hdrBits, e.hdrBits, e.w⟩
    let hdr := spillAcc + kPowN * subIdx
    writeBitsAtGenProg (⟨e.streamBase, env.loc.hdrBitOff, e.hdrBits, e.w⟩, hdr)

private def LeafWriteHdrPre (w : ℕ) : LeafMinimapBuildEnv × (ℕ × ℕ) → Memory.State → Prop
  | (env, (subIdx, spillAcc)), s =>
    let e := env.sub.mm
    ∃ totalBits,
      e.w = w ∧ 0 < w ∧ 1 ≤ e.hdrBits ∧ e.hdrBits ≤ w ∧
      mmLookupEndOff e ≤ totalBits ∧
      env.loc.hdrBitOff + e.hdrBits ≤ totalBits ∧
      spillAcc + readBitsAt e.streamBase (e.mmTabBitOff + e.nLeaf * e.hdrBits) e.hdrBits e.w s.mem *
        subIdx < 2 ^ w ∧
      Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem realizes_leafWriteHdr :
    Realizes .exact leafWriteHdrProg WordEncoding.encode WordEncoding.encode
      LeafWriteHdrPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, ⟨subIdx, spillAcc⟩⟩
    obtain ⟨totalBits, hew, hw, hhb1, hhbw, htab_bd, hhdr_bd, hhdr_lt, hfit_tb, hfr⟩ := h
    have hw_fit : w < 2 ^ w := Nat.lt_two_pow_self
    have hfr_fit : s.frontier < 2 ^ w := hmem.frontier_fits
    have hpowN_lt := minimap_powK_off_lt hhb1 le_rfl htab_bd
    have hhdr_lt_tb : env.loc.hdrBitOff < totalBits := by omega
    dsimp only [BitAccessPre, Fits] at *
    try rw [clientResult_readBitsAtGenProg] at *
    try rw [clientState_readBitsAtGenProg] at *
    try dsimp only at *
    first
    | exact ⟨totalBits, hew, hw, hhbw, hpowN_lt, hfr⟩
    | exact ⟨totalBits, hew, hw, hhbw, hhdr_lt_tb, hfr⟩
    | omega

private theorem leafWriteHdr_ft {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {sSlot : Memory.State}
    {sv' : Fin env.sub.mm.nLeaf → Fin (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf)}
    (hlay : LeafMinimapBuildLayout env w totalBits Q V qvLen)
    (hwf_slot : Memory.WellFormed w sSlot)
    (htab_slot : MinimapTablesRep env.sub.mm (Q * V) scheme sSlot.mem)
    (hew : env.sub.mm.w = w) (htab_bd : mmLookupEndOff env.sub.mm ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr_slot : env.sub.mm.streamBase + packedWords totalBits 1 w ≤ sSlot.frontier) :
    let subIdxFin := Cslib.BitString.subsetEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf ⟨S, hS⟩
    let hdrVal := (finFunctionFinEquiv sv').val +
      (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ env.sub.mm.nLeaf * subIdxFin.val
    LeafWriteHdrPre w (env, (subIdxFin.val, (finFunctionFinEquiv sv').val)) sSlot ∧
    Memory.FramedTriple w sSlot
      (leafWriteHdrProg (env, (subIdxFin.val, (finFunctionFinEquiv sv').val)))
      6 (env.sub.streamReg totalBits) fun _ s₁ =>
      Memory.WellFormed w s₁ ∧ s₁.frontier = sSlot.frontier ∧
      MinimapTablesRep env.sub.mm (Q * V) scheme s₁.mem ∧
      readBitsAt env.sub.mm.streamBase env.loc.hdrBitOff env.sub.mm.hdrBits w s₁.mem = hdrVal ∧
      (∀ off width,
        (off + width ≤ env.loc.hdrBitOff ∨ env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ off) →
        readBitsAt env.sub.mm.streamBase off width w s₁.mem =
          readBitsAt env.sub.mm.streamBase off width w sSlot.mem) := by
  intro subIdxFin hdrVal
  have hw_ge := hlay.w_ge
  have hw : 0 < w := by omega
  have hkPowN_eq : readBitsAt env.sub.mm.streamBase
      (env.sub.mm.mmTabBitOff + env.sub.mm.nLeaf * env.sub.mm.hdrBits)
      env.sub.mm.hdrBits env.sub.mm.w sSlot.mem =
      (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ env.sub.mm.nLeaf := by
    rw [htab_slot.powK_eq env.sub.mm.nLeaf le_rfl, htab_slot.spillRadix_eq]
  have hhdr_lt_pow : hdrVal < 2 ^ env.sub.mm.hdrBits :=
    header_add_mul_lt_pow htab_slot.hdrUniv_le_pow (finFunctionFinEquiv sv').isLt subIdxFin.isLt
  have hhdr_lt_w : hdrVal < 2 ^ w :=
    hhdr_lt_pow.trans_le (Nat.pow_le_pow_right two_pos (hew ▸ htab_slot.hdrBits_le_w))
  have hpowN_off := minimap_powK_off_lt htab_slot.hdrBits_pos le_rfl htab_bd
  have hr_k : Memory.FramedTriple w sSlot
      (readBitsAtGenProg ⟨env.sub.mm.streamBase,
        env.sub.mm.mmTabBitOff + env.sub.mm.nLeaf * env.sub.mm.hdrBits,
        env.sub.mm.hdrBits, env.sub.mm.w⟩) 2 ∅ fun x t =>
      x = (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ env.sub.mm.nLeaf ∧ t = sSlot :=
    (readBitsAtGenProg_framedTriple hew hw hpowN_off hfr_slot).mono le_rfl fun _ _ ⟨hx, ht⟩ =>
      ⟨hx.trans (hew ▸ hkPowN_eq), ht⟩
  have hhdr_off : env.loc.hdrBitOff < totalBits := by
    have := hlay.hdr_bd
    have := htab_slot.hdrBits_pos
    omega
  have hw_hdr : Memory.FramedTriple w sSlot (writeBitsAtGenProg (⟨env.sub.mm.streamBase,
      env.loc.hdrBitOff, env.sub.mm.hdrBits, env.sub.mm.w⟩, hdrVal)) 4
      (env.sub.streamReg totalBits) fun _ t =>
      t = { mem := writeBitsAt env.sub.mm.streamBase env.loc.hdrBitOff env.sub.mm.hdrBits w
              sSlot.mem hdrVal,
            frontier := sSlot.frontier } :=
    (writeBitsAtGenProg_framedTriple (a := ⟨env.sub.mm.streamBase, env.loc.hdrBitOff,
      env.sub.mm.hdrBits, env.sub.mm.w⟩) (val := hdrVal) hew (hew ▸ htab_slot.hdrBits_le_w)
      hhdr_off hwf_slot hfr_slot).frame_mono fun _ ha => by
        simpa only [LeafBuildEnv.streamReg, hew] using ha
  refine ⟨⟨totalBits, hew, hw, htab_slot.hdrBits_pos, hew ▸ htab_slot.hdrBits_le_w,
      htab_bd, hlay.hdr_bd, by rwa [hkPowN_eq], hfit_tb, hfr_slot⟩, ?_⟩
  unfold leafWriteHdrProg
  dsimp only
  exact (hr_k.call (Set.empty_subset _) fun _ t ⟨hx, ht⟩ _ => by
    dsimp only [hdrVal] at hw_hdr
    rw [hx, ht]
    exact hw_hdr).mono (by omega) fun _ s₁ hs₁ => by
      subst hs₁
      exact ⟨hwf_slot.writeBitsAt (hew ▸ htab_slot.hdrBits_le_w) hdrVal, rfl,
        htab_slot.congr (fun off width h1 h2 => hew.symm ▸ readBitsAt_writeBitsAt_of_disjoint
          (bitPos := env.loc.hdrBitOff) (k := env.sub.mm.hdrBits) (bitPos' := off)
          (k' := width) hw (hlay.hdr_tables_disj.elim (fun ha => Or.inl (by omega))
            (fun hb => Or.inr (by omega))) sSlot.mem _),
        readBitsAt_writeBitsAt_self _ _ _ _ _ hhdr_lt_pow,
        fun off width hdisj => readBitsAt_writeBitsAt_of_disjoint (bitPos := env.loc.hdrBitOff)
          (k := env.sub.mm.hdrBits) (bitPos' := off) (k' := width) hw hdisj.symm sSlot.mem _⟩

private theorem leafMinimapRep_of_header_and_slots {w Q V : ℕ} {env : LeafMinimapBuildEnv}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} (hS : S.card = env.sub.mm.nLeaf)
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {mem : ℕ → ℕ}
    (hew : env.sub.mm.w = w) (hsp_m : env.sp.memBits = Spillover.memBits (Q * V) env.sub.mm.nLeaf)
    (hhdr : readBitsAt env.sub.mm.streamBase env.loc.hdrBitOff env.sub.mm.hdrBits w mem =
      (finFunctionFinEquiv fun r : Fin env.sub.mm.nLeaf =>
        (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).1).val +
        (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) ^ env.sub.mm.nLeaf *
          (Cslib.BitString.subsetEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf ⟨S, hS⟩).val)
    (hslots : ∀ r : Fin env.sub.mm.nLeaf,
      readLeafSlotVal env.sub.mm.streamBase
        (env.loc.slotsBitOff +
          (DynamicMatching.matching scheme S hS.le
            ⟨S.orderEmbOfFin hS r, S.orderEmbOfFin_mem hS r⟩).val * env.sp.memBits)
        env.sp.memBits w mem =
        (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).2.val) :
    let hbDict := leafBuildDict_valuesBounded S f
    let hdDict := leafBuildDict_dom_card S hS f
    LeafMinimapRep env.sub.mm env.sp.memBits (Q * V) scheme env.loc
      (Minimap.encode le_rfl scheme (leafBuildDict S f) hbDict hdDict) mem := by
  intro hbDict hdDict
  let sv' : Fin env.sub.mm.nLeaf → Fin (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) := fun r =>
    (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).1
  let enc' : Minimap.FixedEncoded env.sub.mm.uLeaf env.sub.mm.nLeaf (Q * V) :=
    { header := Minimap.headerEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf
        (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf) (⟨S, hS⟩, sv')
      slots := fun b =>
        ⟨readLeafSlotVal env.sub.mm.streamBase (env.loc.slotsBitOff + b.val * env.sp.memBits)
            env.sp.memBits w mem, by
          obtain ⟨_, _, hrb⟩ :=
            readLeafSlot_bounds env.sub.mm.streamBase (env.loc.slotsBitOff + b.val * env.sp.memBits)
              env.sp.memBits env.sub.mm.w mem
          exact hsp_m ▸ hew ▸ hrb⟩ }
  have hdec : (Minimap.headerEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf
      (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf)).symm enc'.header = (⟨S, hS⟩, sv') :=
    Equiv.symm_apply_apply _ _
  have hq : Minimap.query scheme enc' = leafBuildDict S f := by
    funext u
    dsimp only [Minimap.query, Minimap.queryFin, leafBuildDict]
    by_cases hu : u ∈ S
    · rw [Minimap.lookupHeader_of_mem le_rfl scheme enc'.header (hdec ▸ hu)]
      set r := (S.orderIsoOfFin hS).symm ⟨u, hu⟩
      have hu_emb : S.orderEmbOfFin hS r = u :=
        congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨u, hu⟩)
      have hsl_eq : enc'.slots (DynamicMatching.matching scheme S hS.le ⟨u, hu⟩) =
          (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f u))).2 :=
        Fin.ext (by simpa only [hu_emb] using hslots r)
      have hsve : sv' r = (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f u))).1 := by
        simp only [sv', hu_emb]
      have hgen : ∀ (dec : { S' : Finset (Fin env.sub.mm.uLeaf) // S'.card = env.sub.mm.nLeaf } ×
            (Fin env.sub.mm.nLeaf → Fin (Spillover.spillUniv (Q * V) env.sub.mm.nLeaf)))
          (hu' : u ∈ dec.1.val), dec = (⟨S, hS⟩, sv') →
          Option.map Fin.val (Spillover.decode? env.sub.mm.nLeaf
            (dec.2 ((dec.1.val.orderIsoOfFin dec.1.property).symm ⟨u, hu'⟩),
              enc'.slots (DynamicMatching.matching scheme dec.1.val dec.1.property.le
                ⟨u, hu'⟩))) =
          some ((f u).1.val * V + (f u).2.val) := by
        rintro _ hu' rfl
        dsimp only
        rw [hsl_eq, hsve]
        exact congrArg (Option.map Fin.val) (Spillover.decode?_encode _ _)
      simpa only [hu, ↓reduceIte] using hgen _ _ hdec
    · rw [Minimap.lookupHeader_of_notMem scheme (hdec ▸ hu), ite_eq_right hu]
      rfl
  have hwf_enc' : Minimap.WellFormed le_rfl scheme enc' :=
    (Minimap.wellFormed_iff_query_isSome le_rfl scheme enc').mpr fun u hu => by
      have huS : u ∈ S := by rwa [Minimap.activeSet_eq_headerEquiv_symm, hdec] at hu
      rw [hq]
      simp only [leafBuildDict, huS, ↓reduceIte, Option.isSome_some]
  have henc : enc' = Minimap.encode le_rfl scheme (leafBuildDict S f) hbDict hdDict :=
    Minimap.eq_of_query_eq_fixed scheme hwf_enc' (Minimap.wellFormed_encode le_rfl scheme _ _ _)
      (hq.trans
        (funext (Minimap.query_encode le_rfl scheme (leafBuildDict S f) hbDict hdDict)).symm)
  rw [← henc]
  refine ⟨hwf_enc', ?_, fun b => hew ▸ rfl⟩
  rw [hew, hhdr, ← Minimap.val_headerEquiv]

/-- Worst-case deterministic memory cost bound for `minimapBuildLeafGenProg`. -/
@[expose] def minimapBuildLeafCost (env : LeafMinimapBuildEnv) : ℕ :=
  minimapBuildSubidxCost env.sub + 20 * env.sub.mm.nLeaf + 6

/-- Parameter-free Word-RAM program sorting `nLeaf` `(keyId, payloadIdx)` pairs, writing all
`nLeaf` leaf spillover slots, and writing the leaf header. -/
def minimapBuildLeafGenProg (env : LeafMinimapBuildEnv) : Memory.Prog Unit := do
  let subIdx ← minimapBuildSubidxProg env.sub
  let spillAcc ← forRangeFoldProg leafSlotStepProg (env, subIdx) env.sub.mm.nLeaf 0
  leafWriteHdrProg (env, (subIdx, spillAcc))

/-- Safety domain for parameter-free Word-RAM realization of `minimapBuildLeafGenProg`. -/
@[expose] def MinimapBuildLeafPre (w : ℕ) (env : LeafMinimapBuildEnv)
    (s : Memory.State) : Prop :=
  ∃ (totalBits Q V qvLen : ℕ) (l : MinimapReplaceLayout)
    (scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf)
    (S : Finset (Fin env.sub.mm.uLeaf)) (hS : S.card = env.sub.mm.nLeaf)
    (f : Fin env.sub.mm.uLeaf → Fin Q × Fin V),
    env.Valid w totalBits Q V qvLen l scheme S hS f s

private theorem minimapBuildLeaf_safe_and_ft {w totalBits Q V qvLen : ℕ}
    {env : LeafMinimapBuildEnv} {l : MinimapReplaceLayout}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hv₀ : env.Valid w totalBits Q V qvLen l scheme S hS f s₀) :
    let subIdx := (Cslib.BitString.subsetEquiv env.sub.mm.uLeaf env.sub.mm.nLeaf ⟨S, hS⟩).val
    let K := Spillover.spillUniv (Q * V) env.sub.mm.nLeaf
    let sv' (r : Fin env.sub.mm.nLeaf) : Fin K :=
      (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).1
    let sSort := (Memory.spec 0).clientState s₀ (minimapBuildSubidxProg env.sub)
    let subRes := (Memory.spec 0).clientResult s₀ (minimapBuildSubidxProg env.sub)
    let spillAcc := (Memory.spec 0).clientResult sSort
      (forRangeFoldProg leafSlotStepProg (env, subRes) env.sub.mm.nLeaf 0)
    let sSlot := (Memory.spec 0).clientState sSort
      (forRangeFoldProg leafSlotStepProg (env, subRes) env.sub.mm.nLeaf 0)
    MinimapBuildSubidxPre w env.sub s₀ ∧
    forRangeFoldSafe leafSlotStepProg LeafSlotStepPre w (env, subRes) env.sub.mm.nLeaf 0 sSort ∧
    LeafWriteHdrPre w (env, (subRes, spillAcc)) sSlot ∧
    Memory.FramedTriple w s₀ (minimapBuildLeafGenProg env)
      (minimapBuildLeafCost env) (env.writeReg totalBits) fun _ s₁ =>
      Memory.WellFormed w s₁ ∧ s₁.frontier = s₀.frontier ∧
      MinimapTablesRep env.sub.mm (Q * V) scheme s₁.mem ∧
      readBitsAt env.sub.mm.streamBase env.loc.hdrBitOff env.sub.mm.hdrBits w s₁.mem =
        (finFunctionFinEquiv sv').val + K ^ env.sub.mm.nLeaf * subIdx ∧
      (∀ r : Fin env.sub.mm.nLeaf,
        readLeafSlotVal env.sub.mm.streamBase
          (env.loc.slotsBitOff + (DynamicMatching.matching scheme S hS.le
            ⟨S.orderEmbOfFin hS r, S.orderEmbOfFin_mem hS r⟩).val * env.sp.memBits)
          env.sp.memBits w s₁.mem =
          (Spillover.encode env.sub.mm.nLeaf (leafQvFin (f (S.orderEmbOfFin hS r)))).2.val) ∧
      (∀ off width, off + width ≤ totalBits →
        (off + width ≤ env.loc.slotsBitOff ∨ env.slotsEndBit ≤ off) →
        (off + width ≤ env.loc.hdrBitOff ∨ env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ off) →
        readBitsAt env.sub.mm.streamBase off width w s₁.mem =
          readBitsAt env.sub.mm.streamBase off width w s₀.mem) := by
  intro subIdx K sv' sSort subRes spillAcc sSlot
  have hw : 0 < w := lt_of_lt_of_le (by decide) hv₀.w_ge
  obtain ⟨subRes', sSort', hsub_r, hst_sort, hft_sub_eq, _,
      ⟨hsub_eq, hwf_sort, hfr_sort, hrad_sort, htab_sort, hstream_sort, horder, hqv⟩⟩ :=
    (minimapBuildSubidxProg_ft hwf₀ hv₀.sub_valid hv₀.qv_bd hv₀.qv_in).exists_eq
  subst hst_sort
  obtain ⟨hsafe_sl, hft_sl⟩ := leafSlotLoop_framed hv₀.toLayout
    { hv₀.sub_valid.toLayout with frontier_le := hfr_sort.symm ▸ hv₀.sub_valid.frontier_le }
    hwf_sort hrad_sort htab_sort horder hqv
  obtain ⟨spRes', sSlot', hsp_r, hst_slot, hft_sl_eq, _,
      ⟨hsp_eq, hfr_sl, hwf_sl, htab_sl, hbits_sl, hslots_sl⟩⟩ := hft_sl.exists_eq
  subst hst_slot
  obtain ⟨hwh_pre, hft_wh⟩ := leafWriteHdr_ft hv₀.toLayout hwf_sl htab_sl hv₀.sub_valid.mm_w
    hv₀.sub_valid.tables_bd hv₀.sub_valid.totalBits_fits (hfr_sl ▸ hfr_sort ▸
    hv₀.sub_valid.frontier_le)
  have hsub_val : subRes = subIdx := hsub_r.trans hsub_eq
  refine ⟨⟨totalBits, Q * V, l, scheme, S, hS, hv₀.sub_valid⟩,
      hsub_val.symm ▸ hsafe_sl, ?_, ?_⟩
  · dsimp only [spillAcc, sSlot]
    rw [hsub_val, hsp_r.trans hsp_eq]
    exact hwh_pre
  unfold minimapBuildLeafGenProg minimapBuildLeafCost LeafMinimapBuildEnv.writeReg
  rw [Nat.add_assoc]
  refine hft_sub_eq.call Set.subset_union_left fun subRes' sSort' ⟨hx1, hs1⟩ _ => ?_
  rw [hs1, hx1, hsub_eq]
  refine (hft_sl_eq.call subset_rfl fun spRes'' sSlot'' ⟨hx2, hs2⟩ _ => ?_).frame_mono
    Set.subset_union_right
  rw [hs2, hx2, hsp_eq]
  refine hft_wh.mono le_rfl fun _ s₁ ⟨hwf₁, hfr₁, htab₁, hhdr₁, hbits₁⟩ =>
    ⟨hwf₁, hfr₁.trans (hfr_sl.trans hfr_sort), htab₁, hhdr₁, fun r => ?_,
      fun off width hbd h1 h2 => ?_⟩
  · set b_r := DynamicMatching.matching scheme S hS.le
      ⟨S.orderEmbOfFin hS r, S.orderEmbOfFin_mem hS r⟩
    have hdisj : env.loc.slotsBitOff + b_r.val * env.sp.memBits + env.sp.memBits ≤
        env.loc.hdrBitOff ∨ env.loc.hdrBitOff + env.sub.mm.hdrBits ≤
        env.loc.slotsBitOff + b_r.val * env.sp.memBits := by
      have hbm := StrideOmega.mul_add_le_of_lt (s := env.sp.memBits) b_r.isLt
      have hs := hv₀.hdr_slots_disj
      dsimp only [LeafMinimapBuildEnv.slotsEndBit] at hs
      exact hs.elim (fun ha => Or.inr (by omega)) (fun hb => Or.inl (by omega))
    refine Eq.trans ?_ (hslots_sl r)
    dsimp only [readLeafSlotVal, readLeafSlot]
    split_ifs
    · rfl
    · rw [hbits₁ _ _ hdisj]
    · rw [hbits₁ _ w (hdisj.elim (fun ha => Or.inl (by omega)) (fun hb => Or.inr (by omega))),
        hbits₁ _ (env.sp.memBits - w)
          (hdisj.elim (fun ha => Or.inl (by omega)) (fun hb => Or.inr (by omega)))]
  · rw [hbits₁ off width h2, hbits_sl off width h1]
    exact readBitsAt_congr_of_add_le hw hbd fun a ha1 ha2 =>
      hstream_sort a ⟨ha1, by simpa only [hv₀.sub_valid.mm_w] using ha2⟩

/-- `Memory.FramedTriple` specification of `minimapBuildLeafGenProg` certifying
`Memory.WellFormed`, `s₁.frontier = s₀.frontier`, `MinimapTablesRep` preservation,
`LeafMinimapRep` for `Minimap.encode`, and preservation of disjoint bitstream slices. -/
theorem minimapBuildLeafProg_ft {w totalBits Q V qvLen : ℕ} {env : LeafMinimapBuildEnv}
    {l : MinimapReplaceLayout}
    {scheme : DynamicMatching.Scheme env.sub.mm.uLeaf env.sub.mm.nLeaf}
    {S : Finset (Fin env.sub.mm.uLeaf)} {hS : S.card = env.sub.mm.nLeaf}
    {f : Fin env.sub.mm.uLeaf → Fin Q × Fin V} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀)
    (hv₀ : env.Valid w totalBits Q V qvLen l scheme S hS f s₀) :
    let hbDict := leafBuildDict_valuesBounded S f
    let hdDict := leafBuildDict_dom_card S hS f
    Memory.FramedTriple w s₀ (minimapBuildLeafGenProg env)
      (minimapBuildLeafCost env) (env.writeReg totalBits) fun _ s₁ =>
      Memory.WellFormed w s₁ ∧ s₁.frontier = s₀.frontier ∧
      MinimapTablesRep env.sub.mm (Q * V) scheme s₁.mem ∧
      LeafMinimapRep env.sub.mm env.sp.memBits (Q * V) scheme env.loc
        (Minimap.encode le_rfl scheme (leafBuildDict S f) hbDict hdDict) s₁.mem ∧
      (∀ off width, off + width ≤ totalBits →
        (off + width ≤ env.loc.slotsBitOff ∨ env.slotsEndBit ≤ off) →
        (off + width ≤ env.loc.hdrBitOff ∨ env.loc.hdrBitOff + env.sub.mm.hdrBits ≤ off) →
        readBitsAt env.sub.mm.streamBase off width w s₁.mem =
          readBitsAt env.sub.mm.streamBase off width w s₀.mem) := by
  obtain ⟨_, _, _, hft⟩ := minimapBuildLeaf_safe_and_ft hwf₀ hv₀
  refine hft.mono le_rfl fun _ _ ⟨hwf₁, hfr₁, htab₁, hhdr₁, hslots₁, hbits₁⟩ =>
    ⟨hwf₁, hfr₁, htab₁, leafMinimapRep_of_header_and_slots hS hv₀.sub_valid.mm_w hv₀.sp_memBits
      hhdr₁ hslots₁, hbits₁⟩

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`minimapBuildLeafGenProg`. -/
theorem realizes_minimapBuildLeaf :
    Realizes .exact minimapBuildLeafGenProg WordEncoding.encode WordEncoding.encode
      MinimapBuildLeafPre (fun _ _ => 0) := by
  have hslotLoop := realizes_forRangeFoldProg realizes_leafSlotStep fun ⟨⟨env, r⟩, acc⟩ s => by
    dsimp only [leafSlotStepProg, leafReadPayloadGenProg]
    rw [memoryCost_bind', memoryCost_bind', memoryCost_readPackedGen]
    omega
  unfold minimapBuildLeafGenProg
  realize [realizes_minimapBuildSubidx, hslotLoop, realizes_leafWriteHdr]
  all_goals
    clear hwords
    rename' d => env
    obtain ⟨totalBits, Q, V, qvLen, l, scheme, S, hS, f, hv⟩ := h
    obtain ⟨hsub_pre, hslot_safe, hwh_pre, _⟩ := minimapBuildLeaf_safe_and_ft hmem hv
    first
    | exact hsub_pre
    | exact hslot_safe
    | exact hwh_pre

/-! ## Non-Vacuity Check -/

private def testLeafMem (a : ℕ) : ℕ :=
  if a = 0 then 1 else if a = 3 then 2 else if a = 15 then 321 else if a = 16 then 178
  else if a = 17 then 1073 else if a = 18 then 449 else if a = 19 then 768
  else if a = 20 then 1 else 0

private def testLeafEnv : LeafMinimapBuildEnv :=
  { sub := ⟨⟨11, 15, 2, 2, 2, 3, 3, 18, 27⟩, ⟨0, 3, 6, 9, 12, 3, 2, 1, 1, 1, 2, 11⟩,
      0, 2, 1⟩
    qvBitOff := 33, qBits := 7, vBits := 6, sp := ⟨11, 64, 0, 32, 12⟩, loc := ⟨83, 59⟩ }

private abbrev testScheme : DynamicMatching.Scheme 2 2 :=
  fun _ => Equiv.swap (1 : Fin 4) (2 : Fin 4)

private theorem testLeaf_valid :
    Memory.WellFormed 11 ⟨testLeafMem, 25⟩ ∧
    testLeafEnv.Valid 11 86 128 64 2 ⟨2, 2, 33, 0, 0⟩ testScheme
      Finset.univ (Finset.card_fin 2) ![(64, 5), (65, 3)] ⟨testLeafMem, 25⟩ := by
  have hpw1 : packedWords 2 1 11 = 3 := by decide
  have hwf : Memory.WellFormed 11 ⟨testLeafMem, 25⟩ := ⟨by decide, fun a => by
    dsimp only [testLeafMem]
    split_ifs <;> decide⟩
  have hsl : LeafBuildLayout testLeafEnv.sub 11 86 ⟨2, 2, 33, 0, 0⟩ 25 := ⟨by decide, by decide,
      rfl, rfl, Set.disjoint_iff.mpr fun a ⟨h1, h2⟩ => by
        simp only [region_simps, testLeafEnv, hpw1, show packedWords 86 1 11 = 10 from by decide,
          Set.mem_union, Set.mem_Ico, Nat.zero_lt_one, ↓reduceIte] at h1 h2
        omega, rfl, by decide, by decide, by decide, by decide, by decide⟩
  have hrad : RadixSortValid 11 testLeafEnv.sub.re ⟨testLeafMem, 25⟩ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, fun a ha => by
        simp only [region_simps, testLeafEnv, hpw1, Set.mem_union, Set.mem_Ico,
          Nat.zero_lt_one, ↓reduceIte] at ha
        dsimp only
        omega,
      by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
           forall_eq_or_imp, List.Pairwise.nil, and_true, false_implies, implies_true, Set.mem_Ico,
           Set.disjoint_iff, Set.subset_def, Set.mem_inter_iff, Set.mem_empty_iff_false,
           region_simps, testLeafEnv, hpw1, Nat.zero_lt_one, ↓reduceIte]
         refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
         all_goals exact fun _ _ => by omega⟩
  have htab : MinimapTablesRep testLeafEnv.sub.mm (128 * 64) testScheme testLeafMem :=
    ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      fun r (hr : r ≤ 2) => by interval_cases r <;> decide,
      fun subIdx u => by
        have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
        have heval (S' : Finset (Fin 2)) (hc : S'.card = 2) (v : Fin 2) : (if hv : v ∈ S' then
            1 + ((S'.orderIsoOfFin hc).symm ⟨v, hv⟩).val + 2 * (DynamicMatching.matching
              testScheme S' hc.le ⟨v, hv⟩).val else 0) = 1 + 3 * v.val := by
          obtain rfl := Finset.eq_univ_of_card S' (hc.trans (Finset.card_fin 2).symm)
          let emb := (Finset.univ : Finset (Fin 2)).orderEmbOfFin hc
          have hord (r : Fin 2) : (emb r).val = r.val := by
            have := emb.strictMono (by decide : (0 : Fin 2) < 1)
            have := And.intro (emb 0).isLt (emb 1).isLt
            rcases h01 r with rfl | rfl <;> omega
          have hrk : ((Finset.univ.orderIsoOfFin hc).symm ⟨v, Finset.mem_univ v⟩).val =
              v.val := by
            have happ := congrArg Fin.val (congrArg Subtype.val
              ((Finset.univ.orderIsoOfFin hc).apply_symm_apply ⟨v, Finset.mem_univ v⟩))
            rwa [← hord]
          have hmo := (DynamicMatching.matching_apply testScheme _ hc.le ⟨v, Finset.mem_univ v⟩)
            |>.symm.trans (DynamicMatching.matchOpt_eq_matchOptOn _ _ ▸
              DynamicMatching.matchOptOn_eq_some_of_roundMatchOpt (b := v) _ _ _
                (by decide : 0 < 2) (by
                  rw [DynamicMatching.stateAt_zero, DynamicMatching.roundMatchOpt_eq_some_iff]
                  rcases h01 v with rfl | rfl <;> decide))
          simp only [Finset.mem_univ, ↓reduceDIte, hrk, ← congrArg Fin.val (Option.some.inj hmo)]
          omega
        dsimp only [testLeafEnv] at subIdx u ⊢
        refine Eq.trans ?_ (heval _ _ u).symm
        fin_cases subIdx
        fin_cases u <;> decide⟩
  have hp2 : ∀ p ∈ extractPairs 0 3 1 1 11 2 testLeafMem, p = (1, 0) ∨ p = (0, 1) := by decide
  exact ⟨hwf, ⟨rfl, by decide, rfl, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨hsl, hrad, htab, ⟨fun m (hm : m ≤ 2) j (hj : j ≤ 2) => by
        interval_cases m <;> interval_cases j <;> decide⟩, by decide, fun p hp => by
        rcases hp2 p hp with rfl | rfl <;> exact ⟨by decide, Finset.mem_univ _⟩⟩,
    fun p hp => by
      rcases hp2 p hp with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩⟩

private example : ∃ (s₀ : Memory.State) (Q V : ℕ) (scheme : DynamicMatching.Scheme 2 2)
    (S : Finset (Fin 2)) (f : Fin 2 → Fin Q × Fin V),
    let s₁ := (Memory.spec 0).clientState s₀ (minimapBuildLeafGenProg testLeafEnv)
    let sDict : Dictionary.State 2 := leafBuildDict S f
    ∃ (hb : Dictionary.ValuesBounded (Q * V) sDict) (hd : (Dictionary.dom sDict).card = 2),
      let enc := Minimap.encode le_rfl scheme sDict hb hd
      11 < testLeafEnv.sp.memBits ∧ 2 ≤ Spillover.spillUniv (Q * V) 2 ∧
      s₁.frontier = s₀.frontier ∧ MinimapTablesRep testLeafEnv.sub.mm (Q * V) scheme s₁.mem ∧
      LeafMinimapRep testLeafEnv.sub.mm testLeafEnv.sp.memBits (Q * V) scheme
        testLeafEnv.loc enc s₁.mem ∧
      enc.header.val ≠ 0 ∧ (enc.slots 0).val ≠ (enc.slots 1).val := by
  obtain ⟨hwf, hv⟩ := testLeaf_valid
  obtain ⟨_, _, _, _, hfr, htab₁, hrep₁, _⟩ :=
    framedTriple_iff_realization.mp (minimapBuildLeafProg_ft hwf hv)
  let f : Fin 2 → Fin 128 × Fin 64 := ![(64, 5), (65, 3)]
  let sDict := leafBuildDict (Finset.univ : Finset (Fin 2)) f
  let hb := leafBuildDict_valuesBounded Finset.univ f
  let hd := leafBuildDict_dom_card Finset.univ (Finset.card_fin 2) f
  let enc := Minimap.encode le_rfl testScheme sDict hb hd
  have hq (u : Fin 2) :
      Minimap.query testScheme enc u = some (if u.val = 0 then 4101 else 4163) :=
    (Minimap.query_encode le_rfl testScheme sDict hb hd u).trans (by fin_cases u <;> decide)
  have hmem (u : Fin 2) : u ∈
      ((Minimap.headerEquiv 2 2 (Spillover.spillUniv (128 * 64) 2)).symm enc.header).1.val :=
    Finset.eq_univ_of_card _ (((Minimap.headerEquiv 2 2 _).symm enc.header).1.property.trans
      (Finset.card_fin 2).symm) ▸ Finset.mem_univ u
  have hquery (u : Fin 2) (val : ℕ) (hq : Minimap.query testScheme enc u = some val) :
      let dec := (Minimap.headerEquiv 2 2 (Spillover.spillUniv (128 * 64) 2)).symm enc.header
      ∃ (k : ℕ) (b : Fin 2), k = (dec.2 ((dec.1.val.orderIsoOfFin dec.1.property).symm
        ⟨u, hmem u⟩)).val ∧ val = k * 4096 + (enc.slots b).val := by
    simp only [Minimap.query, Minimap.queryFin,
      Minimap.lookupHeader_of_mem le_rfl testScheme enc.header (hmem u)] at hq
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hq
    have hdv := congrArg Spillover.decodeVal ((Spillover.decode?_eq_some_iff 2 _ x).mp hx)
    rw [Spillover.decodeVal_encode, Spillover.decodeVal] at hdv
    let dec := (Minimap.headerEquiv 2 2 (Spillover.spillUniv (128 * 64) 2)).symm enc.header
    refine ⟨_, DynamicMatching.matching testScheme dec.1.val dec.1.property.le ⟨u, hmem u⟩,
      rfl, hdv.trans ?_⟩
    exact congrArg (· + _)
      (congrArg (_ * ·) (by decide : 2 ^ Spillover.memBits (128 * 64) 2 = 4096))
  have hhdr : enc.header.val ≠ 0 := by
    intro hz
    have hsub0 : (Cslib.BitString.subsetEquiv 2 2 ⟨Finset.univ, Finset.card_fin 2⟩).val = 0 :=
      Nat.lt_one_iff.mp (Nat.choose_self 2 ▸ (Cslib.BitString.subsetEquiv 2 2 _).isLt)
    have hdec : (Minimap.headerEquiv 2 2 (Spillover.spillUniv (128 * 64) 2)).symm enc.header =
        (⟨Finset.univ, Finset.card_fin 2⟩, fun _ => ⟨0, by decide⟩) :=
      (Equiv.symm_apply_eq _).mpr (Fin.ext (by
        rw [hz, Minimap.val_headerEquiv, finFunctionFinEquiv_apply, hsub0]
        simp only [Nat.zero_mul, Finset.sum_const_zero, MulZeroClass.mul_zero, Nat.add_zero]))
    obtain ⟨k, b, hk, hval⟩ := hquery 0 4101 (hq 0)
    have hk0 : ∀ (d : { S' : Finset (Fin 2) // S'.card = 2 } ×
          (Fin 2 → Fin (Spillover.spillUniv (128 * 64) 2))) (i : Fin 2), d =
        (⟨Finset.univ, Finset.card_fin 2⟩, fun _ => ⟨0, by decide⟩) → (d.2 i).val = 0 := by
      rintro _ _ rfl
      rfl
    rw [hk0 _ _ hdec] at hk
    have hlt : (enc.slots b).val < 4096 := Nat.lt_of_lt_of_eq (enc.slots b).isLt (by decide)
    omega
  have hslots : (enc.slots 0).val ≠ (enc.slots 1).val := by
    intro heq
    obtain ⟨k0, b0, _, hv0⟩ := hquery 0 4101 (hq 0)
    obtain ⟨k1, b1, _, hv1⟩ := hquery 1 4163 (hq 1)
    have hslot_eq (b : Fin 2) : (enc.slots b).val = (enc.slots 0).val := by
      fin_cases b
      · rfl
      · exact heq.symm
    rw [hslot_eq b0] at hv0
    rw [hslot_eq b1] at hv1
    omega
  exact ⟨⟨testLeafMem, 25⟩, 128, 64, testScheme, Finset.univ, f, hb, hd,
    by decide, by decide, hfr, htab₁, hrep₁, hhdr, hslots⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
