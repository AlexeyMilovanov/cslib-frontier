/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Rt
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.RWConfined
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Helpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Tables
import CslibFrontier.Tactic.UpdateSimp

/-!
# Internal Leaf Commit Helpers (`bufInsertLeafRtProg`)

Internal leaf-item allocation and active-item update subroutine consumed privately by `Insert`,
supporting both fresh allocations (`tr.itemAlloc < rt.qEp`) and in-place overwrites
(`tr.nodeLeafItem leaf ≠ 0` at `tr.itemAlloc ≤ rt.qEp`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufInsertLeafRtProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BufInsertLeafPre`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufInsertLeafRt`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufInsertLeafRtProg_spec`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- Write `(itemLeaf id, itemBucket id, itemLoc id) := (leaf, b, loc)` for `id < qEp`
(`d = (((rt, id), leaf), (b, loc))`). -/
@[irreducible] private def bufWriteItemTripleRtProg
    (d : ((BufRt × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let rt := d.1.1.1
  let id ← pure d.1.1.2
  let idxB ← pure (rt.qEp + id)
  let idxL ← pure (2 * rt.qEp + id)
  writePackedGenProg ((((rt.base, rt.offItems), (rt.gBits, rt.w)), id), d.1.2)
  writePackedGenProg ((((rt.base, rt.offItems), (rt.gBits, rt.w)), idxB), d.2.1)
  writePackedGenProg ((((rt.base, rt.offItems), (rt.gBits, rt.w)), idxL), d.2.2)

private theorem realizesBounded_bufWriteItemTripleRt :
    RealizesBounded .exact bufWriteItemTripleRtProg
      (WordEncoding.encode (α := ((BufRt × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => d.1.1.1.Valid w ∧ d.1.1.2 < d.1.1.1.qEp)
      (fun _ _ => 0) := by
  unfold bufWriteItemTripleRtProg
  have hwp := realizesBounded_writePackedGen
  realize
  all_goals
    rcases d with ⟨⟨⟨rt, id⟩, leaf⟩, ⟨b, loc⟩⟩
    obtain ⟨hv, hid⟩ := h
    first
    | exact (rt_items_slot_safe hv (by omega)).1
    | exact (rt_items_slot_safe hv (by omega)).2

private theorem rwConfined_bufWriteItemTripleRt {w id leaf b loc : ℕ} {rt : BufRt}
    {s : Memory.State} (hv : rt.Valid w) (hid : id < rt.qEp) :
    Memory.RWConfined rt.itemsSet rt.itemsSet s
      (bufWriteItemTripleRtProg (((rt, id), leaf), (b, loc))) := by
  have hw := hv.hw_pos
  unfold bufWriteItemTripleRtProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  exact Memory.RWConfined.bind_same
    (rwConfined_writePackedGen hw (show id < 6 * rt.qEp + 6 by omega)
      Set.Subset.rfl Set.Subset.rfl)
    (Memory.RWConfined.bind_same
      (rwConfined_writePackedGen hw (show rt.qEp + id < 6 * rt.qEp + 6 by omega)
        Set.Subset.rfl Set.Subset.rfl)
      (rwConfined_writePackedGen hw (show 2 * rt.qEp + id < 6 * rt.qEp + 6 by omega)
        Set.Subset.rfl Set.Subset.rfl))

private theorem bufWriteItemTripleRtProg_step {w id leaf b loc : ℕ} {rt : BufRt}
    {s : Memory.State} (hv : rt.Valid w) (hid : id < rt.qEp) :
    CostBoundedStep w rt.endAddr s (bufWriteItemTripleRtProg (((rt, id), leaf), (b, loc)))
      { mem := writePacked (rt.base + rt.offItems) rt.gBits rt.w
          (writePacked (rt.base + rt.offItems) rt.gBits rt.w
            (writePacked (rt.base + rt.offItems) rt.gBits rt.w s.mem id leaf)
            (rt.qEp + id) b) (2 * rt.qEp + id) loc,
        frontier := s.frontier } () 12 := by
  obtain rfl := hv.hwEq
  have hgk := hv.hgBits
  have hw := hv.hw_pos
  have hi_seg := rt.items_seg_le_end
  have hi0 : id < 6 * rt.qEp + 6 := by omega
  have hiB : rt.qEp + id < 6 * rt.qEp + 6 := by omega
  have hiL : 2 * rt.qEp + id < 6 * rt.qEp + 6 := by omega
  unfold bufWriteItemTripleRtProg
  simp only [pure_bind]
  exact .mono ((CostBoundedStep.writePackedGen hw hgk hi0 hi_seg).bind
    ((CostBoundedStep.writePackedGen hw hgk hiB hi_seg).bind
      (CostBoundedStep.writePackedGen hw hgk hiL hi_seg)))

/-- Fresh-slot branch of `bufInsert` (`id1 = 0`, `d = ((rt, leaf), (b, loc))`). -/
@[irreducible] private def bufInsertFreshRtProg
    (d : (BufRt × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let rt := d.1.1
  let leaf ← pure d.1.2
  let addrIA ← pure (rt.base + rt.hdrIA)
  let id ← Memory.read addrIA
  let id1 ← pure (id + 1)
  Memory.write addrIA id1
  let idxLI ← pure (4 * leaf + 2)
  let idxAct ← pure (4 * leaf + 3)
  let one_v ← pure 1
  writePackedGenProg ((((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxLI), id1)
  writePackedGenProg ((((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxAct), one_v)
  bufWriteItemTripleRtProg (((rt, id), leaf), d.2)

private theorem realizesBounded_bufInsertFreshRt :
    RealizesBounded .exact bufInsertFreshRtProg
      (WordEncoding.encode (α := (BufRt × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d s => d.1.1.Valid w ∧ d.1.2 < d.1.1.maxNodes ∧
        s.mem (d.1.1.base + d.1.1.hdrIA) < d.1.1.qEp)
      (fun _ _ => 0) := by
  unfold bufInsertFreshRtProg
  have hwp := realizesBounded_writePackedGen
  have hwt := realizesBounded_bufWriteItemTripleRt
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  have hcr_r : ∀ a s', (Memory.spec 0).clientResult s' (Memory.read a) = s'.mem a := fun _ _ => rfl
  have hcs_w : ∀ a v s', (Memory.spec 0).clientState s' (Memory.write a v) =
      { mem := Function.update s'.mem a v, frontier := s'.frontier } := fun _ _ _ => rfl
  have hcs_wp : ∀ x s', (Memory.spec 0).clientState s' (writePackedGenProg x) =
      { mem := writePacked (x.1.1.1.1 + x.1.1.1.2) x.1.1.2.1 x.1.1.2.2 s'.mem x.1.2 x.2,
        frontier := s'.frontier } := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨⟨rt, leaf⟩, ⟨b, loc⟩⟩
    obtain ⟨hv, hleaf, hid_lt⟩ := h
    simp only [hcs_r, hcr_r, hcs_w, hcs_wp] at *
    first
    | exact hv.fits_hdrIA
    | exact (rt_items_slot_safe hv (by omega)).1
    | exact (rt_meta_slot_safe hv (by omega)).1
    | exact (rt_meta_slot_safe hv (by omega)).2
    | exact hv
    | exact hid_lt

/-- Leaf completion helper for `bufInsert` (`d = ((rt, leaf), (b, loc))`). -/
@[irreducible] def bufInsertLeafRtProg (d : (BufRt × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let (rtLeaf, bLoc) := d
  let rt := rtLeaf.1
  let leaf ← pure rtLeaf.2
  let b ← pure bLoc.1
  let loc ← pure bLoc.2
  let idxLI ← pure (4 * leaf + 2)
  let id1 ← readPackedGenProg (((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxLI)
  if id1 = 0 then
    bufInsertFreshRtProg ((rt, leaf), (b, loc))
  else
    let id ← pure (id1 - 1)
    let idxAct ← pure (4 * leaf + 3)
    let idxB ← pure (rt.qEp + id)
    let idxL ← pure (2 * rt.qEp + id)
    let one_v ← pure 1
    writePackedGenProg ((((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxAct), one_v)
    writePackedGenProg ((((rt.base, rt.offItems), (rt.gBits, rt.w)), idxB), b)
    writePackedGenProg ((((rt.base, rt.offItems), (rt.gBits, rt.w)), idxL), loc)

/-- Precondition for `bufInsertLeafRtProg` (requiring `tr.itemAlloc < rt.qEp` only on fresh
leaf allocation `tr.nodeLeafItem leaf = 0`). -/
@[expose] def BufInsertLeafPre (w : ℕ) :
    (BufRt × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((rt, leaf), _), s =>
    rt.Valid w ∧ ∃ tr, rt.MemRep tr s.mem ∧
      leaf < tr.nodeAlloc ∧ (tr.nodeLeafItem leaf = 0 → tr.itemAlloc < rt.qEp) ∧
      tr.nodeLeafItem leaf ≤ tr.itemAlloc

theorem realizesBounded_bufInsertLeafRt :
    RealizesBounded .exact bufInsertLeafRtProg
      (WordEncoding.encode (α := (BufRt × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      BufInsertLeafPre
      (fun _ _ => 0) := by
  unfold bufInsertLeafRtProg
  have hrp := realizesBounded_readPackedGen
  have hwp := realizesBounded_writePackedGen
  have hfr := realizesBounded_bufInsertFreshRt
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  have hcs_w : ∀ x s', (Memory.spec 0).clientState s' (writePackedGenProg x) =
      { mem := writePacked (x.1.1.1.1 + x.1.1.1.2) x.1.1.2.1 x.1.1.2.2 s'.mem x.1.2 x.2,
        frontier := s'.frontier } := fun _ _ => rfl
  realize
  all_goals
    rcases d with ⟨⟨rt, leaf⟩, ⟨b, loc⟩⟩
    obtain ⟨hv, tr, hrep, hleaf, hfresh, hli_le⟩ := h
    have hna_max := hrep.1
    have hia_max := hrep.2.1
    have hrep_li : rt.rdMeta s.mem (4 * leaf + 2) = tr.nodeLeafItem leaf :=
      (hrep.2.2.2.2.2.2.1 leaf hleaf).1
    dsimp only [BufRt.rdMeta] at hrep_li
    have hmem_ia : s.mem (rt.base + rt.hdrIA) = tr.itemAlloc := hrep.2.2.2.1
    simp only [hcs, hcs_w] at *
    first
    | exact (rt_meta_slot_safe hv (by omega)).1
    | exact (rt_meta_slot_safe hv (by omega)).2
    | (simp only [clientResult_readPackedGen] at *
       rw [hrep_li] at *
       rw [hmem_ia] at *
       first
       | exact (rt_items_slot_safe hv (by omega)).1
       | exact (rt_items_slot_safe hv (by omega)).2
       | exact hv
       | exact hfresh (by assumption)
       | exact by omega)

private theorem rwConfined_bufInsertLeafRt {w leaf b loc : ℕ} {rt : BufRt}
    {tr1 : BufTrie} {s1 : Memory.State} (hv : rt.Valid w) (hrep : rt.MemRep tr1 s1.mem)
    (hlf_lt : leaf < tr1.nodeAlloc) (hfresh : tr1.nodeLeafItem leaf = 0 → tr1.itemAlloc < rt.qEp)
    (hli_le : tr1.nodeLeafItem leaf ≤ tr1.itemAlloc) :
    Memory.RWConfined (rt.hdrSet ∪ rt.metaSet ∪ rt.itemsSet)
      (rt.hdrSet ∪ rt.metaSet ∪ rt.itemsSet) s1 (bufInsertLeafRtProg ((rt, leaf), (b, loc))) := by
  have hw := hv.hw_pos
  have hna := hrep.1
  have hia := hrep.2.1
  have hli_eq : rt.rdMeta s1.mem (4 * leaf + 2) = tr1.nodeLeafItem leaf :=
    (hrep.2.2.2.2.2.2.1 leaf hlf_lt).1
  dsimp only [BufRt.rdMeta] at hli_eq
  have haIA : rt.base + rt.hdrIA ∈ rt.hdrSet ∪ rt.metaSet ∪ rt.itemsSet :=
    Or.inl (Or.inl (Or.inr rfl))
  have hmR : rt.metaSet ⊆ rt.hdrSet ∪ rt.metaSet ∪ rt.itemsSet := fun _ ha => Or.inl (Or.inr ha)
  have hiR : rt.itemsSet ⊆ rt.hdrSet ∪ rt.metaSet ∪ rt.itemsSet := fun _ ha => Or.inr ha
  have hm2 : 4 * leaf + 2 < 6 * rt.maxNodes := by omega
  have hm3 : 4 * leaf + 3 < 6 * rt.maxNodes := by omega
  unfold bufInsertLeafRtProg bufInsertFreshRtProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  refine rwConfined_readPackedGen_bind hw hm2 hmR ?_
  refine Memory.RWConfined.ite (fun hid1 => ?_) (fun hid1 => ?_)
  · refine Memory.RWConfined.read_bind haIA (Memory.RWConfined.write_bind haIA ?_)
    refine Memory.RWConfined.bind_same
      (rwConfined_writePackedGen (N := rt.metaEntries) hw hm2 hmR hmR) ?_
    refine Memory.RWConfined.bind_same
      (rwConfined_writePackedGen (N := rt.metaEntries) hw hm3 hmR hmR) ?_
    exact (rwConfined_bufWriteItemTripleRt hv
      (hrep.2.2.2.1.symm ▸ hfresh (hli_eq.symm.trans hid1))).mono hiR hiR
  · rw [hli_eq] at hid1 ⊢
    have hiB : rt.qEp + (tr1.nodeLeafItem leaf - 1) < 6 * rt.qEp + 6 := by omega
    have hiL : 2 * rt.qEp + (tr1.nodeLeafItem leaf - 1) < 6 * rt.qEp + 6 := by omega
    refine Memory.RWConfined.bind_same
      (rwConfined_writePackedGen (N := rt.metaEntries) hw hm3 hmR hmR) ?_
    refine Memory.RWConfined.bind_same
      (rwConfined_writePackedGen (N := rt.itemsEntries) hw hiB hiR hiR) ?_
    exact rwConfined_writePackedGen (N := rt.itemsEntries) hw hiL hiR hiR

private theorem itemsTailFrame_upd {rt : BufRt} {s1 : Memory.State} {id b loc : ℕ}
    (hid_lt : id < rt.qEp)
    {s2 : Memory.State} (hitems : ∀ idx < rt.itemsEntries, rt.rdItems s2.mem idx =
      Function.update (Function.update (rt.rdItems s1.mem) (rt.qEp + id) b)
        (2 * rt.qEp + id) loc idx) :
    rt.ItemsTailFrame s1.mem s2.mem := fun idx hlo hhi => by
  rw [hitems idx hhi]
  update_simp

private theorem bufInsertFreshRt_step {leaf b loc : ℕ} {rt : BufRt} {tr1 : BufTrie}
    {s1 : Memory.State} (hv : rt.Valid rt.w) (hrep : rt.MemRep tr1 s1.mem)
    (hlf_lt : leaf < tr1.nodeAlloc) (hia_lt : tr1.itemAlloc < rt.qEp)
    (hid1 : tr1.nodeLeafItem leaf = 0) :
    let id := tr1.itemAlloc
    CostBoundedStep rt.w rt.endAddr s1 (bufInsertLeafRtProg ((rt, leaf), (b, loc)))
      { mem := writePacked (rt.base + rt.offItems) rt.gBits rt.w
          (writePacked (rt.base + rt.offItems) rt.gBits rt.w
            (writePacked (rt.base + rt.offItems) rt.gBits rt.w
              (writePacked (rt.base + rt.offMeta) rt.gBits rt.w
                (writePacked (rt.base + rt.offMeta) rt.gBits rt.w
                  (Function.update s1.mem (rt.base + rt.hdrIA) (id + 1))
                  (4 * leaf + 2) (id + 1))
                (4 * leaf + 3) 1)
              id leaf)
            (rt.qEp + id) b)
          (2 * rt.qEp + id) loc,
        frontier := s1.frontier } () 24 := by
  obtain ⟨hna, -, -, hhia, -, -, hlf, -⟩ := hrep
  have hidx2 : 4 * leaf + 2 < 6 * rt.maxNodes := by omega
  have hidx3 : 4 * leaf + 3 < 6 * rt.maxNodes := by omega
  have hrd := CostBoundedStep.readPackedGen (F := rt.endAddr) hv.hw_pos hidx2
    hv.meta_seg_le_end (hlf leaf hlf_lt).1
  have hia_r := CostBoundedStep.memRead (w := rt.w) (F := rt.endAddr) hv.hdrIA_lt_end hhia
  have hia_fit : Fits rt.w (tr1.itemAlloc + 1) := by fits [hv.fits_three_qEp]
  unfold bufInsertLeafRtProg bufInsertFreshRtProg
  simp only [pure_bind]
  refine (hrd.bind (.if_pos hid1
    (hia_r.bind
    ((CostBoundedStep.memWrite hv.hdrIA_lt_end hia_fit).bind
    ((CostBoundedStep.writePackedGen hv.hw_pos hv.hgBits hidx2 hv.meta_seg_le_end).bind
    ((CostBoundedStep.writePackedGen hv.hw_pos hv.hgBits hidx3 hv.meta_seg_le_end).bind
      (bufWriteItemTripleRtProg_step hv hia_lt))))))).mono (C' := 24) (by omega)

private theorem bufInsertLeafRt_fresh {w leaf b loc : ℕ} {rt : BufRt} {tr1 : BufTrie}
    {s1 : Memory.State} (hv : rt.Valid w) (hrep : rt.MemRep tr1 s1.mem)
    (hlf_lt : leaf < tr1.nodeAlloc) (hia_lt : tr1.itemAlloc < rt.qEp)
    (hb : b < 2 ^ rt.gBits) (hloc : loc < 2 ^ rt.gBits) (hid1 : tr1.nodeLeafItem leaf = 0) :
    let prog := bufInsertLeafRtProg ((rt, leaf), (b, loc))
    let id := tr1.itemAlloc
    let tr' : BufTrie :=
      { tr1 with
        itemAlloc := id + 1
        nodeLeafItem := Function.update tr1.nodeLeafItem leaf (id + 1)
        nodeActive := Function.update tr1.nodeActive leaf 1
        itemLeaf := Function.update tr1.itemLeaf id leaf
        itemBucket := Function.update tr1.itemBucket id b
        itemLoc := Function.update tr1.itemLoc id loc }
    let s' := (Memory.spec 0).clientState s1 prog
    s'.frontier = s1.frontier ∧ memoryCost prog s1 ≤ 24 ∧ ValidProg w rt.endAddr s1 prog ∧
    rt.MemRep tr' s'.mem ∧ rt.ItemsTailFrame s1.mem s'.mem := by
  obtain rfl := hv.hwEq
  have hT := BufTables.of_rep hrep
  have hstep := bufInsertFreshRt_step (b := b) (loc := loc) hv hrep hlf_lt hia_lt hid1
  obtain ⟨hna, -, -, -, -, hpar, hlf, hit⟩ := hrep
  dsimp only
  set id := tr1.itemAlloc
  have hm2 : 4 * leaf + 2 < 6 * rt.maxNodes := by omega
  have hm3 : 4 * leaf + 3 < 6 * rt.maxNodes := by omega
  have hi0 : id < 6 * rt.qEp + 6 := by omega
  have hiB : rt.qEp + id < 6 * rt.qEp + 6 := by omega
  have hiL : 2 * rt.qEp + id < 6 * rt.qEp + 6 := by omega
  have hid1_lt : id + 1 < 2 ^ rt.gBits := hv.hqEpCap.trans_le' (by omega)
  have hleaf_g : leaf < 2 ^ rt.gBits := hv.hmaxNodesCap.trans_le' (by omega)
  have hT' := ((((((hT.writeHdrIA hv (id + 1)).writeMeta hv hm2 hid1_lt).writeMeta hv hm3
    hv.one_lt_pow_gBits).writeItems hv hi0 hleaf_g).writeItems hv hiB hb).writeItems hv hiL hloc)
  refine ⟨hstep.clientState_eq ▸ rfl, hstep.memoryCost_le, hstep.validProg, ?_, ?_⟩
  · rw [hstep.clientState_eq]
    refine hT'.memRep
      (tr := { tr1 with
        itemAlloc := id + 1
        nodeLeafItem := Function.update tr1.nodeLeafItem leaf (id + 1)
        nodeActive := Function.update tr1.nodeActive leaf 1
        itemLeaf := Function.update tr1.itemLeaf id leaf
        itemBucket := Function.update tr1.itemBucket id b
        itemLoc := Function.update tr1.itemLoc id loc })
      hna (show id + 1 ≤ rt.qEp by omega) (fun _ _ _ _ => rfl) (fun u hu1 hu => ?_)
      (fun u hu => ?_) (fun j hj => ?_)
    · update_simp using hpar u hu1 hu
    · rcases eq_or_ne u leaf with rfl | hne <;> update_simp
      exacts [⟨rfl, fun _ => rfl⟩, hlf u hu]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl <;> update_simp
      exacts [hit j hj', ⟨rfl, rfl, rfl⟩]
  · intro idx hlo hhi
    rw [hstep.clientState_eq, hT'.items_eq idx hhi]
    update_simp

private theorem bufInsertLeafRt_upd {w leaf b loc : ℕ} {rt : BufRt} {tr1 : BufTrie}
    {s1 : Memory.State} (hv : rt.Valid w) (hrep : rt.MemRep tr1 s1.mem)
    (hlf_lt : leaf < tr1.nodeAlloc) (hli_le : tr1.nodeLeafItem leaf ≤ tr1.itemAlloc)
    (hb : b < 2 ^ rt.gBits) (hloc : loc < 2 ^ rt.gBits) (hid1 : tr1.nodeLeafItem leaf ≠ 0) :
    let prog := bufInsertLeafRtProg ((rt, leaf), (b, loc))
    let id := tr1.nodeLeafItem leaf - 1
    let tr' : BufTrie :=
      { tr1 with
        nodeActive := Function.update tr1.nodeActive leaf 1
        itemBucket := Function.update tr1.itemBucket id b
        itemLoc := Function.update tr1.itemLoc id loc }
    let s' := (Memory.spec 0).clientState s1 prog
    s'.frontier = s1.frontier ∧ memoryCost prog s1 ≤ 24 ∧ ValidProg w rt.endAddr s1 prog ∧
    rt.MemRep tr' s'.mem ∧ rt.ItemsTailFrame s1.mem s'.mem := by
  obtain rfl := hv.hwEq
  have hT := BufTables.of_rep hrep
  obtain ⟨hna, hia, -, -, -, hpar, hlf, hit⟩ := hrep
  have hm3 : 4 * leaf + 3 < 6 * rt.maxNodes := by omega
  have hiB : rt.qEp + (tr1.nodeLeafItem leaf - 1) < 6 * rt.qEp + 6 := by omega
  have hiL : 2 * rt.qEp + (tr1.nodeLeafItem leaf - 1) < 6 * rt.qEp + 6 := by omega
  have hrd := CostBoundedStep.readPackedGen (F := rt.endAddr) hv.hw_pos
    (show 4 * leaf + 2 < 6 * rt.maxNodes by omega) hv.meta_seg_le_end (hlf leaf hlf_lt).1
  dsimp only
  have hstep : CostBoundedStep rt.w rt.endAddr s1 (bufInsertLeafRtProg ((rt, leaf), (b, loc)))
      { mem := writePacked (rt.base + rt.offItems) rt.gBits rt.w
          (writePacked (rt.base + rt.offItems) rt.gBits rt.w
            (writePacked (rt.base + rt.offMeta) rt.gBits rt.w s1.mem (4 * leaf + 3) 1)
            (rt.qEp + (tr1.nodeLeafItem leaf - 1)) b)
          (2 * rt.qEp + (tr1.nodeLeafItem leaf - 1)) loc,
        frontier := s1.frontier } () 24 := by
    unfold bufInsertLeafRtProg
    simp only [pure_bind]
    refine (hrd.bind (.if_neg hid1
      ((CostBoundedStep.writePackedGen hv.hw_pos hv.hgBits hm3 hv.meta_seg_le_end).bind
      ((CostBoundedStep.writePackedGen hv.hw_pos hv.hgBits hiB rt.items_seg_le_end).bind
        (CostBoundedStep.writePackedGen hv.hw_pos hv.hgBits hiL rt.items_seg_le_end))))).mono
      (C' := 24) (by omega)
  have hT' := ((hT.writeMeta hv hm3 hv.one_lt_pow_gBits).writeItems
    hv hiB hb).writeItems hv hiL hloc
  refine ⟨hstep.clientState_eq ▸ rfl, hstep.memoryCost_le, hstep.validProg, ?_, ?_⟩
  · rw [hstep.clientState_eq]
    refine hT'.memRep
      (tr := { tr1 with
        nodeActive := Function.update tr1.nodeActive leaf 1
        itemBucket := Function.update tr1.itemBucket (tr1.nodeLeafItem leaf - 1) b
        itemLoc := Function.update tr1.itemLoc (tr1.nodeLeafItem leaf - 1) loc })
      hna hia (fun _ _ _ _ => rfl) (fun u hu1 hu => ?_) (fun u hu => ?_) (fun j hj => ?_)
    · update_simp using hpar u hu1 hu
    · rcases eq_or_ne u leaf with rfl | hne <;> update_simp
      exacts [⟨(hlf u hu).1, fun _ => rfl⟩, hlf u hu]
    · dsimp only at hj
      rcases eq_or_ne j (tr1.nodeLeafItem leaf - 1) with rfl | hne <;> update_simp
      exacts [⟨(hit _ hj).1, rfl, rfl⟩, hit j hj]
  · exact itemsTailFrame_upd (id := tr1.nodeLeafItem leaf - 1) (by omega)
      fun idx hhi => by rw [hstep.clientState_eq, hT'.items_eq idx hhi]

theorem bufInsertLeafRtProg_spec {w leaf b loc : ℕ} {rt : BufRt} {tr1 : BufTrie} {s1 : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr1 s1.mem) (hlf_lt : leaf < tr1.nodeAlloc)
    (hfresh : tr1.nodeLeafItem leaf = 0 → tr1.itemAlloc < rt.qEp)
    (hli_le : tr1.nodeLeafItem leaf ≤ tr1.itemAlloc)
    (hb : b < 2 ^ rt.gBits) (hloc : loc < 2 ^ rt.gBits) :
    let prog := bufInsertLeafRtProg ((rt, leaf), (b, loc))
    let id1 := tr1.nodeLeafItem leaf
    let tr' : BufTrie :=
      if id1 = 0 then
        let id := tr1.itemAlloc
        { tr1 with
          itemAlloc := id + 1
          nodeLeafItem := Function.update tr1.nodeLeafItem leaf (id + 1)
          nodeActive := Function.update tr1.nodeActive leaf 1
          itemLeaf := Function.update tr1.itemLeaf id leaf
          itemBucket := Function.update tr1.itemBucket id b
          itemLoc := Function.update tr1.itemLoc id loc }
      else
        let id := id1 - 1
        { tr1 with
          nodeActive := Function.update tr1.nodeActive leaf 1
          itemBucket := Function.update tr1.itemBucket id b
          itemLoc := Function.update tr1.itemLoc id loc }
    let s' := (Memory.spec 0).clientState s1 prog
    s'.frontier = s1.frontier ∧
    memoryCost prog s1 ≤ 24 ∧
    ValidProg w rt.endAddr s1 prog ∧
    rt.MemRep tr' s'.mem ∧
    Memory.RWConfined (rt.hdrSet ∪ rt.metaSet ∪ rt.itemsSet)
      (rt.hdrSet ∪ rt.metaSet ∪ rt.itemsSet) s1 prog ∧
    rt.ItemsTailFrame s1.mem s'.mem := by
  have hrw := rwConfined_bufInsertLeafRt hv hrep hlf_lt hfresh hli_le (b := b) (loc := loc)
  by_cases hid1 : tr1.nodeLeafItem leaf = 0
  · obtain ⟨hfr, hmc, hvp, hrep', htail⟩ :=
      bufInsertLeafRt_fresh hv hrep hlf_lt (hfresh hid1) hb hloc hid1
    simpa only [hid1, ↓reduceIte] using ⟨hfr, hmc, hvp, hrep', hrw, htail⟩
  · obtain ⟨hfr, hmc, hvp, hrep', htail⟩ :=
      bufInsertLeafRt_upd hv hrep hlf_lt hli_le hb hloc hid1
    simpa only [hid1, ↓reduceIte] using ⟨hfr, hmc, hvp, hrep', hrw, htail⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
