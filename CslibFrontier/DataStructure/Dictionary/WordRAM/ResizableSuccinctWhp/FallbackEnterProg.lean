/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackCompactProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackDrainProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Deterministic `1 · OPT` Fallback Pool Entry (`FallbackEnterProg`)

Deterministic `BlockPoolState.CoreValid` → resting `FallbackState` (`fallbackMode := 1`,
`tailLen < 6 * M * K`) transition in place without resampling seeds, via `fbUndoTopSwapProg`,
pure-slab prefix compaction (`fbCompactPureProg`), and two-pass tail-owner reconstruction
(`enterFallbackSysProg` / `enterFallbackProg`).

Downstream fallback routines under `#3167` and `#5356` consume `enterFallbackProg` over
`FallbackLayout`, while `enterFallbackSysProg` exposes the underlying `BlockPoolSysLayout × ℕ`
entry routine.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.enterFallbackSysProg`: deterministic
  `BlockPoolSysLayout × ℕ` entry routine converting a `CoreValid` block pool into a resting
  `FallbackState` and setting `modeAddr := 1`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.enterFallbackProg`: `FallbackLayout`
  wrapper calling `enterFallbackSysProg` on `(fl.sysL, fl.metaBase + 1)`.

## Main results

* `frontier_enterFallbackSysProg`, `realizesBounded_enterFallbackSys`,
  `enterFallbackSysProg_framedTriple`: frontier preservation, `RealizesBounded .exact`
  (`¬ReadsWidth`), and `Memory.FramedTriple` specification for `enterFallbackSysProg`.
* `frontier_enterFallbackProg`, `realizesBounded_enterFallback`, `enterFallbackProg_spec`:
  frontier preservation, `RealizesBounded .exact` (`¬ReadsWidth`), and `Memory.FramedTriple`
  specification for `enterFallbackProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Two-Pass In-Place Tail-Owner Reconstruction -/

private def fbSlotBktTailProg : (BlockPoolLayout × ℕ) × ℕ → Memory.Prog ℕ
  | ((mp, B), off) => do
    let tb ← rdBlkArrProg (mp, 4 * B + 2)
    if tb < 8 * mp.M then rdTailOwnerProg (mp, 2 * (tb * mp.K + off)) else pure 0

private theorem frontier_fbSlotBktTailProg (x : (BlockPoolLayout × ℕ) × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbSlotBktTailProg x)).frontier = s.frontier := by
  rcases x with ⟨⟨mp, B⟩, off⟩
  unfold fbSlotBktTailProg
  rw [StateTransitionSpec.clientState_bind, clientState_rdBlkArrProg]
  split_ifs
  · rw [clientState_rdTailOwnerProg]
  · rfl

private theorem realizesBounded_fbSlotBktTail :
    RealizesBounded .exact fbSlotBktTailProg
      (WordEncoding.encode (α := (BlockPoolLayout × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((mp, B), off) s =>
        mp.Valid w ∧ mp.inFrontier s.frontier ∧ B < mp.maxBlks ∧ off < mp.K)
      (fun _ _ => 0) := by
  have hrb := realizesBounded_rdBlkArr
  have hto := realizesBounded_rdTailOwner
  realize
  all_goals
    rcases d with ⟨⟨mp, B⟩, off⟩
    dsimp only at *
    obtain ⟨hv, hfr, hB, hoff⟩ := h
    first | exact hv | (
      have hbd := meta_tail_step_bounds hv hfr hmem
      have hfitB := hv.hfitBlk
      have htb_mul (tb : ℕ) (htb : tb < 8 * mp.M) : tb * mp.K + off < 8 * mp.M * mp.K := by
        stride_omega
      try have hbd' := (BlockPoolLayout.tailOwner_idx_lt (htb_mul _ (by assumption))).1
      stride_omega)

private def fbSlotBktRawProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (mp, p) => do
    let B := p / mp.K
    let off := p % mp.K
    if B < mp.maxBlks then do
      let tag ← rdBlkArrProg (mp, 4 * B)
      if tag = 2 then do
        let m1 ← rdBlkArrProg (mp, 4 * B + 1)
        if m1 < mp.M then do
          let actCode ← rdBktMetaProg (mp, mp.bktStride * m1 + 3)
          let actCur :=
            if actCode = 0 then 0 else if actCode ≤ mp.K then actCode - 1 else actCode - mp.K
          if off < actCur then pure m1
          else fbSlotBktTailProg ((mp, B), off)
        else pure 0
      else fbSlotBktTailProg ((mp, B), off)
    else pure 0

private theorem frontier_fbSlotBktRawProg (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbSlotBktRawProg x)).frontier = s.frontier := by
  rcases x with ⟨mp, p⟩
  dsimp only [fbSlotBktRawProg]
  by_cases hB : p / mp.K < mp.maxBlks
  · rw [ite_eq_left hB, StateTransitionSpec.clientState_bind, clientState_rdBlkArrProg]
    split_ifs
    · rw [StateTransitionSpec.clientState_bind, clientState_rdBlkArrProg]
      split_ifs
      · rw [StateTransitionSpec.clientState_bind, clientState_rdBktMetaProg]
        split_ifs <;> first | exact rfl | exact frontier_fbSlotBktTailProg ..
      · rfl
    · exact frontier_fbSlotBktTailProg ..
  · rw [ite_eq_right hB]
    rfl

private theorem realizesBounded_fbSlotBktRaw :
    RealizesBounded .exact fbSlotBktRawProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (mp, p) s => mp.Valid w ∧ mp.inFrontier s.frontier ∧ p < 2 ^ w) (fun _ _ => 0) := by
  have hrb := realizesBounded_rdBlkArr
  have hbm := realizesBounded_rdBktMeta
  have htl := realizesBounded_fbSlotBktTail
  realize
  all_goals
    rcases d with ⟨mp, p⟩
    dsimp only at *
    obtain ⟨hv, hfr, hpW⟩ := h
    have hbounds := hv.bounds_for_omega
    have hKpos := hv.K_pos
    have hfitB := hv.hfitBlk
    have hfitBm := hv.hfitBktMeta
    try rw [clientState_rdBlkArrProg] at *
    try rw [clientState_rdBktMetaProg] at *
    first
    | exact hv | exact hfr | exact Nat.mod_lt p hKpos
    | exact BlockPoolLayout.bktMeta_idx_lt hv (by assumption) (by decide)
    | exact (BlockPoolLayout.bktMeta_idx_lt hv (by assumption) (by decide)).trans hv.hfitBktMeta
    | stride_omega

private theorem fbSlotBktTailProg_spec {mp : BlockPoolLayout} {w B Q off : ℕ}
    {bp₁ : BlockPoolState} {s : Memory.State} (hv : mp.Valid w) (hfr : mp.inFrontier s.frontier)
    (hcv₁ : bp₁.CoreValid) (hM₁ : bp₁.M = mp.M) (hbfMb : bp₁.bFull < mp.maxBlks)
    (hB_le : B ≤ bp₁.bFull) (hQ_le : Q ≤ bp₁.bFull) (hoff : off < mp.K)
    (htg : bp₁.blkTag Q = 0 ∨ bp₁.blkTag Q = 2) (hm2 : mp.rdBlkMeta2 s.mem B = bp₁.blkMeta2 Q)
    (hlive : bp₁.LiveTail (bp₁.blkMeta2 Q * mp.K + off))
    (htob : ∀ tIdx, bp₁.LiveTail tIdx →
      readPacked mp.tailOwnerBase mp.ptrBits mp.w s.mem (2 * tIdx) = bp₁.tailOwnerBkt tIdx) :
    Memory.FramedTriple w s (fbSlotBktTailProg ((mp, B), off)) 4 ∅
      fun r t => t = s ∧ r = (bp₁.ownerOfTail (bp₁.blkMeta2 Q * mp.K + off)).1 := by
  have hB_mb : B < mp.maxBlks := hB_le.trans_lt hbfMb
  have htb_lt : bp₁.blkMeta2 Q < 8 * mp.M :=
    hM₁ ▸ (hcv₁.tbAlloc.tb_fwd Q hQ_le htg).1.trans_le hcv₁.tbAlloc.tbHighWater_le_max
  have htIdx := (BlockPoolLayout.tailOwner_idx_lt (by stride_omega :
    bp₁.blkMeta2 Q * mp.K + off < 8 * mp.M * mp.K)).1
  have hr_m2 := ft_rdBlk hv hfr (idx := 4 * B + 2) (by omega)
  rw [show readPacked mp.blkBase mp.ptrBits mp.w s.mem (4 * B + 2) = bp₁.blkMeta2 Q from hm2]
    at hr_m2
  have hr_to := ft_rdTailOwner hv hfr (idx := 2 * (bp₁.blkMeta2 Q * mp.K + off)) htIdx
  rw [htob _ hlive] at hr_to
  unfold fbSlotBktTailProg
  dsimp only
  refine Memory.FramedTriple.mono (c := 2 + 2) ?_ le_rfl fun _ _ h => h
  framed_triple_step
  rw [ite_eq_left htb_lt]
  exact hr_to.mono le_rfl fun r t ⟨hr, ht⟩ => ⟨ht, hr⟩

private theorem fbSlotBkt_liveTail {mp : BlockPoolLayout} {bp₁ : BlockPoolState} {Q off : ℕ}
    (hcv₁ : bp₁.CoreValid) (hK₁ : bp₁.K = mp.K) (hQ_le : Q ≤ bp₁.bFull) (hoff : off < mp.K)
    (hQ_dom : Q < bp₁.bFull ∨ (Q = bp₁.bFull ∧ off < bp₁.rem))
    (htg : bp₁.blkTag Q = 0 ∨ (bp₁.blkTag Q = 2 ∧ bp₁.actCur (bp₁.blkMeta1 Q) ≤ off)) :
    bp₁.LiveTail (bp₁.blkMeta2 Q * mp.K + off) :=
  let ⟨h0, h1, h2, h3, h4⟩ :=
    hcv₁.tail_bwd Q hQ_le off (hK₁ ▸ hoff) (hQ_dom.imp id And.right) htg
  ⟨_, h0, _, h2, h3, by rw [add_circOffset_mod h1, h4, hK₁]⟩

private theorem fbSlotBkt_dom {mp : BlockPoolLayout} {bp₁ : BlockPoolState}
    {π : Equiv.Perm ℕ} {p : ℕ} (hK : 0 < mp.K) (hK₁ : bp₁.K = mp.K) (hact0 : bp₁.topSwapAct = 0)
    (hfix : ∀ B, bp₁.bFull ≤ B → π B = B) (hp : p < bp₁.nSide) :
    let B := p / mp.K
    let off := p % mp.K
    let Q := π B
    B ≤ bp₁.bFull ∧ (Q < bp₁.bFull ∨ (Q = bp₁.bFull ∧ off < bp₁.rem)) ∧
      Q * mp.K + off < bp₁.nSide ∧ (Q * mp.K + off) / bp₁.K = Q ∧
      (Q * mp.K + off) % bp₁.K = off ∧ bp₁.effBlk Q off = Q := by
  have hoff : p % mp.K < mp.K := Nat.mod_lt p hK
  have hrem : bp₁.rem < mp.K := hK₁ ▸ Nat.mod_lt bp₁.nSide (hK₁ ▸ hK)
  have hn := bp₁.nSide_eq
  rw [hK₁] at hn
  have hB_le : p / mp.K ≤ bp₁.bFull := Nat.lt_succ_iff.mp <|
    (Nat.div_lt_iff_lt_mul hK).mpr <| by stride_omega
  have hbfNs : bp₁.bFull * mp.K ≤ bp₁.nSide := by omega
  have hlt : ∀ B < bp₁.bFull, π B < bp₁.bFull := fun _ => perm_lt_of_fix hfix
  have hQ_dom : π (p / mp.K) < bp₁.bFull ∨ (π (p / mp.K) = bp₁.bFull ∧ p % mp.K < bp₁.rem) := by
    rcases lt_or_eq_of_le hB_le with hltB | hEq
    · exact Or.inl (hlt _ hltB)
    · have hdm := Nat.div_add_mod p mp.K
      rw [Nat.mul_comm, hEq] at hdm
      exact Or.inr ⟨(hfix _ (hEq ▸ le_rfl)).trans hEq, by omega⟩
  have hq_lt : π (p / mp.K) * mp.K + p % mp.K < bp₁.nSide := by
    rcases lt_or_eq_of_le hB_le with hltB | hEq
    · have := hlt _ hltB
      stride_omega
    · rw [hfix _ (hEq ▸ le_rfl), Nat.mul_comm, Nat.div_add_mod]
      exact hp
  refine ⟨hB_le, hQ_dom, hq_lt, ?_, ?_,
    ite_eq_right fun h => absurd (hact0.symm.trans h.1) (by decide)⟩
  · rw [hK₁, Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hoff, Nat.add_zero]
  · rw [hK₁, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]

private theorem fbSlotBktRawProg_spec {mp : BlockPoolLayout} {w : ℕ}
    {bp₁ : BlockPoolState} {π : Equiv.Perm ℕ} {p : ℕ} {s : Memory.State}
    (hv : mp.Valid w) (hfr : mp.inFrontier s.frontier) (hcv₁ : bp₁.CoreValid)
    (hact0 : bp₁.topSwapAct = 0) (hM₁ : bp₁.M = mp.M) (hK₁ : bp₁.K = mp.K)
    (hbfMb : bp₁.bFull < mp.maxBlks) (hfix : ∀ B, bp₁.bFull ≤ B → π B = B)
    (htag : ∀ B ≤ bp₁.bFull, mp.rdBlkTag s.mem B = bp₁.blkTag (π B))
    (hm1 : ∀ B < bp₁.bFull, mp.rdBlkMeta1 s.mem B = bp₁.blkMeta1 (π B))
    (hm2 : ∀ B ≤ bp₁.bFull, mp.rdBlkMeta2 s.mem B = bp₁.blkMeta2 (π B))
    (hac : ∀ b < mp.M, mp.rdBktMeta s.mem (mp.bktStride * b + 3) = bp₁.actCode b)
    (htob : ∀ tIdx, bp₁.LiveTail tIdx →
      readPacked mp.tailOwnerBase mp.ptrBits mp.w s.mem (2 * tIdx) = bp₁.tailOwnerBkt tIdx)
    (hp : p < bp₁.nSide) (ht1 : bp₁.blkTag (π (p / mp.K)) ≠ 1) :
    let q := π (p / mp.K) * mp.K + p % mp.K
    Memory.FramedTriple w s (fbSlotBktRawProg (mp, p)) 10 ∅ fun r t =>
      t = s ∧ q < bp₁.nSide ∧ r = (bp₁.ownerOf q).1 ∧ r < mp.M := by
  dsimp only
  set B := p / mp.K
  set off := p % mp.K
  set Q := π B
  obtain ⟨hB_le, hQ_dom, hq_lt, hq_div, hq_mod, heff⟩ :=
    fbSlotBkt_dom hv.K_pos hK₁ hact0 hfix hp
  have hQ_lt : bp₁.blkTag Q ≠ 0 → Q < bp₁.bFull := fun hne =>
    hQ_dom.elim id fun ⟨h1, _⟩ => absurd ((congrArg bp₁.blkTag h1).trans hcv₁.blkTag_top) hne
  have hQ_le : Q ≤ bp₁.bFull := hQ_dom.elim le_of_lt fun ⟨h1, _⟩ => h1.le
  have htail (htg : bp₁.blkTag Q = 0 ∨ (bp₁.blkTag Q = 2 ∧ bp₁.actCur (bp₁.blkMeta1 Q) ≤ off)) :
      Memory.FramedTriple w s (fbSlotBktTailProg ((mp, B), off)) 4 ∅ fun r t =>
        t = s ∧ Q * mp.K + off < bp₁.nSide ∧ r = (bp₁.ownerOf (Q * mp.K + off)).1 ∧ r < mp.M :=
    (fbSlotBktTailProg_spec hv hfr hcv₁ hM₁ hbfMb hB_le hQ_le (Nat.mod_lt p hv.K_pos)
      (htg.imp id And.left) (hm2 B hB_le)
      (fbSlotBkt_liveTail hcv₁ hK₁ hQ_le (Nat.mod_lt p hv.K_pos) hQ_dom htg) htob).mono
      le_rfl fun _ _ ⟨ht, hr⟩ =>
      have hr' := hr.trans (by
        dsimp only [BlockPoolState.ownerOf]
        rw [hq_div, hq_mod, heff, ite_eq_right ht1, hK₁]
        rcases htg with ht0 | ⟨ht2, hle⟩
        · rw [ite_eq_right (by omega : bp₁.blkTag Q ≠ 2)]
        · rw [ite_eq_left ht2, ite_eq_right (not_lt.mpr hle)])
      ⟨ht, hq_lt, hr', hr' ▸ hM₁ ▸ (hcv₁.ownerOf_bounds_and_toPhys hq_lt).1⟩
  have hr_tag := ft_rdBlk hv hfr (idx := 4 * B) (by omega)
  rw [show readPacked mp.blkBase mp.ptrBits mp.w s.mem (4 * B) = _ from htag B hB_le] at hr_tag
  dsimp only [fbSlotBktRawProg]
  rw [ite_eq_left (hB_le.trans_lt hbfMb)]
  refine Memory.FramedTriple.mono (c := 2 + 8) ?_ (by omega) fun _ _ h => h
  framed_triple_step
  by_cases ht2 : bp₁.blkTag Q = 2
  · have hB_lt : B < bp₁.bFull := lt_of_le_of_ne hB_le fun hEq =>
      absurd (hEq ▸ hfix _ le_rfl ▸ hQ_lt (by omega)) (lt_irrefl _)
    have hb_M : bp₁.blkMeta1 Q < mp.M := hM₁ ▸ (hcv₁.act_bwd Q (hQ_lt (by omega)) ht2).1
    have hr_m1 := ft_rdBlk hv hfr (idx := 4 * B + 1) (by omega)
    rw [show readPacked mp.blkBase mp.ptrBits mp.w s.mem (4 * B + 1) = _ from hm1 B hB_lt] at hr_m1
    have hr_bm := ft_rdBktMeta hv hfr (idx := mp.bktStride * bp₁.blkMeta1 Q + 3)
      (BlockPoolLayout.bktMeta_idx_lt hv hb_M (by decide))
    rw [ite_eq_left ht2]
    refine Memory.FramedTriple.mono (c := 2 + (2 + 4)) ?_ (by omega) fun _ _ h => h
    framed_triple_step
    rw [ite_eq_left hb_M]
    framed_triple_step
    have hacCur := (BlockPoolState.actCur_of_val (hac _ hb_M).symm).symm
    rw [hK₁] at hacCur
    rw [hacCur]
    by_cases hcur : off < bp₁.actCur (bp₁.blkMeta1 Q)
    · rw [ite_eq_left hcur]
      exact (Memory.FramedTriple.pure ⟨rfl, hq_lt, by
        dsimp only [BlockPoolState.ownerOf]
        rw [hq_div, hq_mod, heff, ite_eq_right ht1, ite_eq_left ht2, ite_eq_left hcur],
        hb_M⟩).mono (Nat.zero_le 4) fun _ _ h => h
    · rw [ite_eq_right hcur]
      exact htail (Or.inr ⟨ht2, not_lt.mp hcur⟩)
  · rw [ite_eq_right ht2]
    have hlt3 : bp₁.blkTag Q < 3 := hQ_dom.elim (hcv₁.blkTag_lt Q) fun ⟨h1, _⟩ =>
      lt_of_eq_of_lt ((congrArg bp₁.blkTag h1).trans hcv₁.blkTag_top) (by decide)
    exact (htail (Or.inl (by omega))).mono (by omega) fun _ _ h => h

private theorem clientResult_fbSlotBktTailProg_lt (mp : BlockPoolLayout) {w B off : ℕ}
    (hv : mp.Valid w) (s : Memory.State) :
    (Memory.spec 0).clientResult s (fbSlotBktTailProg ((mp, B), off)) < 2 ^ w := by
  unfold fbSlotBktTailProg
  rw [StateTransitionSpec.clientResult_bind, clientResult_rdBlkArrProg]
  split_ifs
  · exact hv.fits_readPacked_ptr
  · exact Nat.two_pow_pos w

private theorem clientResult_fbSlotBktRawProg_lt (mp : BlockPoolLayout) {w p : ℕ}
    (hv : mp.Valid w) (s : Memory.State) :
    (Memory.spec 0).clientResult s (fbSlotBktRawProg (mp, p)) < 2 ^ w := by
  dsimp only [fbSlotBktRawProg]
  split_ifs
  · rw [StateTransitionSpec.clientResult_bind, clientResult_rdBlkArrProg]
    split_ifs
    · rw [StateTransitionSpec.clientResult_bind, clientResult_rdBlkArrProg]
      split_ifs
      · rw [StateTransitionSpec.clientResult_bind, clientResult_rdBktMetaProg]
        split_ifs <;> first
          | exact hv.fits_readPacked_ptr
          | exact clientResult_fbSlotBktTailProg_lt mp hv _
      · exact Nat.two_pow_pos w
    · exact clientResult_fbSlotBktTailProg_lt mp hv _
  · exact Nat.two_pow_pos w

private def fbFillOddStepProg : (BlockPoolLayout × ℕ) × ℕ → Memory.Prog ℕ
  | ((mp, baseP), t) => do
    let nSide ← Memory.read mp.hdrBase
    if baseP ≤ nSide then
      if t < nSide - baseP then
        if t < 8 * mp.M * mp.K then do
          let b ← fbSlotBktRawProg (mp, baseP + t)
          wrTailOwnerProg (mp, (2 * t + 1, b))
          pure (t + 1)
        else pure t
      else pure t
    else pure t

private theorem frontier_fbFillOddStep (d : BlockPoolLayout × ℕ) (t : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbFillOddStepProg (d, t))).frontier = s.frontier := by
  rcases d with ⟨mp, baseP⟩
  unfold fbFillOddStepProg
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
    unfold wrTailOwnerProg writePackedGenProg
    rw [clientState_writePackedProg]
    exact frontier_fbSlotBktRawProg ..
  all_goals rfl

private theorem realizesBounded_fbFillOddStep :
    RealizesBounded .exact fbFillOddStepProg
      (WordEncoding.encode (α := (BlockPoolLayout × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((mp, baseP), _) s => mp.Valid w ∧ mp.inFrontier s.frontier ∧ baseP < 2 ^ w)
      (fun _ _ => 0) := by
  have hsb := realizesBounded_fbSlotBktRaw
  have hwr := realizesBounded_wrTailOwner
  realize
  all_goals
    rcases d with ⟨⟨mp, baseP⟩, t⟩
    dsimp only at *
    obtain ⟨hv, hfr, _⟩ := h
    first | exact hv | exact hfr | (
      have hbd := meta_tail_step_bounds hv hfr hmem
      have h16 : 16 * mp.M * mp.K = 2 * (8 * mp.M * mp.K) := by
        simp only [show (16 : ℕ) = 2 * 8 from rfl, Nat.mul_assoc]
      have hnsW := hmem.mem_fits mp.hdrBase
      have hbLt := clientResult_fbSlotBktRawProg_lt mp (p := baseP + t) hv s
      stride_omega)

private def fbFillOddLoopProg : (BlockPoolLayout × ℕ) × ℕ → Memory.Prog ℕ
  | ((mp, baseP), tailLen) => iterate fbFillOddStepProg (mp, baseP) tailLen 0

private theorem frontier_fbFillOddLoopProg (x : (BlockPoolLayout × ℕ) × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbFillOddLoopProg x)).frontier = s.frontier :=
  iterate_invariant_of fbFillOddStepProg x.1 (fun _ _ st => st.frontier = s.frontier)
    (fun _ t st h => (frontier_fbFillOddStep x.1 t st).trans h) (n := x.2) (a := 0) rfl

private theorem realizesBounded_fbFillOddLoop :
    RealizesBounded .exact fbFillOddLoopProg
      (WordEncoding.encode (α := (BlockPoolLayout × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((mp, baseP), _) s => mp.Valid w ∧ mp.inFrontier s.frontier ∧ baseP < 2 ^ w)
      (fun _ _ => 0) := by
  have hiter := realizesBounded_iterate₀_frontier fbFillOddStepProg
    (fun w (mp, baseP) fr => mp.Valid w ∧ mp.inFrontier fr ∧ baseP < 2 ^ w)
    realizesBounded_fbFillOddStep
    (fun _ s => one_le_memoryCost_bind_left (le_rfl : 1 ≤ memoryCost (Memory.read _) s))
    (fun _ d a s _ => frontier_fbFillOddStep d a s)
  realize
  all_goals
    obtain ⟨hv, hfr, hb⟩ := h
    first | exact hv | exact hfr | exact hb

private theorem fbFillOddLoop_spec {mp : BlockPoolLayout} {w baseP tailLen : ℕ}
    {bp₁ : BlockPoolState} {π : Equiv.Perm ℕ} {s₂ : Memory.State}
    (hwf : Memory.WellFormed w s₂) (hv : mp.Valid w) (hfr : mp.inFrontier s₂.frontier)
    (hcv₁ : bp₁.CoreValid) (hact0 : bp₁.topSwapAct = 0)
    (hM₁ : bp₁.M = mp.M) (hK₁ : bp₁.K = mp.K) (hbfMb : bp₁.bFull < mp.maxBlks)
    (hbase_add : baseP + tailLen = bp₁.nSide) (htl8 : tailLen < 8 * mp.M * mp.K)
    (hnsEq : s₂.mem mp.hdrBase = bp₁.nSide) (hfix : ∀ B, bp₁.bFull ≤ B → π B = B)
    (htag : ∀ B ≤ bp₁.bFull, mp.rdBlkTag s₂.mem B = bp₁.blkTag (π B))
    (hm1 : ∀ B < bp₁.bFull, mp.rdBlkMeta1 s₂.mem B = bp₁.blkMeta1 (π B))
    (hm2 : ∀ B ≤ bp₁.bFull, mp.rdBlkMeta2 s₂.mem B = bp₁.blkMeta2 (π B))
    (hac : ∀ b < mp.M, mp.rdBktMeta s₂.mem (mp.bktStride * b + 3) = bp₁.actCode b)
    (htob : ∀ tIdx, bp₁.LiveTail tIdx →
      readPacked mp.tailOwnerBase mp.ptrBits mp.w s₂.mem (2 * tIdx) = bp₁.tailOwnerBkt tIdx)
    (ht1 : ∀ B, baseP / mp.K ≤ B → B ≤ bp₁.bFull → bp₁.blkTag (π B) ≠ 1) :
    Memory.FramedTriple w s₂ (fbFillOddLoopProg ((mp, baseP), tailLen)) (15 * tailLen)
      mp.tailOwnerReg fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₂.frontier ∧
        ∀ i < tailLen,
          readPacked mp.tailOwnerBase mp.ptrBits mp.w t.mem (2 * i + 1) =
            (bp₁.ownerOf (π ((baseP + i) / mp.K) * mp.K + (baseP + i) % mp.K)).1 ∧
          readPacked mp.tailOwnerBase mp.ptrBits mp.w t.mem (2 * i + 1) < mp.M := by
  obtain ⟨⟨_, _, _, _, hht⟩, ⟨_, _, _, hbm_to⟩, _, _, hblt⟩ := hv.disj_pairs
  obtain ⟨_, hbm_fp, _, _, hblk_fp, _⟩ := mp.reg_sub_fp
  obtain ⟨_, _, _, _, _, htoB⟩ := BlockPoolLayout.inFrontier_bounds hfr
  obtain ⟨_, hMPtr, _, _, _, _, _, _, _⟩ := ptr_bounds hv
  refine (Memory.FramedTriple.iterate (body := fbFillOddStepProg)
    (safe := fun w' ((mp', baseP'), _) s' =>
      mp'.Valid w' ∧ mp'.inFrontier s'.frontier ∧ baseP' < 2 ^ w')
    (w := w) (s := s₂) (c := 15) (S := mp.tailOwnerReg) (d := (mp, baseP))
    (n := tailLen) (a₀ := 0)
    (fun k i t => i = k ∧ Memory.WellFormed w t ∧ t.frontier = s₂.frontier ∧
      (∀ tIdx, bp₁.LiveTail tIdx →
        readPacked mp.tailOwnerBase mp.ptrBits mp.w t.mem (2 * tIdx) = bp₁.tailOwnerBkt tIdx) ∧
      ∀ j < k,
        readPacked mp.tailOwnerBase mp.ptrBits mp.w t.mem (2 * j + 1) =
          (bp₁.ownerOf (π ((baseP + j) / mp.K) * mp.K + (baseP + j) % mp.K)).1 ∧
        readPacked mp.tailOwnerBase mp.ptrBits mp.w t.mem (2 * j + 1) < mp.M)
    ⟨rfl, hwf, rfl, htob, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk i t ⟨hi, hwfT, hfrT, htobT, hdone⟩ ⟨_, hframe⟩ => ?_)
    fun _ _ ⟨_, hwfT, hfrT, _, hdone⟩ _ => ⟨hwfT, hfrT, hdone⟩).2
  subst i
  have hfrM : mp.inFrontier t.frontier := hfrT.symm ▸ hfr
  refine ⟨⟨hv, hfrM, lt_of_le_of_lt (by omega) (hnsEq ▸ hwf.mem_fits mp.hdrBase)⟩, ?_⟩
  have hmT : Memory.Modifies mp.tailOwnerReg s₂ t := ⟨hfrT.ge, fun a ha hna => hframe a ha hna⟩
  have hblkEq (idx : ℕ) (hidx : idx < 4 * mp.maxBlks) :=
    rdPacked_eq_of_modifies_disj hv hfr hblk_fp hblt.symm hidx hmT
  have hsb := fbSlotBktRawProg_spec hv hfrM hcv₁ hact0 hM₁ hK₁ hbfMb hfix
    (fun B hB => (hblkEq _ (by omega)).trans (htag B hB))
    (fun B hB => (hblkEq _ (by omega)).trans (hm1 B hB))
    (fun B hB => (hblkEq _ (by omega)).trans (hm2 B hB))
    (fun b hb => (rdPacked_eq_of_modifies_disj hv hfr hbm_fp hbm_to.symm
      (BlockPoolLayout.bktMeta_idx_lt hv hb (j := 3) (by decide)) hmT).trans (hac b hb))
    htobT (p := baseP + k) (by omega)
    (ht1 ((baseP + k) / mp.K) (Nat.div_le_div_right (by omega))
      (fbSlotBkt_dom hv.K_pos hK₁ hact0 hfix (p := baseP + k) (by omega)).1)
  have hhdrB := (BlockPoolLayout.inFrontier_bounds hfrM).1
  unfold fbFillOddStepProg
  refine Memory.FramedTriple.mono (c := 14 + 1) ?_ (by omega) fun _ _ h => h
  framed_triple_step
  rw [(hframe mp.hdrBase (hfrT ▸ (by omega)) (Set.disjoint_left.mp hht ⟨le_rfl, by omega⟩)).trans
      hnsEq,
    ite_eq_left (by omega : baseP ≤ bp₁.nSide), ite_eq_left (by omega : k < bp₁.nSide - baseP),
    ite_eq_left (hk.trans htl8)]
  have ht2 := (BlockPoolLayout.tailOwner_idx_lt (hk.trans htl8)).2
  refine hsb.call (c₂ := 4) (Set.empty_subset _) fun b t₁ ⟨ht₁, _, hbeq, hbM⟩ _ => ht₁ ▸
    (ft_wrSlot hv hwfT (hfrT.symm ▸ htoB) (idx := 2 * k + 1) (val := b) ht2
      (hbM.trans_le hMPtr)).call (c₂ := 0)
      Set.Subset.rfl fun _ t₂ ⟨_, hfr₂, hwf₂, hself, hother⟩ _ => Memory.FramedTriple.pure
        ⟨rfl, hwf₂, hfr₂.trans hfrT, fun tIdx htIdx => (hother (2 * tIdx) (by omega)).trans
          (htobT tIdx htIdx), fun j hj => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj)).elim
            (fun hltJ => (hother (2 * j + 1) (by omega)).symm ▸ hdone j hltJ)
            (fun hEq => hEq ▸ hself ▸ hbeq ▸ ⟨rfl, hbM⟩)⟩

private def fbCopyOddToEvenStepProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (mp, t) => do
    let _ ← Memory.read mp.hdrBase
    if t < 8 * mp.M * mp.K then do
      let b ← rdTailOwnerProg (mp, 2 * t + 1)
      wrTailOwnerProg (mp, (2 * t, b))
      pure (t + 1)
    else pure t

private theorem frontier_fbCopyOddToEvenStep (mp : BlockPoolLayout) (t : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbCopyOddToEvenStepProg (mp, t))).frontier = s.frontier := by
  unfold fbCopyOddToEvenStepProg
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_rdTailOwnerProg,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    rfl
  · rfl

private theorem realizesBounded_fbCopyOddToEvenStep :
    RealizesBounded .exact fbCopyOddToEvenStepProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (mp, _) s => mp.Valid w ∧ mp.inFrontier s.frontier) (fun _ _ => 0) := by
  have hr := realizesBounded_rdTailOwner
  have hw := realizesBounded_wrTailOwner
  realize
  all_goals
    rcases d with ⟨mp, t⟩
    dsimp only at *
    obtain ⟨hv, hfr⟩ := h
    first | exact hv | (
      have hbd := meta_tail_step_bounds hv hfr hmem
      have h16 : 16 * mp.M * mp.K = 2 * (8 * mp.M * mp.K) := by
        simp only [show (16 : ℕ) = 2 * 8 from rfl, Nat.mul_assoc]
      have htoLt : readPacked mp.tailOwnerBase mp.ptrBits mp.w s.mem (2 * t + 1) < 2 ^ w :=
        hv.fits_readPacked_ptr
      try rw [clientResult_rdTailOwnerProg] at *
      stride_omega)

private def fbCopyOddToEvenLoopProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (mp, tailLen) => iterate fbCopyOddToEvenStepProg mp tailLen 0

private theorem frontier_fbCopyOddToEvenLoopProg (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbCopyOddToEvenLoopProg x)).frontier = s.frontier :=
  iterate_invariant_of fbCopyOddToEvenStepProg x.1 (fun _ _ st => st.frontier = s.frontier)
    (fun _ t st h => (frontier_fbCopyOddToEvenStep x.1 t st).trans h) (n := x.2) (a := 0) rfl

private theorem realizesBounded_fbCopyOddToEvenLoop :
    RealizesBounded .exact fbCopyOddToEvenLoopProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (mp, _) s => mp.Valid w ∧ mp.inFrontier s.frontier) (fun _ _ => 0) := by
  have hiter := realizesBounded_iterate₀_frontier fbCopyOddToEvenStepProg
    (fun w mp fr => mp.Valid w ∧ mp.inFrontier fr)
    realizesBounded_fbCopyOddToEvenStep
    (fun _ s => one_le_memoryCost_bind_left (le_rfl : 1 ≤ memoryCost (Memory.read _) s))
    (fun _ mp a s _ => frontier_fbCopyOddToEvenStep mp a s)
  realize
  all_goals first | exact h.1 | exact h.2

private theorem fbCopyOddToEvenLoop_spec {mp : BlockPoolLayout} {w tailLen : ℕ}
    {ot : ℕ → ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : mp.Valid w) (hfr : mp.inFrontier s₀.frontier)
    (htl8 : tailLen < 8 * mp.M * mp.K)
    (hot : ∀ i < tailLen, readPacked mp.tailOwnerBase mp.ptrBits mp.w s₀.mem (2 * i + 1) = ot i ∧
      ot i < mp.M) :
    Memory.FramedTriple w s₀ (fbCopyOddToEvenLoopProg (mp, tailLen)) (7 * tailLen)
      mp.tailOwnerReg fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        ∀ i < tailLen, (extractFallback mp t.mem).ownerTail i = ot i := by
  obtain ⟨_, hMPtr, _, _, _, _, _, _, _⟩ := ptr_bounds hv
  refine (Memory.FramedTriple.iterate (body := fbCopyOddToEvenStepProg)
    (safe := fun w' (mp', _) s' => mp'.Valid w' ∧ mp'.inFrontier s'.frontier)
    (w := w) (s := s₀) (c := 7) (S := mp.tailOwnerReg) (d := mp) (n := tailLen) (a₀ := 0)
    (fun k i t => i = k ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      (∀ i, k ≤ i → i < tailLen →
        readPacked mp.tailOwnerBase mp.ptrBits mp.w t.mem (2 * i + 1) = ot i ∧ ot i < mp.M) ∧
      ∀ j < k, readPacked mp.tailOwnerBase mp.ptrBits mp.w t.mem (2 * j) = ot j)
    ⟨rfl, hwf, rfl, fun i _ hi => hot i hi, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk i t ⟨hi, hwfT, hfrT, hotT, hdone⟩ _ => ?_)
    fun _ _ ⟨_, hwfT, hfrT, _, hdone⟩ _ => ⟨hwfT, hfrT, fun i hi =>
      (ite_eq_left (hi.trans htl8)).trans (hdone i hi)⟩).2
  subst i
  have hfrM : mp.inFrontier t.frontier := hfrT.symm ▸ hfr
  refine ⟨⟨hv, hfrM⟩, ?_⟩
  obtain ⟨hodd, hM⟩ := hotT k le_rfl hk
  have htPair := BlockPoolLayout.tailOwner_idx_lt (hk.trans htl8)
  have hr_to := ft_rdTailOwner hv hfrM (idx := 2 * k + 1) htPair.2
  rw [hodd] at hr_to
  obtain ⟨hhdr, _, _, _, _, htoB⟩ := BlockPoolLayout.inFrontier_bounds hfrM
  unfold fbCopyOddToEvenStepProg
  refine Memory.FramedTriple.mono (c := 6 + 1) ?_ (by omega) fun _ _ h => h
  framed_triple_step
  rw [ite_eq_left (hk.trans htl8)]
  exact hr_to.call_eq (c₂ := 4) (Set.empty_subset _)
    ((ft_wrSlot hv hwfT htoB (idx := 2 * k) (val := ot k) htPair.1 (hM.trans_le hMPtr)).call
      (c₂ := 0) Set.Subset.rfl fun _ t₂ ⟨_, hfr₂, hwf₂, hself, hother⟩ _ =>
        Memory.FramedTriple.pure ⟨rfl, hwf₂, hfr₂.trans hfrT,
          fun j hjk hj => ⟨(hother (2 * j + 1) (by omega)).symm ▸ (hotT j (by omega) hj).1,
            (hotT j (by omega) hj).2⟩,
          fun j hj => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj)).elim
            (fun hltJ => (hother (2 * j) (by omega)).trans (hdone j hltJ))
            (fun hEq => hEq ▸ hself)⟩)

/-! ## Section 2: Public `enterFallbackSysProg` and `enterFallbackProg` -/

private def fbEnterWriteMetaProg : (BlockPoolLayout × ℕ) × ℕ → Memory.Prog Unit
  | ((mp, modeAddr), sPure) => do
    Memory.write (mp.hdrBase + 1) sPure
    Memory.write modeAddr 1

private theorem frontier_fbEnterWriteMetaProg (x : (BlockPoolLayout × ℕ) × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbEnterWriteMetaProg x)).frontier = s.frontier := by
  rcases x with ⟨⟨mp, modeAddr⟩, sPure⟩
  unfold fbEnterWriteMetaProg
  rw [StateTransitionSpec.clientState_bind, clientState_write, clientState_write]

private theorem realizesBounded_fbEnterWriteMeta :
    RealizesBounded .exact fbEnterWriteMetaProg
      (WordEncoding.encode (α := (BlockPoolLayout × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w ((mp, modeAddr), _) s =>
        mp.Valid w ∧ mp.inFrontier s.frontier ∧ modeAddr < s.frontier)
      (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨⟨mp, modeAddr⟩, _⟩
    dsimp only at h ⊢
    obtain ⟨hv, hfr, _⟩ := h
    have hbd := meta_tail_step_bounds hv hfr hmem
    wram_omega

private structure EnterReconstructArgs where
  sysL : BlockPoolSysLayout
  modeAddr : ℕ
  sPure : ℕ
  nSide : ℕ
  deriving DecidableEq

private word_enc_structure encEnterReconstructArgs : EnterReconstructArgs where
  sysL : encBlockPoolSysLayout, modeAddr : wordWords, sPure : wordWords, nSide : wordWords

private instance : WordEncoding EnterReconstructArgs := ⟨30, encEnterReconstructArgs⟩

private def fbEnterReconstructProg : EnterReconstructArgs → Memory.Prog Unit
  | ⟨L, modeAddr, sPure, nSide⟩ =>
    if sPure ≤ nSide / L.mp.K then do
      let _ ← fbFillOddLoopProg ((L.mp, sPure * L.mp.K), nSide - sPure * L.mp.K)
      let _ ← fbCopyOddToEvenLoopProg (L.mp, nSide - sPure * L.mp.K)
      fbEnterWriteMetaProg ((L.mp, modeAddr), sPure)
    else pure ()

private theorem frontier_fbEnterReconstructProg (x : EnterReconstructArgs) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbEnterReconstructProg x)).frontier = s.frontier := by
  rcases x with ⟨L, modeAddr, sPure, nSide⟩
  unfold fbEnterReconstructProg
  dsimp only
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      frontier_fbEnterWriteMetaProg, frontier_fbCopyOddToEvenLoopProg, frontier_fbFillOddLoopProg]
  · rfl

private theorem realizesBounded_fbEnterReconstruct :
    RealizesBounded .exact fbEnterReconstructProg
      (WordEncoding.encode (α := EnterReconstructArgs)) (WordEncoding.encode (α := Unit))
      (fun w args s =>
        args.sysL.Valid w ∧ args.sysL.inFrontier s.frontier ∧
          args.modeAddr < s.frontier ∧ Fits w args.nSide)
      (fun _ _ => 0) := by
  have hfo := realizesBounded_fbFillOddLoop
  have hco := realizesBounded_fbCopyOddToEvenLoop
  have hwm := realizesBounded_fbEnterWriteMeta
  realize
  all_goals
    rcases d with ⟨L, modeAddr, sPure, nSide⟩
    dsimp only at *
    obtain ⟨hv, hfr, hma, hnW⟩ := h
    have hKpos := hv.mp_valid.K_pos
    have hfrW := hmem.frontier_fits
    try rw [frontier_fbCopyOddToEvenLoopProg]
    try rw [frontier_fbFillOddLoopProg]
    first | exact hv.mp_valid | exact hfr.1 | exact hKpos.ne' | stride_omega

/-- Convert `CoreValid` `BlockPoolState` into an in-place `FallbackState` (`tailLen < 6 * M * K`)
and write `1` to `modeAddr`, framing `{modeAddr} ∪ L.OwnsAddr` (`¬ReadsWidth`). -/
def enterFallbackSysProg : BlockPoolSysLayout × ℕ → Memory.Prog Unit
  | (L, modeAddr) => do
    fbUndoTopSwapProg L
    let sPure ← fbCompactPureProg L
    let nSide ← Memory.read L.mp.hdrBase
    fbEnterReconstructProg ⟨L, modeAddr, sPure, nSide⟩

/-- `enterFallbackSysProg` preserves `s.frontier`. -/
theorem frontier_enterFallbackSysProg (x : BlockPoolSysLayout × ℕ) (s : Memory.State)
    (hw : 0 < x.1.io.pgL.w) :
    ((Memory.spec 0).clientState s (enterFallbackSysProg x)).frontier = s.frontier := by
  rcases x with ⟨L, modeAddr⟩
  unfold enterFallbackSysProg
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientState_bind, frontier_fbEnterReconstructProg, clientState_read,
    frontier_fbCompactPureProg _ _ hw, frontier_fbUndoTopSwapProg L s hw]

/-- Parameter-free `RealizesBounded .exact` certificate for `enterFallbackSysProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_enterFallbackSys :
    RealizesBounded .exact enterFallbackSysProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, modeAddr) s => L.Valid w ∧ L.inFrontier s.frontier ∧ modeAddr < s.frontier)
      (fun _ _ => 0) := by
  have hun := realizesBounded_fbUndoTopSwap
  have hcp := realizesBounded_fbCompactPure
  have hrc := realizesBounded_fbEnterReconstruct
  have hmain : RealizesBounded .exact enterFallbackSysProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, modeAddr) s => L.Valid w ∧ L.inFrontier s.frontier ∧ modeAddr < s.frontier ∧
        Memory.WellFormed w ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s (fbUndoTopSwapProg L)) (fbCompactPureProg L)))
      (fun _ _ => 0) := by
    realize
    all_goals
      rcases d with ⟨L, modeAddr⟩
      obtain ⟨hv, hfr, hma, hwf₂⟩ := h
      have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
      have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
      have hfrW := hmem.frontier_fits
      have hnsW := hwf₂.mem_fits L.mp.hdrBase
      dsimp only [Fits] at *
      try rw [frontier_fbCompactPureProg _ _ hwIo] at *
      try rw [frontier_fbUndoTopSwapProg _ _ hwIo] at *
      first | exact hv | exact hfr | exact hma | omega
  refine hmain.consequence_valid fun w (L, _) s _ hwf hvh ⟨hv, hfr, hma⟩ => ⟨hv, hfr, hma, ?_⟩
  obtain ⟨hv1, hv23⟩ := (validHistory_bind w (fbUndoTopSwapProg L) _ s).mp hvh
  obtain ⟨hv2, _⟩ := (validHistory_bind w (fbCompactPureProg L) _
    ((Memory.spec 0).clientState s (fbUndoTopSwapProg L))).mp
      (clientState_width w (fbUndoTopSwapProg L) s ▸ hv23)
  exact wellFormed_clientState (wellFormed_clientState hwf hv1) hv2

private theorem enterFallback_finalize {U V bBits w slack sPure : ℕ}
    {hBkt : ℕ → ℕ} {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout}
    {bp₁ : BlockPoolState} {π : Equiv.Perm ℕ} {s₂ s₆ : Memory.State}
    (hv : L.Valid w) (hcv₁ : bp₁.CoreValid) (hact₁ : bp₁.topSwapAct = 0)
    (hM₁ : bp₁.M = L.mp.M) (hK₁ : bp₁.K = L.mp.K) (hfix_π : ∀ B, bp₁.bFull ≤ B → π B = B)
    (hlo_π : ∀ B < sPure, bp₁.blkTag (π B) = 1) (hsp_le : sPure ≤ bp₁.bFull)
    (hsp_mul : sPure * L.mp.K ≤ bp₁.nSide)
    (htl_lt : bp₁.nSide - sPure * L.mp.K < 6 * L.mp.M * L.mp.K)
    (hns₆ : (extractFallback L.mp s₆.mem).nSide = bp₁.nSide)
    (hfb₆ : (extractFallback L.mp s₆.mem).fullBlocks = sPure)
    (hob₆ : ∀ B < sPure, (extractFallback L.mp s₆.mem).ownerBlk B = bp₁.blkMeta1 (π B))
    (hot₆ : ∀ i < bp₁.nSide - sPure * L.mp.K, (extractFallback L.mp s₆.mem).ownerTail i =
      (bp₁.ownerOf (π ((sPure * L.mp.K + i) / L.mp.K) * L.mp.K +
        (sPure * L.mp.K + i) % L.mp.K)).1)
    (hio₆ : L.io.StateInvWithSlack s₆.mem bp₁.nSide slack)
    (harr₆ : ∀ p < bp₁.nSide, slotIoPairAt L.io s₆.mem p = slotIoPairAt L.io s₂.mem p)
    (href₂ : PoolItemsRefines U V bBits hBkt bp₁.nSide
      (fun p => (bp₁.ownerOf (π (p / L.mp.K) * L.mp.K + p % L.mp.K)).1)
      (slotIoPairAt L.io s₂.mem) s_abs) :
    let fb := extractFallback L.mp s₆.mem
    fb.nSide = bp₁.nSide ∧ fb.Valid ∧ L.io.StateInvWithSlack s₆.mem bp₁.nSide slack ∧
    PoolItemsRefines U V bBits hBkt bp₁.nSide fb.owner (slotIoPairAt L.io s₆.mem) s_abs := by
  have hK := hv.mp_valid.K_pos
  set σ := fun p => π (p / L.mp.K) * L.mp.K + p % L.mp.K
  have hdom (p : ℕ) (hp : p < bp₁.nSide) := fbSlotBkt_dom hK hK₁ hact₁ hfix_π hp
  have how₆ (p : ℕ) (hp : p < bp₁.nSide) :
      (extractFallback L.mp s₆.mem).owner p = (bp₁.ownerOf (σ p)).1 := by
    unfold FallbackState.owner
    rw [hfb₆, show (extractFallback L.mp s₆.mem).K = L.mp.K from rfl]
    by_cases hpLo : p < sPure * L.mp.K
    · have hd : p / L.mp.K < sPure := (Nat.div_lt_iff_lt_mul hK).mpr hpLo
      obtain ⟨_, _, _, hdσ, hmσ, heff⟩ := hdom p hp
      rw [ite_eq_left hpLo, hob₆ _ hd]
      unfold BlockPoolState.ownerOf
      dsimp only
      rw [hdσ, hmσ, heff, ite_eq_left (hlo_π _ hd)]
    · rw [ite_eq_right hpLo, hot₆ _ (by omega), Nat.add_sub_of_le (Nat.le_of_not_lt hpLo)]
  have htl₆ : (extractFallback L.mp s₆.mem).tailLen = bp₁.nSide - sPure * L.mp.K :=
    hns₆ ▸ hfb₆ ▸ rfl
  have hval₆ : (extractFallback L.mp s₆.mem).Valid :=
    { blocks_le := hns₆ ▸ hfb₆ ▸ hsp_mul, tail_le := htl₆ ▸ htl_lt.le
      blk_lt := fun B hB => (show (extractFallback L.mp s₆.mem).M = L.mp.M from rfl) ▸
        hM₁ ▸ (hob₆ B (hfb₆ ▸ hB) ▸ (hcv₁.slab_bwd (π B)
          (perm_lt_of_fix hfix_π (lt_of_lt_of_le (hfb₆ ▸ hB) hsp_le)) (hlo_π B (hfb₆ ▸ hB))).1)
      tail_lt := fun t ht => htl₆ ▸ ht |> fun ht' => hot₆ t ht' ▸
        (show (extractFallback L.mp s₆.mem).M = L.mp.M from rfl) ▸ hM₁ ▸
          let ⟨_, _, hσ_lt, _⟩ := hdom (sPure * L.mp.K + t) (Nat.add_lt_of_lt_sub' ht')
          (hcv₁.ownerOf_bounds_and_toPhys hσ_lt).1 }
  exact ⟨hns₆, hval₆, hio₆, href₂.congr how₆ harr₆⟩

private theorem fbEnterWriteMetaProg_spec {w sPure modeAddr nSide slack : ℕ}
    {L : BlockPoolSysLayout} {s₄ : Memory.State} (hwf₄ : Memory.WellFormed w s₄)
    (hv : L.Valid w) (hfr₄ : L.inFrontier s₄.frontier) (hmFr : modeAddr < s₄.frontier)
    (hmode : modeAddr ∉ L.OwnsAddr) (hspFit : Fits w sPure)
    (hio₄ : L.io.StateInvWithSlack s₄.mem nSide slack) :
    Memory.FramedTriple w s₄ (fbEnterWriteMetaProg ((L.mp, modeAddr), sPure)) 2
      ({modeAddr} ∪ L.OwnsAddr) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₄.frontier ∧ t.mem modeAddr = 1 ∧
        extractFallback L.mp t.mem = { extractFallback L.mp s₄.mem with fullBlocks := sPure } ∧
        L.io.StateInvWithSlack t.mem nSide slack ∧
        (∀ p < nSide, slotIoPairAt L.io t.mem p = slotIoPairAt L.io s₄.mem p) ∧
        (∀ a ∈ L.io.ownedSet, t.mem a = s₄.mem a) := by
  obtain ⟨hhdr, _⟩ := BlockPoolLayout.inFrontier_bounds hfr₄.1
  obtain ⟨hhdrSub, _⟩ := L.mp.reg_sub_fp
  have h1fit : Fits w 1 :=
    (by decide : 1 < 2 ^ 11).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      hv.mp_valid.eleven_le_w)
  have hft : Memory.FramedTriple w s₄ (fbEnterWriteMetaProg ((L.mp, modeAddr), sPure)) 2
      ({modeAddr} ∪ L.OwnsAddr) fun _ t =>
        t.frontier = s₄.frontier ∧ t.mem modeAddr = 1 ∧
        extractFallback L.mp t.mem = { extractFallback L.mp s₄.mem with fullBlocks := sPure } ∧
        L.io.StateInvWithSlack t.mem nSide slack ∧
        (∀ p < nSide, slotIoPairAt L.io t.mem p = slotIoPairAt L.io s₄.mem p) ∧
        (∀ a ∈ L.io.ownedSet, t.mem a = s₄.mem a) := by
    unfold fbEnterWriteMetaProg
    dsimp only
    framed_triple
    · exact Set.mem_union_right _ (Set.mem_union_left _ (hhdrSub ⟨by omega, by omega⟩))
    set s₅ : Memory.State := ⟨Function.update s₄.mem (L.mp.hdrBase + 1) sPure, s₄.frontier⟩
    have hio₆_eq (a : ℕ) (ha : a ∈ L.io.ownedSet) :
        Function.update s₅.mem modeAddr 1 a = s₄.mem a :=
      (Function.update_of_ne (fun (h : a = modeAddr) =>
          hmode (Set.mem_union_right _ (h ▸ ha))) 1 s₅.mem).trans
        (Function.update_of_ne (fun (he : a = L.mp.hdrBase + 1) => Set.disjoint_left.mp hv.disjoint
          (hhdrSub ⟨by omega, by omega⟩) (he ▸ ha)) sPure s₄.mem)
    obtain ⟨hio₆, harr₆⟩ := L.io.congr_of_outside (hv.io_valid.hwEq ▸ hv.io_valid.hw) hio₄ hio₆_eq
    exact ⟨rfl, Function.update_self ..,
      (extractFallback_congr hv.mp_valid.w_pos fun a ha => Function.update_of_ne
        (fun (h : a = modeAddr) => hmode (Set.mem_union_left _ (h ▸ ha))) 1 s₅.mem).trans
        (extractFallback_writeFullBlocks hv.mp_valid (val := sPure)), hio₆, harr₆, hio₆_eq⟩
  exact (hft.wellFormed hwf₄).mono le_rfl
    fun _ _ ⟨⟨hfr, hm, hfb, hio, harr, hioEq⟩, hwf'⟩ => ⟨hwf', hfr, hm, hfb, hio, harr, hioEq⟩

private theorem fbEnterReconstructProg_spec {U V bBits w slack sPure modeAddr : ℕ}
    {hBkt : ℕ → ℕ} {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout}
    {bp₁ : BlockPoolState} {π : Equiv.Perm ℕ} {s₁ s₂ : Memory.State}
    (hv : L.Valid w) (hfr₁ : L.inFrontier s₁.frontier) (hmFr : modeAddr < s₁.frontier)
    (hmode : modeAddr ∉ L.OwnsAddr) (hcv₁ : bp₁.CoreValid) (hact₁ : bp₁.topSwapAct = 0)
    (hrep₁ : BlockPoolRep L.mp bp₁ s₁.mem) (hc : CompactPost w slack L bp₁ s₁ sPure π s₂)
    (hns_s₂ : s₂.mem L.mp.hdrBase = bp₁.nSide)
    (hac₂ : ∀ b < L.mp.M, L.mp.rdBktMeta s₂.mem (L.mp.bktStride * b + 3) = bp₁.actCode b)
    (htob₂ : ∀ tIdx, bp₁.LiveTail tIdx →
      readPacked L.mp.tailOwnerBase L.mp.ptrBits L.mp.w s₂.mem (2 * tIdx) = bp₁.tailOwnerBkt tIdx)
    (href₂ : PoolItemsRefines U V bBits hBkt bp₁.nSide
      (fun p => (bp₁.ownerOf (π (p / L.mp.K) * L.mp.K + p % L.mp.K)).1)
      (slotIoPairAt L.io s₂.mem) s_abs) :
    Memory.FramedTriple w s₂ (fbEnterReconstructProg ⟨L, modeAddr, sPure, bp₁.nSide⟩)
      (22 * bp₁.nSide + 2) ({modeAddr} ∪ L.OwnsAddr) fun _ t =>
        let fb := extractFallback L.mp t.mem
        Memory.WellFormed w t ∧ t.frontier = s₁.frontier ∧
        t.mem modeAddr = 1 ∧ fb.nSide = bp₁.nSide ∧ fb.Valid ∧
        L.io.StateInvWithSlack t.mem bp₁.nSide slack ∧
        PoolItemsRefines U V bBits hBkt bp₁.nSide fb.owner (slotIoPairAt L.io t.mem) s_abs ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₁.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₁.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₁.mem idx) := by
  have hbfMb := hcv₁.bFull_lt_maxBlks (hrep₁.K_eq ▸ hrep₁.nSide_lt)
  have hsp_div : sPure ≤ bp₁.nSide / L.mp.K := (Nat.le_div_iff_mul_le hv.mp_valid.K_pos).mpr
    ((Nat.mul_le_mul_right L.mp.K hc.sPure_le).trans (hrep₁.K_eq ▸ Nat.div_mul_le_self _ _))
  obtain ⟨hsp_mul, htl_lt6⟩ := hc.tail_lt
  set tailLen := bp₁.nSide - sPure * L.mp.K
  have htl8 : tailLen < 8 * L.mp.M * L.mp.K := lt_of_lt_of_le htl_lt6
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  obtain ⟨⟨_, _, _, _, hdht⟩, _, _, _, hdbl_to⟩ := hv.mp_valid.disj_pairs
  obtain ⟨hhdr_fp, _, _, _, hblk_fp, hto_fp⟩ := L.mp.reg_sub_fp
  unfold fbEnterReconstructProg
  dsimp only
  rw [ite_eq_left hsp_div]
  refine ((fbFillOddLoop_spec hc.wf hv.mp_valid (hc.fr_eq.symm ▸ hfr₁).1 hcv₁ hact₁
    hrep₁.M_eq hrep₁.K_eq hbfMb (Nat.add_sub_of_le hsp_mul) htl8 hns_s₂ hc.fix_hi
    hc.blkTag_eq hc.blkMeta1_eq hc.blkMeta2_eq hac₂ htob₂ fun B hlo hhi =>
      (lt_or_eq_of_le hhi).elim
        (hc.mid_nonpure B ((Nat.mul_div_cancel sPure hv.mp_valid.K_pos) ▸ hlo))
        fun hEq => by
          rw [hEq, hc.fix_hi _ le_rfl, hcv₁.blkTag_top]
          decide).call (c₂ := 7 * tailLen + 2)
    (fun _ h => Set.mem_union_right _ (Or.inl (hto_fp h)))
    fun _ s₃ ⟨hwf₃, hfr₃, hot₃⟩ hm₃ => ((fbCopyOddToEvenLoop_spec hwf₃ hv.mp_valid
      (hfr₃.symm ▸ hc.fr_eq.symm ▸ hfr₁).1 htl8 (ot := fun i => (bp₁.ownerOf (π ((sPure * L.mp.K
        + i) / L.mp.K) * L.mp.K + (sPure * L.mp.K + i) % L.mp.K)).1) fun i hi =>
        ⟨(hot₃ i hi).1, (hot₃ i hi).1.symm ▸ (hot₃ i hi).2⟩).call (c₂ := 2)
      (fun _ h => Set.mem_union_right _ (Or.inl (hto_fp h)))
      fun _ s₄ ⟨hwf₄, hfr₄, hot₄⟩ hm₄ => ?_)).mono (by omega) fun _ _ h => h
  have hfr₂ := (hc.fr_eq.symm ▸ hfr₁).1
  have hto_out (a : ℕ) (ha : a < s₂.frontier) (hna : a ∉ L.mp.tailOwnerReg) :=
    (hm₄.2 a (hfr₃.symm ▸ ha) hna).trans (hm₃.2 a ha hna)
  have hio₄_eq (a : ℕ) (ha : a ∈ L.io.ownedSet) : s₄.mem a = s₂.mem a :=
    hto_out a ((hc.fr_eq.symm ▸ hfr₁).2.mem_owned_lt ha)
      fun h => Set.disjoint_left.mp hv.disjoint (hto_fp h) ha
  obtain ⟨hio₄, harr₄⟩ := L.io.congr_of_outside (hv.io_valid.hwEq ▸ hv.io_valid.hw)
    hc.io_inv hio₄_eq
  have hfrS₄ : s₄.frontier = s₁.frontier := hfr₄.trans (hfr₃.trans hc.fr_eq)
  have hob₄ (B : ℕ) (hB : B < sPure) :
      (extractFallback L.mp s₄.mem).ownerBlk B = bp₁.blkMeta1 (π B) :=
    have hB_mb : B < L.mp.maxBlks := hB.trans_le (hc.sPure_le.trans hbfMb.le)
    (ite_eq_left hB_mb).trans ((readPacked_congr hv.mp_valid.w_pos (fun a ha => hto_out a
      (hfr₂ a (hblk_fp ha)) fun h => Set.disjoint_left.mp hdbl_to ha h) (by omega)).trans
      (hc.blkMeta1_eq B (hB.trans_le hc.sPure_le)))
  refine (fbEnterWriteMetaProg_spec hwf₄ hv (hfrS₄.symm ▸ hfr₁) (hfrS₄.symm ▸ hmFr) hmode
    (lt_of_le_of_lt (hsp_div.trans (Nat.div_le_self _ _)) (hv.mp_valid.hwEq ▸ hrep₁.nSide_fits))
    hio₄).weaken Set.Subset.rfl fun _ s₆ ⟨hwf₆, hfr₆, hmode₆, hfb₆, hio₆, harr₆, hio₆_eq⟩ _ =>
    let ⟨hf1, hf2, hf3, hf4⟩ := enterFallback_finalize hv hcv₁ hact₁ hrep₁.M_eq hrep₁.K_eq
      hc.fix_hi hc.lo_pure hc.sPure_le hsp_mul htl_lt6
      (hfb₆ ▸ (hto_out L.mp.hdrBase (hfr₂ L.mp.hdrBase
        (hhdr_fp ⟨le_rfl, by omega⟩)) (fun h => Set.disjoint_left.mp hdht
        ⟨le_rfl, by omega⟩ h)).trans hns_s₂) (hfb₆ ▸ rfl)
      (fun B hB => hfb₆ ▸ hob₄ B hB) (fun i hi => hfb₆ ▸ hot₄ i hi) hio₆
      (fun p hp => (harr₆ p hp).trans (harr₄ p hp)) href₂
    ⟨hwf₆, hfr₆.trans hfrS₄, hmode₆, hf1, hf2, hf3, hf4,
      fun hnz => L.io.partner_trans (hc.partner_eq hnz) (L.io.partner_congr_of_outside
        (hv.io_valid.hwEq ▸ hv.io_valid.hw) hc.io_inv
        (fun a ha => (hio₆_eq a ha).trans (hio₄_eq a ha)) hnz)⟩

/-- `Memory.FramedTriple` spec for `enterFallbackSysProg` (frame `{modeAddr} ∪ L.OwnsAddr`). -/
theorem enterFallbackSysProg_framedTriple {U V bBits w slack modeAddr : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hmFr : modeAddr < s₀.frontier)
    (hmode : modeAddr ∉ L.OwnsAddr) (hcv : bp.CoreValid) (hrep : BlockPoolRep L.mp bp s₀.mem)
    (hio : L.io.StateInvWithSlack s₀.mem bp.nSide slack)
    (href : PoolItemsRefines U V bBits hBkt bp.nSide (fun p => (bp.ownerOf p).1)
      (slotIoPairAt L.io s₀.mem) s_abs) :
    Memory.FramedTriple w s₀ (enterFallbackSysProg (L, modeAddr))
      ((if bp.topSwapAct = 1 then 81 * bp.topSwapCur + 6 else 1) +
        (81 * L.mp.K + 39) * bp.bFull + 22 * bp.nSide + 4)
      ({modeAddr} ∪ L.OwnsAddr) fun _ t =>
        let fb := extractFallback L.mp t.mem
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        t.mem modeAddr = 1 ∧ fb.nSide = bp.nSide ∧ fb.Valid ∧
        L.io.StateInvWithSlack t.mem bp.nSide slack ∧
        PoolItemsRefines U V bBits hBkt bp.nSide fb.owner (slotIoPairAt L.io t.mem) s_abs ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  have hun := fbUndoTopSwapProg_spec hwf hv hfr hcv hrep hio href
  dsimp only at hun
  unfold enterFallbackSysProg
  dsimp only
  refine Memory.FramedTriple.mono (c := (if bp.topSwapAct = 1 then 81 * bp.topSwapCur + 6 else 1) +
    ((81 * L.mp.K + 39) * bp.bFull + 22 * bp.nSide + 4)) ?_ (by omega) fun _ _ h => h
  refine hun.call (c₂ := (81 * L.mp.K + 39) * bp.bFull + 22 * bp.nSide + 4)
    Set.subset_union_right fun _ s₁ ⟨_, hwf₁, hfr₁, hcv₁, hrep₁, hio₁, href₁, hpg₁⟩ _ => ?_
  let hfr₁' : L.inFrontier s₁.frontier := hfr₁.symm ▸ hfr
  refine ((fbCompactPureProg_spec hwf₁ hv hfr₁' hcv₁ hrep₁ hio₁ href₁).call
    (c₂ := 22 * bp.nSide + 3)
    (fun _ h => Set.mem_union_right _ (h.imp (fun hb => Or.inl (Or.inr hb)) id))
    fun sPure s₂ ⟨π, hc, href₂⟩ hm₂ => ?_).mono (by
      have hbFull₁ : ({ bp with topSwapAct := 0 } : BlockPoolState).bFull = bp.bFull := rfl
      rw [hbFull₁]
      omega) fun _ _ h => h
  obtain ⟨⟨_, _, _, hhb, _⟩, ⟨_, _, hbm_blk, _⟩, _, _, hdbl_to⟩ := hv.mp_valid.disj_pairs
  obtain ⟨hhdr, _⟩ := BlockPoolLayout.inFrontier_bounds hfr₁'.1
  have hns₂ : s₂.mem L.mp.hdrBase = bp.nSide := (hm₂.2 _ (by omega) fun h => h.elim
    (Set.disjoint_left.mp hhb ⟨le_rfl, by omega⟩)
    (Set.disjoint_left.mp hv.disjoint (L.mp.reg_sub_fp.1 ⟨le_rfl, by omega⟩))).trans
    hrep₁.hdr_nSide
  obtain ⟨_, hbm_fp, _, _, _, hto_fp⟩ := L.mp.reg_sub_fp
  have hac₂ (b : ℕ) (hb : b < L.mp.M) := (rdPacked_eq_of_modifies_disj
    hv.mp_valid hfr₁'.1 hbm_fp (Disjoint.union_left hbm_blk.symm
      (hv.disjoint.mono_left hbm_fp).symm)
    (BlockPoolLayout.bktMeta_idx_lt hv.mp_valid hb (j := 3) (by decide)) hm₂).trans
    (hrep₁.bkt_actCode b hb)
  have htob₂ (tIdx : ℕ) (htIdx : { bp with topSwapAct := 0 }.LiveTail tIdx) :=
    (rdPacked_eq_of_modifies_disj hv.mp_valid hfr₁'.1 hto_fp
      (Disjoint.union_left hdbl_to (hv.disjoint.mono_left hto_fp).symm)
      (BlockPoolLayout.tailOwner_idx_lt (hrep₁.M_eq ▸ hrep₁.K_eq ▸
        hcv₁.liveTail_lt htIdx)).1 hm₂).trans (hrep₁.tailOwnerBkt tIdx htIdx)
  refine Memory.FramedTriple.mono (c := (22 * bp.nSide + 2) + 1) ?_ (by omega) fun _ _ h => h
  framed_triple_step
  · exact hc.fr_eq ▸ (by omega : L.mp.hdrBase < s₁.frontier)
  rw [hns₂]
  exact (fbEnterReconstructProg_spec hv hfr₁' (hfr₁.symm ▸ hmFr) hmode hcv₁ rfl hrep₁ hc
    hns₂ hac₂ htob₂ href₂).mono le_rfl
    fun _ t ⟨hwf', hfr', hm', hns', hval', hio', href', hpg'⟩ => ⟨hwf',
      hfr'.trans hfr₁, hm', hns', hval', hio', href',
      fun hnz => L.io.partner_trans (hpg₁ hnz) (hpg' hnz)⟩

/-- Convert `CoreValid` `BlockPoolState` on `fl : FallbackLayout` to `FallbackLayout.StateInv`
(`fallbackMode := 1`, `tailLen < 6 * M * K`) without touching `metaBase`/`bktHashReg`. -/
def enterFallbackProg (fl : FallbackLayout) : Memory.Prog Unit :=
  enterFallbackSysProg (fl.sysL, fl.metaBase + 1)

/-- `enterFallbackProg` preserves `s.frontier`. -/
theorem frontier_enterFallbackProg (fl : FallbackLayout) (s : Memory.State)
    (hw : 0 < fl.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (enterFallbackProg fl)).frontier = s.frontier :=
  frontier_enterFallbackSysProg (fl.sysL, fl.metaBase + 1) s hw

/-- Parameter-free `RealizesBounded .exact` certificate for `enterFallbackProg` (`¬ReadsWidth`). -/
theorem realizesBounded_enterFallback :
    RealizesBounded .exact enterFallbackProg
      (WordEncoding.encode (α := FallbackLayout)) (WordEncoding.encode (α := Unit))
      (fun w fl s => fl.Valid w ∧ fl.inFrontier s.frontier) (fun _ _ => 0) := by
  have hsys := realizesBounded_enterFallbackSys
  realize
  all_goals
    obtain ⟨hv, _, _, hsys_fr⟩ := h
    have hfrW := hmem.frontier_fits
    dsimp only [FallbackLayout.inFrontier, Fits] at *
    first | exact hv.sys_valid | exact hsys_fr | omega

/-- `Memory.FramedTriple` specification for `enterFallbackProg` (frame `fl.OwnsAddr`). -/
theorem enterFallbackProg_spec {w slack : ℕ} {fl : FallbackLayout}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {bp : BlockPoolState} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w) (hfr : fl.inFrontier s₀.frontier)
    (hN : s₀.mem fl.metaBase = fl.N)
    (hseed : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.sysL.mp.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s₀.mem)
    (hcv : bp.CoreValid) (hrep : BlockPoolRep fl.sysL.mp bp s₀.mem)
    (hio : fl.sysL.io.StateInvWithSlack s₀.mem bp.nSide slack)
    (href : PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) bp.nSide
      (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.sysL.io s₀.mem) s_abs) :
    Memory.FramedTriple w s₀ (enterFallbackProg fl)
      ((if bp.topSwapAct = 1 then 81 * bp.topSwapCur + 6 else 1) +
        (81 * fl.sysL.mp.K + 39) * bp.bFull + 22 * bp.nSide + 4)
      fl.OwnsAddr fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        (extractFallback fl.sysL.mp t.mem).nSide = bp.nSide ∧
        fl.StateInv slack θ_bkt t.mem s_abs ∧
        (fl.sysL.io.usePaged ≠ 0 →
          extractPageUnperm fl.sysL.io.pgL t.mem = extractPageUnperm fl.sysL.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair fl.sysL.io.pgL s₀.mem).virtLen fl.sysL.io.partner.side,
            slotIoPairAt fl.sysL.io.partner t.mem idx =
              slotIoPairAt fl.sysL.io.partner s₀.mem idx) := by
  obtain ⟨_, _, hsys_fr⟩ := hfr
  unfold enterFallbackProg
  refine (enterFallbackSysProg_framedTriple hwf hv.sys_valid hsys_fr (by omega)
    (Set.disjoint_left.mp hv.disjoint_hdr_sys ⟨by omega, by omega⟩) hcv hrep hio href).weaken
    Set.Subset.rfl fun _ t ⟨hwf', hfr', hmode, hns, hval, hio', href', hpg⟩ hm =>
      ⟨hwf', hfr', hns, ⟨(hm.2 fl.metaBase (by omega) fun h => h.elim
          (fun he => absurd (Set.mem_singleton_iff.mp he) (by omega)) (Set.disjoint_left.mp
            hv.disjoint_hdr_sys ⟨le_rfl, by omega⟩)).trans hN, hmode, hseed.congr_on
          hv.sys_valid.mp_valid.w_pos (fun a h1 h2 => hm.2 a (by omega)
            (hv.not_owns_seeds ⟨h1, h2⟩)), hval, hns.trans_le hio.len_le_nCap,
        hns.symm ▸ hio', hns.symm ▸ href'⟩, hpg⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
