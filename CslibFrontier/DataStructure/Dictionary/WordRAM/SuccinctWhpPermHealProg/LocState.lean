/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# Overflow-Free 2-Bit `locState` Accessor `Memory.Prog` Subroutines

This module implements `readLocStateGenProg` and `writeLocStateGenProg`, avoiding `b * totalLoc`
product overflow when `n_max` approaches `2 ^ w`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.ReadLocStatePre`, `readLocStateGenProg`,
  `WriteLocStatePre`, `writeLocStateGenProg`: overflow-free 2-bit `offLocState` accessors.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_readLocStateGen`,
  `readLocStateGenProg_spec`, `realizes_writeLocStateGen`, `writeLocStateGenProg_spec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local wram_arith] offPoolOwner offPoolFreeStack offBackAux offQuotWhp offHashFp
  offHashBkt

/-! ## Section 1: Overflow-Free 2-Bit `offLocState` Accessors -/

section LocStateHelpers

attribute [local simp] clientResult_pure_whp clientState_pure_whp clientState_readPackedGen

/-- Compute `(wordOffset 2 w (b * totalLoc + loc), bitOffset 2 w (b * totalLoc + loc))` without
forming `b * totalLoc` directly (`d = ((totalLoc, w), (b, loc))`). -/
@[irreducible] private def locStateOffsetProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let totalLoc ← pure d.1.1
  let w ← pure d.1.2
  let b ← pure d.2.1
  let loc ← pure d.2.2
  let two_v ← pure 2
  let T2 ← pure (two_v * totalLoc)
  let L2 ← pure (two_v * loc)
  let qb ← pure (b / w)
  let rb ← pure (b % w)
  let qT ← pure (T2 / w)
  let rT ← pure (T2 % w)
  let qL ← pure (L2 / w)
  let rL ← pure (L2 % w)
  let wqT ← pure (w * qT)
  let p1 ← pure (qb * wqT)
  let p2 ← pure (qb * rT)
  let p3 ← pure (rb * qT)
  let s1 ← pure (p1 + p2)
  let s2 ← pure (s1 + p3)
  let s3 ← pure (s2 + qL)
  let rb_rT ← pure (rb * rT)
  let remSum ← pure (rb_rT + rL)
  let remDiv ← pure (remSum / w)
  let wOff ← pure (s3 + remDiv)
  let bOff ← pure (remSum % w)
  pure (wOff, bOff)

private theorem locStateOffset_eq {totalLoc w b loc : ℕ} (hw : 0 < w) :
    let T2 := 2 * totalLoc
    let L2 := 2 * loc
    let qb := b / w
    let rb := b % w
    let qT := T2 / w
    let rT := T2 % w
    let qL := L2 / w
    let rL := L2 % w
    let s3 := qb * (w * qT) + qb * rT + rb * qT + qL
    let remSum := rb * rT + rL
    s3 + remSum / w = wordOffset 2 w (b * totalLoc + loc) ∧
    remSum % w = bitOffset 2 w (b * totalLoc + loc) := by
  intro T2 L2 qb rb qT rT qL rL s3 remSum
  have hb_eq : w * qb + rb = b := Nat.div_add_mod b w
  have hT_eq : w * qT + rT = T2 := Nat.div_add_mod T2 w
  have hL_eq : w * qL + rL = L2 := Nat.div_add_mod L2 w
  have h2idx : (b * totalLoc + loc) * 2 = remSum + s3 * w := by
    dsimp only [remSum, s3]
    calc (b * totalLoc + loc) * 2
        = b * T2 + L2 := by dsimp only [T2, L2]; ring
      _ = (w * qb + rb) * (w * qT + rT) + (w * qL + rL) := by rw [hb_eq, hT_eq, hL_eq]
      _ = (rb * rT + rL) + (qb * (w * qT) + qb * rT + rb * qT + qL) * w := by ring
  rw [wordOffset_eq_mul_div hw, bitOffset_eq_mul_mod, h2idx,
    Nat.add_mul_div_right _ _ hw, Nat.add_mul_mod_self_right]
  exact ⟨Nat.add_comm _ _, rfl⟩

/-- Precondition for `locStateOffsetProg`. -/
private def LocStateOffsetPre (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (_s : Memory.State) : Prop :=
  d.1.2 = w ∧ 3 ≤ w ∧ 2 * d.1.1 < 2 ^ w ∧ d.2.2 < d.1.1 ∧
  Fits w (wordOffset 2 w (d.2.1 * d.1.1 + d.2.2))

private theorem realizes_locStateOffset :
    Realizes .exact locStateOffsetProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      LocStateOffsetPre
      (fun _ _ => 0) := by
  unfold locStateOffsetProg
  realize
  all_goals (
    rcases d with ⟨⟨totalLoc, w_in⟩, b, loc⟩
    clear hmem
    dsimp only [LocStateOffsetPre] at h
    obtain ⟨hw_in, hw3, h2T, hloc_lt, hfit_wOff⟩ := h
    subst w_in
    have hw : 0 < w := by omega
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    have h2_fit : Fits w 2 :=
      (by decide : 2 < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos hw3)
    have h2L : 2 * loc < 2 ^ w := by omega
    have hmod_b : b % w < w := Nat.mod_lt _ hw
    have hmod_T : (2 * totalLoc) % w < w := Nat.mod_lt _ hw
    have hmod_L : (2 * loc) % w < w := Nat.mod_lt _ hw
    have hrem_lt : (b % w) * ((2 * totalLoc) % w) + (2 * loc) % w < 2 ^ w := by
      have hrb : b % w ≤ w - 1 := by omega
      have hrT : (2 * totalLoc) % w ≤ w - 1 := by omega
      have hrL : (2 * loc) % w ≤ w - 1 := by omega
      have hmul : (b % w) * ((2 * totalLoc) % w) ≤ (w - 1) * (w - 1) := Nat.mul_le_mul hrb hrT
      have hsum : (w - 1) * (w - 1) + (w - 1) = (w - 1) * w := by
        cases w with
        | zero => omega
        | succ w' => simp only [Nat.add_sub_cancel]; ring
      exact (Nat.add_le_add hmul hrL).trans_lt (hsum ▸ pred_mul_self_lt_two_pow (by omega))
    obtain ⟨hwOff_eq, _⟩ := locStateOffset_eq (totalLoc := totalLoc) (b := b) (loc := loc) hw
    try dsimp only at *
    set t1 := b / w * (w * (2 * totalLoc / w))
    set t2 := b / w * (2 * totalLoc % w)
    set t3 := b % w * (2 * totalLoc / w)
    set t4 := 2 * loc / w
    set t5 := (b % w * (2 * totalLoc % w) + 2 * loc % w) / w
    have hfit_sum : t1 + t2 + t3 + t4 + t5 < 2 ^ w := hwOff_eq.symm ▸ hfit_wOff
    clear_value t1 t2 t3 t4 t5
    first
    | omega
    | exact h2T
    | exact h2L
    | exact (Nat.mul_div_le (2 * totalLoc) w).trans_lt h2T
    | exact hrem_lt
    | exact (Nat.le_add_right _ _).trans_lt hrem_lt
    | (change _ < 2 ^ w; omega)
  )

private theorem locStateOffsetProg_spec {totalLoc w F b loc : ℕ} (hw : 0 < w) (s : Memory.State) :
    ExactReadSpec w F s (locStateOffsetProg ((totalLoc, w), (b, loc)))
      (wordOffset 2 w (b * totalLoc + loc), bitOffset 2 w (b * totalLoc + loc)) 0 := by
  obtain ⟨hwOff, hbOff⟩ := locStateOffset_eq (totalLoc := totalLoc) (b := b) (loc := loc) hw
  unfold locStateOffsetProg
  simp only [pure_bind]
  exact ⟨rfl, Prod.ext hwOff hbOff, rfl, validProg_pure _⟩

/-- Precondition for `readLocStateGenProg` (`d = (((base, offLoc), (totalLoc, w)), (b, loc))`). -/
@[expose] def ReadLocStatePre (w : ℕ) :
    ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop
  | (((base, offLoc), (totalLoc, w_in)), (b, loc)), _ =>
    ∃ M,
      w_in = w ∧ 3 ≤ w ∧ 2 * totalLoc < 2 ^ w ∧
      b < M ∧ loc < totalLoc ∧
      Fits w (base + offLoc + packedWords (M * totalLoc) 2 w)

/-- Read `readPacked (base + offLoc) 2 w s.mem (b * totalLoc + loc)` without overflowing `w` bits
(`d = (((base, offLoc), (totalLoc, w)), (b, loc))`). -/
@[irreducible] def readLocStateGenProg : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog ℕ
  | (((base_in, offLoc_in), (totalLoc, w_in)), (b, loc)) => do
    let wb_pair ← locStateOffsetProg ((totalLoc, w_in), (b, loc))
    let wOff ← pure wb_pair.1
    let bOff ← pure wb_pair.2
    let base ← pure base_in
    let offLoc ← pure offLoc_in
    let w ← pure w_in
    let one_v ← pure 1
    let two_v ← pure 2
    let wb ← pure (w - bOff)
    let k0 ← if wb < two_v then pure wb else pure two_v
    let k1 ← pure (two_v - k0)
    let baseOff ← pure (base + offLoc)
    let addr0 ← pure (baseOff + wOff)
    let addr1 ← pure (addr0 + one_v)
    let word0 ← Memory.read addr0
    let word1 ← Memory.read addr1
    let m0 ← pure ((one_v <<< k0) - one_v)
    let m1 ← pure ((one_v <<< k1) - one_v)
    let low ← pure ((word0 >>> bOff) &&& m0)
    let high ← pure (word1 &&& m1)
    let highSh ← pure (high <<< k0)
    pure (low ^^^ highSh)

theorem realizes_readLocStateGen :
    Realizes .exact readLocStateGenProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      ReadLocStatePre
      (fun _ _ => 0) := by
  unfold readLocStateGenProg
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  realize [realizes_locStateOffset]
  all_goals (
    rcases d with ⟨⟨⟨base, offLoc⟩, totalLoc, w_in⟩, b, loc⟩
    dsimp only [ReadLocStatePre] at h
    obtain ⟨M, hw_in, hw3, h2T, hb_lt, hloc_lt, hfit_seg⟩ := h
    subst w_in
    have hw : 0 < w := by omega
    have hidx : b * totalLoc + loc < M * totalLoc := mul_add_lt_mul_bound hb_lt hloc_lt
    have hw_off_lt := wordOffset_add_one_lt_packedWords (k := 2) hw hidx
    have hb_off_lt : bitOffset 2 w (b * totalLoc + loc) < w := bitOffset_lt hw
    obtain ⟨hof_st, hof_res, _, _⟩ := locStateOffsetProg_spec (F := 0) (totalLoc := totalLoc)
      (w := w) (b := b) (loc := loc) hw s
    dsimp only [LocStateOffsetPre] at *
    simp only [hof_st, hof_res, hcs_r] at *
    first
    | exact ⟨trivial, hw3, h2T, hloc_lt, by fits⟩
    | omega
    | fits
    | (rw [Nat.one_shiftLeft]; exact Nat.one_le_two_pow)
  )

private theorem ite_lowWidth_two (w idx : ℕ) :
    (if w - bitOffset 2 w idx < 2 then w - bitOffset 2 w idx else 2) = lowWidth 2 w idx := by
  unfold lowWidth; split_ifs <;> omega

theorem readLocStateGenProg_spec {c U V w n_max base b loc : ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hloc : loc < totalLocalCoordsWhp n_max) :
    let prog := readLocStateGenProg
      (((base, offLocState c U V w n_max), (totalLocalCoordsWhp n_max, w)), (b, loc))
    let idx := b * totalLocalCoordsWhp n_max + loc
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      readPacked (base + offLocState c U V w n_max) 2 w s.mem idx ∧
    memoryCost prog s = 2 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hw := henv.2.1
  set idx := b * totalLocalCoordsWhp n_max + loc
  have hidx : idx < numBucketsWhp n_max * totalLocalCoordsWhp n_max := mul_add_lt_mul_bound hb hloc
  have hseg_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.1
  have hlo := locStateOffsetProg_spec (F := base + largeSpaceWhp c U V w n_max)
    (totalLoc := totalLocalCoordsWhp n_max) (w := w) (b := b) (loc := loc) hw s
  suffices hspec : ExactReadSpec w (base + largeSpaceWhp c U V w n_max) s
      (readLocStateGenProg
        (((base, offLocState c U V w n_max), (totalLocalCoordsWhp n_max, w)), (b, loc)))
      (readPacked (base + offLocState c U V w n_max) 2 w s.mem idx) (0 + 2) from
    hspec.toAnd rfl rfl
  unfold readLocStateGenProg
  refine hlo.bind ?_
  simp only [pure_bind]
  have htail :
      (if w - bitOffset 2 w idx < 2 then do
        let word0 ← Memory.read (base + offLocState c U V w n_max + wordOffset 2 w idx)
        let word1 ← Memory.read (base + offLocState c U V w n_max + wordOffset 2 w idx + 1)
        pure (((word0 >>> bitOffset 2 w idx) &&& ((1 <<< (w - bitOffset 2 w idx)) - 1)) ^^^
          ((word1 &&& ((1 <<< (2 - (w - bitOffset 2 w idx))) - 1)) <<< (w - bitOffset 2 w idx)))
      else do
        let word0 ← Memory.read (base + offLocState c U V w n_max + wordOffset 2 w idx)
        let word1 ← Memory.read (base + offLocState c U V w n_max + wordOffset 2 w idx + 1)
        pure (((word0 >>> bitOffset 2 w idx) &&& ((1 <<< 2) - 1)) ^^^
          ((word1 &&& ((1 <<< (2 - 2)) - 1)) <<< 2))) =
      readPackedProg base (offLocState c U V w n_max) 2 w idx := by
    unfold readPackedProg highWidth
    simp only [Nat.one_shiftLeft, Nat.shiftRight_zero, ← ite_lowWidth_two]
    split_ifs <;> rfl
  rw [htail]
  exact ⟨clientState_readPackedProg .., clientResult_readPackedProg ..,
    memoryCost_readPackedProg .., validProg_readPacked hw hidx hseg_b⟩

/-- Precondition for `writeLocStateGenProg`
(`d = ((((base, offLoc), (totalLoc, w)), (b, loc)), val)`). -/
@[expose] def WriteLocStatePre (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (_s : Memory.State) : Prop :=
  ReadLocStatePre w d.1 _s

/-- Write `val` (`< 4`) into `offLocState` at `b * totalLoc + loc` without overflowing `w` bits
(`d = ((((base, offLoc), (totalLoc, w)), (b, loc)), val)`). -/
@[irreducible] def writeLocStateGenProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((((base_in, offLoc_in), (totalLoc, w_in)), (b, loc)), val_in) => do
    let wb_pair ← locStateOffsetProg ((totalLoc, w_in), (b, loc))
    let wOff ← pure wb_pair.1
    let bOff ← pure wb_pair.2
    let base ← pure base_in
    let offLoc ← pure offLoc_in
    let w ← pure w_in
    let val ← pure val_in
    let one_v ← pure 1
    let two_v ← pure 2
    let wb ← pure (w - bOff)
    let k0 ← if wb < two_v then pure wb else pure two_v
    let k1 ← pure (two_v - k0)
    let baseOff ← pure (base + offLoc)
    let addr0 ← pure (baseOff + wOff)
    let addr1 ← pure (addr0 + one_v)
    let m0 ← pure ((one_v <<< k0) - one_v)
    let m1 ← pure ((one_v <<< k1) - one_v)
    let word0 ← Memory.read addr0
    let old0 ← pure ((word0 >>> bOff) &&& m0)
    let val0 ← pure (val &&& m0)
    let diff0 ← pure ((old0 ^^^ val0) <<< bOff)
    Memory.write addr0 (word0 ^^^ diff0)
    let word1 ← Memory.read addr1
    let old1 ← pure (word1 &&& m1)
    let val1 ← pure ((val >>> k0) &&& m1)
    let diff1 ← pure (old1 ^^^ val1)
    Memory.write addr1 (word1 ^^^ diff1)

theorem realizes_writeLocStateGen :
    Realizes .exact writeLocStateGenProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      WriteLocStatePre
      (fun _ _ => 0) := by
  unfold writeLocStateGenProg
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  realize [realizes_locStateOffset]
  all_goals (
    rcases d with ⟨⟨⟨⟨base, offLoc⟩, totalLoc, w_in⟩, b, loc⟩, val⟩
    dsimp only [WriteLocStatePre, ReadLocStatePre] at h
    obtain ⟨M, hw_in, hw3, h2T, hb_lt, hloc_lt, hfit_seg⟩ := h
    subst w_in
    have hw : 0 < w := by omega
    have hidx : b * totalLoc + loc < M * totalLoc := mul_add_lt_mul_bound hb_lt hloc_lt
    have hw_off_lt := wordOffset_add_one_lt_packedWords (k := 2) hw hidx
    have hb_off_lt : bitOffset 2 w (b * totalLoc + loc) < w := bitOffset_lt hw
    obtain ⟨hof_st, hof_res, _, _⟩ := locStateOffsetProg_spec (F := 0) (totalLoc := totalLoc)
      (w := w) (b := b) (loc := loc) hw s
    dsimp only [LocStateOffsetPre] at *
    simp only [hof_st, hof_res, hcs_r] at *
    first
    | exact ⟨trivial, hw3, h2T, hloc_lt, by fits⟩
    | omega
    | fits
    | (rw [Nat.one_shiftLeft]; exact Nat.one_le_two_pow)
    | (rw [Function.update_of_ne (by omega)]; fits)
  )

theorem writeLocStateGenProg_spec {c U V w n_max base b loc val : ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hloc : loc < totalLocalCoordsWhp n_max) :
    let prog := writeLocStateGenProg
      ((((base, offLocState c U V w n_max), (totalLocalCoordsWhp n_max, w)), (b, loc)), val)
    let idx := b * totalLocalCoordsWhp n_max + loc
    (Memory.spec 0).clientState s prog =
      { mem := writePacked (base + offLocState c U V w n_max) 2 w s.mem idx val
        frontier := s.frontier } ∧
    memoryCost prog s = 4 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hw := henv.2.1
  have hw2 : 2 ≤ w := henv.two_le_w
  set totalLoc := totalLocalCoordsWhp n_max
  set idx := b * totalLoc + loc
  have hidx : idx < numBucketsWhp n_max * totalLoc := mul_add_lt_mul_bound hb hloc
  have hseg_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.1
  have hlo := locStateOffsetProg_spec (F := base + largeSpaceWhp c U V w n_max)
    (totalLoc := totalLoc) (w := w) (b := b) (loc := loc) hw s
  have hbody : ∀ {k : ℕ × ℕ → Memory.Prog Unit},
      k (wordOffset 2 w idx, bitOffset 2 w idx) =
        writePackedProg base (offLocState c U V w n_max) 2 w idx val →
      (Memory.spec 0).clientState s (locStateOffsetProg ((totalLoc, w), (b, loc)) >>= k) =
        { mem := writePacked (base + offLocState c U V w n_max) 2 w s.mem idx val
          frontier := s.frontier } ∧
      memoryCost (locStateOffsetProg ((totalLoc, w), (b, loc)) >>= k) s = 4 ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s
        (locStateOffsetProg ((totalLoc, w), (b, loc)) >>= k) := by
    intro k hk
    obtain ⟨hst, _, hmc, hvp⟩ := hlo.bind_eq k
    rw [hst, hmc, Nat.zero_add, hk]
    exact ⟨clientState_writePackedProg .., memoryCost_writePackedProg ..,
      hvp (hk ▸ validProg_writePacked hw hw2 hidx hseg_b)⟩
  dsimp only
  unfold writeLocStateGenProg
  refine hbody ?_
  simp only [pure_bind]
  unfold writePackedProg highWidth
  simp only [Nat.one_shiftLeft, Nat.shiftRight_zero, Nat.shiftLeft_zero, ← ite_lowWidth_two]
  split_ifs <;> rfl

end LocStateHelpers


end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
