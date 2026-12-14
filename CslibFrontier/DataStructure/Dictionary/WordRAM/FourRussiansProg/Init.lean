/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Basic
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.FinCases

/-!
# Table Initialization for Precomputed Four-Russians Word-RAM Lookup Tables

This module implements and verifies `initFRTablesGenProg`, the deterministic Word-RAM subroutine
that populates `popcountTab`, `select1Tab`, and `findKickTab` in `p.allRegion` in
`O(p.powB * p.b + p.powBHalf * p.b ^ 3)` memory operations.

## Main definitions

* `initFRTablesGenProg`: three-pass Word-RAM initialization program populating `select1Tab`
  (sentinel fill followed by bit-by-bit rank scan), `popcountTab`, and `findKickTab`.
* `FRTablesInitPost`: framed postcondition bundling frontier preservation, word well-formedness,
  and `FRTablesRep p t.mem`.

## Main results

* `realizesBounded_initFRTablesGen`: frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`)
  certificate for `initFRTablesGenProg`.
* `framedTriple_initFRTablesGen`: `Memory.FramedTriple` specification proving `FRTablesInitPost`
  within `14 * (p.powB * p.b) + 11 * (p.powBHalf * p.b * p.b * p.b)` memory operations on
  `p.allRegion`.

## Implementation notes

* Initialization proceeds in three sequential bounded `iterate` loops:
  1. `fillSelectIterGenProg` fills all `p.powB * p.b` entries of `select1Tab` with the sentinel
     `p.b`.
  2. `initPopSelIterGenProg` sweeps `(x, bit)` in `p.powB * p.b` steps, recording each set bit
     into `select1Tab` at its running `rank1` and writing the completed `popcountEntry` at the end
     of each `p.b`-step block.
  3. `initFindKickIterGenProg` sweeps `(word, bS, thr, r)` in `p.powBHalf * p.b ^ 3` steps,
     querying the freshly built `select1Tab` via `probeFindKickStepProg` and recording the least
     matching `r` into `findKickTab`.
* Each pass carries a `Prop`-valued loop invariant (`FillSelectInv`, `PopSelInv`, `FindKickInv`)
  and postcondition structure (`FillSelectPost`, `PopSelPost`, `FindKickPost`) so phase handoffs
  use named fields rather than positional conjunction projections.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Shared Loop Arithmetic and Encoding Helpers -/

section Helpers

private theorem FRTablesParams.Valid.base_lt_frontier {p : FRTablesParams} {frontier : ℕ}
    (hv : p.Valid frontier) : p.base < frontier := by
  have hpop := hv.pop_in_bounds
  have h2 : 2 ≤ packedWords p.powB p.b p.w := by
    unfold packedWords
    exact Nat.le_add_left _ _
  omega

private theorem FRTablesParams.Valid.powBHalf_le_powB {p : FRTablesParams} {frontier : ℕ}
    (hv : p.Valid frontier) : p.powBHalf ≤ p.powB := by
  rw [hv.powBHalf_eq, hv.powB_eq]
  exact Nat.pow_le_pow_right two_pos (by omega)

private theorem FRTablesParams.Valid.disjoint_pop_kick {p : FRTablesParams} {frontier : ℕ}
    (hv : p.Valid frontier) : Disjoint p.popRegion p.kickRegion :=
  Set.disjoint_left.mpr fun _ haP haK => by
    simp only [FRTablesParams.popRegion, FRTablesParams.kickRegion, Set.mem_Ico] at haP haK
    rcases hv.disj_pop_kick with hd | hd <;> omega

private theorem FRTablesParams.Valid.disjoint_sel_kick {p : FRTablesParams} {frontier : ℕ}
    (hv : p.Valid frontier) : Disjoint p.selRegion p.kickRegion :=
  Set.disjoint_left.mpr fun _ haS haK => by
    simp only [FRTablesParams.selRegion, FRTablesParams.kickRegion, Set.mem_Ico] at haS haK
    rcases hv.disj_sel_kick with hd | hd <;> omega

private theorem mod_succ_of_mod_succ_eq {k b : ℕ} (hm : k % b + 1 = b) :
    (k + 1) % b = 0 := by
  rw [← Nat.mod_add_mod, hm, Nat.mod_self]

private theorem div_succ_of_mod_succ_eq {k b : ℕ} (hm : k % b + 1 = b) :
    (k + 1) / b = k / b + 1 := by
  have hdvd : b ∣ k + 1 := Nat.dvd_iff_mod_eq_zero.mpr (mod_succ_of_mod_succ_eq hm)
  simp [Nat.succ_div, hdvd]

private theorem mod_succ_of_mod_succ_ne {k b : ℕ} (hb : 0 < b) (hm : k % b + 1 ≠ b) :
    (k + 1) % b = k % b + 1 := by
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (Nat.mod_lt k hb) hm)]

private theorem div_succ_of_mod_succ_ne {k b : ℕ} (hb : 0 < b) (hm : k % b + 1 ≠ b) :
    (k + 1) / b = k / b := by
  have hmod_ne : (k + 1) % b ≠ 0 := by
    rw [mod_succ_of_mod_succ_ne hb hm]
    omega
  have hndvd : ¬ b ∣ k + 1 := mt Nat.dvd_iff_mod_eq_zero.mp hmod_ne
  simp [Nat.succ_div, hndvd]

private theorem appendWords_pair_snd {δ : Type} {k : ℕ} (e : δ ↪ (Fin k → ℕ)) (x : δ) (a b : ℕ)
    (j : Fin 2) :
    appendWords e (WordEncoding.encode (α := ℕ × ℕ)) (x, a, b) (Fin.natAdd k j) =
      if j = 0 then a else b := by
  simp only [appendWords, Function.Embedding.trans_apply, Fin.appendEquiv_apply,
    Function.Embedding.coeFn_mk, Fin.append_right]
  fin_cases j <;> rfl

private theorem fits_pair_snd {δ : Type} {k : ℕ} (e : δ ↪ (Fin k → ℕ)) {x : δ} {a b w : ℕ}
    (hwords : ∀ i, Fits w (appendWords e (WordEncoding.encode (α := ℕ × ℕ)) (x, a, b) i)) :
    Fits w b := by
  have h := hwords (Fin.natAdd k 1)
  rw [appendWords_pair_snd] at h
  simpa using h

end Helpers

/-! ## Section 2: Pass 1 — Sentinel Fill of `select1Tab` -/

section FillSelect

private def fillSelectStepGenProg : FRTablesParams × ℕ → Memory.Prog ℕ
  | (p, stepIdx) => do
    let _ ← Memory.read p.base
    let limit ← pure (p.powB * p.b)
    if stepIdx < limit then
      writePackedGenProg ((((p.base, p.offSel), (p.b, p.w)), stepIdx), p.b)
      pure (stepIdx + 1)
    else
      pure stepIdx

private theorem one_le_memoryCost_fillSelectStep (d : FRTablesParams × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (fillSelectStepGenProg d) s := by
  rcases d with ⟨p, stepIdx⟩
  exact one_le_memoryCost_liftBind _ _ s

private theorem realizesBounded_fillSelectStep :
    RealizesBounded .exact fillSelectStepGenProg
      (appendWords frTablesParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, _) s => p.w = w ∧ p.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen]
  all_goals (
    rcases d with ⟨p, step⟩
    dsimp only at *
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    have := hv.w_pos
    have := hv.b_le_w
    have := hv.base_lt_frontier
    have := hv.powB_mul_b_lt
    have := hv.four_b_lt_w)
  all_goals first
    | fits
    | exact ⟨p.powB * p.b, rfl, hv.w_pos, hv.b_le_w, by assumption, by fits [hv.sel_in_bounds]⟩

private def fillSelectIterGenProg : (FRTablesParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((p, st), fuel) => iterate fillSelectStepGenProg p fuel st

private theorem realizesBounded_fillSelectIter :
    RealizesBounded .exact fillSelectIterGenProg
      (appendWords (appendWords frTablesParamsWords wordWords) wordWords)
      (WordEncoding.encode (α := ℕ))
      (fun w ((p, st), fuel) s => iterationSafe fillSelectStepGenProg
        (fun w' (p', _) s' => p'.w = w' ∧ p'.Valid s'.frontier) w p fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ frTablesParamsWords (WordEncoding.encode (α := ℕ))
    realizesBounded_fillSelectStep one_le_memoryCost_fillSelectStep

private structure FillSelectInv (p : FRTablesParams) (s₀ : Memory.State) (k step : ℕ)
    (t : Memory.State) : Prop where
  step_eq : step = k
  frontier_eq : t.frontier = s₀.frontier
  wellFormed : Memory.WellFormed p.w t
  sel_done : ∀ i < k, readPacked (p.base + p.offSel) p.b p.w t.mem i = p.b

private structure FillSelectPost (p : FRTablesParams) (s₀ t : Memory.State) : Prop where
  frontier_eq : t.frontier = s₀.frontier
  wellFormed : Memory.WellFormed p.w t
  sel_eq_b : ∀ i < p.powB * p.b, readPacked (p.base + p.offSel) p.b p.w t.mem i = p.b

private theorem fillSelect_framedTriple (p : FRTablesParams) (s₀ : Memory.State)
    (hwf : Memory.WellFormed p.w s₀) (hv : p.Valid s₀.frontier) :
    iterationSafe fillSelectStepGenProg
        (fun w' (p', _) s' => p'.w = w' ∧ p'.Valid s'.frontier) p.w p (p.powB * p.b) 0 s₀ ∧
      Memory.FramedTriple p.w s₀ (fillSelectIterGenProg ((p, 0), p.powB * p.b))
        (5 * (p.powB * p.b)) p.selRegion (fun _ t => FillSelectPost p s₀ t) := by
  refine Memory.FramedTriple.iterate (FillSelectInv p s₀)
    ⟨rfl, rfl, hwf, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk step t hinv _ => ?_)
    fun _ _ hinv _ => ⟨hinv.frontier_eq, hinv.wellFormed, hinv.sel_done⟩
  rcases hinv with ⟨hstep, htfr, htwf, hdone⟩
  subst step
  have hwr := framedTriple_writePackedGen (S := p.selRegion) (idx := k) (val := p.b) hv.w_pos
    hv.b_le_w hk htwf (htfr ▸ hv.sel_in_bounds) Set.Subset.rfl
  have hbase_lt := hv.base_lt_frontier
  have h2bw := hv.two_pow_b_lt_two_pow_w
  refine ⟨⟨rfl, htfr ▸ hv⟩, ?_⟩
  unfold fillSelectStepGenProg
  framed_triple [htfr, h2bw]
  refine ⟨rfl, htfr, ⟨htwf.frontier_fits, fun a =>
    writePacked_lt_two_pow hv.b_le_w htwf.mem_fits k p.b a⟩, fun i hi => ?_⟩
  rcases eq_or_ne i k with rfl | hne
  · exact readPacked_writePacked_self (p.base + p.offSel) p.b p.w t.mem i
      (@Nat.lt_two_pow_self p.b)
  · rw [readPacked_writePacked_of_ne hv.w_pos t.mem hne p.b]
    exact hdone i (by omega)

end FillSelect

/-! ## Section 3: Pass 2 — Joint `popcountTab` and `select1Tab` Construction -/

section InitPopSel

private def initPopSelStepGenProg : FRTablesParams × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (p, (stepIdx, cntAcc)) => do
    let _ ← Memory.read p.base
    let limit ← pure (p.powB * p.b)
    if stepIdx < limit then
      let x ← pure (stepIdx / p.b)
      let bit ← pure (stepIdx % p.b)
      let cnt₀ ← pure (if bit = 0 then 0 else cntAcc)
      let isSet ← pure ((x >>> bit) &&& 1)
      let cnt₁ ←
        if isSet = 1 then
          if cnt₀ < p.b then do
            let idx ← pure (x * p.b + cnt₀)
            writePackedGenProg ((((p.base, p.offSel), (p.b, p.w)), idx), bit)
            pure (cnt₀ + 1)
          else pure cnt₀
        else pure cnt₀
      if bit + 1 = p.b then
        writePackedGenProg ((((p.base, p.offPop), (p.b, p.w)), x), cnt₁)
        pure (stepIdx + 1, cnt₁)
      else
        pure (stepIdx + 1, cnt₁)
    else
      pure (stepIdx, cntAcc)

private theorem one_le_memoryCost_initPopSelStep (d : FRTablesParams × (ℕ × ℕ))
    (s : Memory.State) :
    1 ≤ memoryCost (initPopSelStepGenProg d) s := by
  rcases d with ⟨p, stepIdx, cntAcc⟩
  exact one_le_memoryCost_liftBind _ _ s

private theorem realizesBounded_initPopSelStep :
    RealizesBounded .exact initPopSelStepGenProg
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (p, _) s => p.w = w ∧ p.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen]
  all_goals (
    rcases d with ⟨p, step, cntAcc⟩
    dsimp only at *
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    have hcnt_w : Fits p.w cntAcc := fits_pair_snd frTablesParamsWords hwords
    have hdiv_le : step / p.b * p.b ≤ step := Nat.div_mul_le_self step p.b
    have := hv.b_pos
    have := hv.w_pos
    have := hv.b_le_w
    have := hv.base_lt_frontier
    have := hv.powB_mul_b_lt
    have := hv.four_b_lt_w)
  all_goals first
    | fits
    | omega
    | (have hlim : step < p.powB * p.b := by assumption
       have hx : step / p.b < p.powB := by stride_omega
       have hc : (if step % p.b = 0 then 0 else cntAcc) < p.b := by assumption
       exact (p.selIdx_lt hx hc).trans hv.powB_mul_b_lt)
    | (have hlim : step < p.powB * p.b := by assumption
       have hx : step / p.b < p.powB := by stride_omega
       have hc : (if step % p.b = 0 then 0 else cntAcc) < p.b := by assumption
       exact ⟨p.powB * p.b, rfl, hv.w_pos, hv.b_le_w, p.selIdx_lt hx hc,
         by fits [hv.sel_in_bounds]⟩)
    | (have hlim : step < p.powB * p.b := by assumption
       have hx : step / p.b < p.powB := by stride_omega
       exact ⟨p.powB, rfl, hv.w_pos, hv.b_le_w, hx, by fits [hv.pop_in_bounds]⟩)

private def initPopSelIterGenProg : (FRTablesParams × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((p, st), fuel) => iterate initPopSelStepGenProg p fuel st

private theorem realizesBounded_initPopSelIter :
    RealizesBounded .exact initPopSelIterGenProg
      (appendWords (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
        wordWords)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((p, st), fuel) s => iterationSafe initPopSelStepGenProg
        (fun w' (p', _) s' => p'.w = w' ∧ p'.Valid s'.frontier) w p fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ))
    realizesBounded_initPopSelStep one_le_memoryCost_initPopSelStep

private def seenBits (b x k : ℕ) : ℕ :=
  if x * b < k then min (k - x * b) b else 0

private theorem seenBits_le (b x k : ℕ) : seenBits b x k ≤ b := by
  unfold seenBits
  split_ifs <;> omega

private def seenBitsFin (b x k : ℕ) : Fin (b + 1) :=
  ⟨seenBits b x k, Nat.lt_succ_of_le (seenBits_le b x k)⟩

private theorem seenBits_zero (b x : ℕ) : seenBits b x 0 = 0 := by
  simp [seenBits]

private theorem seenBits_full {b x k : ℕ} (hk : x * b + b ≤ k) : seenBits b x k = b := by
  unfold seenBits
  split_ifs with h
  · omega
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rfl
    · omega

private theorem seenBits_succ_self {b k : ℕ} (hb : 0 < b) :
    seenBits b (k / b) k = k % b ∧ seenBits b (k / b) (k + 1) = k % b + 1 := by
  unfold seenBits
  refine ⟨?_, ?_⟩ <;> split_ifs <;> stride_omega [Nat.mul_comm (k / b) b]

private theorem seenBits_succ_ne {b k x : ℕ} (hb : 0 < b) (hne : x ≠ k / b) :
    seenBits b x (k + 1) = seenBits b x k := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : x * b + b ≤ k := by stride_omega
    rw [seenBits_full h1, seenBits_full (by omega)]
  · have h2 : k + 1 ≤ x * b := by stride_omega
    unfold seenBits
    split_ifs <;> omega

private theorem seenBitsFin_succ_ne {b k x : ℕ} (hb : 0 < b) (hne : x ≠ k / b) :
    seenBitsFin b x (k + 1) = seenBitsFin b x k :=
  Fin.ext (seenBits_succ_ne hb hne)

private theorem sel_preserved_by_pop {p : FRTablesParams} {frontier x0 val : ℕ}
    (hv : p.Valid frontier) (hx0 : x0 < p.powB) (mem : ℕ → ℕ) {idx : ℕ}
    (hidx : idx < p.powB * p.b) :
    readPacked (p.base + p.offSel) p.b p.w
        (writePacked (p.base + p.offPop) p.b p.w mem x0 val) idx =
      readPacked (p.base + p.offSel) p.b p.w mem idx :=
  readPacked_writePacked_disjoint hv.w_pos hidx hx0 hv.disj_pop_sel.symm

private theorem pop_preserved_by_sel {p : FRTablesParams} {frontier idx val : ℕ}
    (hv : p.Valid frontier) (hidx : idx < p.powB * p.b) (mem : ℕ → ℕ) {x : ℕ}
    (hx : x < p.powB) :
    readPacked (p.base + p.offPop) p.b p.w
        (writePacked (p.base + p.offSel) p.b p.w mem idx val) x =
      readPacked (p.base + p.offPop) p.b p.w mem x :=
  readPacked_writePacked_disjoint hv.w_pos hx hidx hv.disj_pop_sel

/-- Pure `rank1` count accumulated for `k / b` before inspecting bit `k % b`. -/
private def popSelCnt0 (b k : ℕ) (hb : 0 < b) : ℕ :=
  FourRussians.rank1 b ⟨(k / b) % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
    ⟨k % b, (Nat.mod_lt _ hb).trans (Nat.lt_succ_self b)⟩

/-- Pure `rank1` count accumulated for `k / b` after inspecting bit `k % b`. -/
private def popSelCnt1 (b k : ℕ) (hb : 0 < b) : ℕ :=
  popSelCnt0 b k hb + if (k / b).testBit (k % b) then 1 else 0

private theorem popSelCnt0_eq_rank1 {b k : ℕ} (hb : 0 < b) (hx0 : k / b < 2 ^ b) :
    popSelCnt0 b k hb =
      FourRussians.rank1 b ⟨k / b, hx0⟩
        ⟨k % b, (Nat.mod_lt k hb).trans (Nat.lt_succ_self b)⟩ := by
  unfold popSelCnt0
  have hfin : (⟨(k / b) % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ : Fin (2 ^ b)) =
      ⟨k / b, hx0⟩ := Fin.ext (Nat.mod_eq_of_lt hx0)
  rw [hfin]

private theorem popSelCnt0_lt {b k : ℕ} (hb : 0 < b) (hx0 : k / b < 2 ^ b) :
    popSelCnt0 b k hb < b :=
  (popSelCnt0_eq_rank1 hb hx0 ▸ FourRussians.rank1_le b ⟨k / b, hx0⟩ _).trans_lt (Nat.mod_lt k hb)

private theorem popSelCnt1_eq_rank1 {b k : ℕ} (hb : 0 < b) (hx0 : k / b < 2 ^ b) :
    popSelCnt1 b k hb =
      FourRussians.rank1 b ⟨k / b, hx0⟩ ⟨k % b + 1, Nat.succ_lt_succ (Nat.mod_lt k hb)⟩ := by
  unfold popSelCnt1
  rw [popSelCnt0_eq_rank1 hb hx0,
    ← FourRussians.rank1_succ_of_testBit b ⟨k / b, hx0⟩ (Nat.mod_lt k hb)]

/-- Intermediate memory after the conditional `select1Tab` write at step `k`. -/
private def popSelMem1 (p : FRTablesParams) (hb : 0 < p.b) (k : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  if (k / p.b).testBit (k % p.b) then
    writePacked (p.base + p.offSel) p.b p.w mem ((k / p.b) * p.b + popSelCnt0 p.b k hb) (k % p.b)
  else mem

/-- Memory after the conditional `popcountTab` write at the end of step `k`. -/
private def popSelMem2 (p : FRTablesParams) (hb : 0 < p.b) (k : ℕ) (mem1 : ℕ → ℕ) : ℕ → ℕ :=
  if k % p.b + 1 = p.b then
    writePacked (p.base + p.offPop) p.b p.w mem1 (k / p.b) (popSelCnt1 p.b k hb)
  else mem1

private def selTableOk {s₀ : Memory.State} (p : FRTablesParams) (hv : p.Valid s₀.frontier)
    (k : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ x (hx : x < p.powB), ∀ rk < p.b,
    readPacked (p.base + p.offSel) p.b p.w mem (x * p.b + rk) =
      if rk < FourRussians.rank1 p.b ⟨x, hv.powB_eq ▸ hx⟩ (seenBitsFin p.b x k)
      then select1Entry p.b x rk else p.b

private structure PopSelInv (p : FRTablesParams) (s₀ : Memory.State) (hv : p.Valid s₀.frontier)
    (k : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop where
  step_eq : st.1 = k
  frontier_eq : t.frontier = s₀.frontier
  wellFormed : Memory.WellFormed p.w t
  cntAcc_eq : k % p.b ≠ 0 → st.2 = popSelCnt0 p.b k hv.b_pos
  pop_done : ∀ x < k / p.b, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x
  sel_ok : selTableOk p hv k t.mem

private structure PopSelPost (p : FRTablesParams) (s₀ t : Memory.State) : Prop where
  frontier_eq : t.frontier = s₀.frontier
  wellFormed : Memory.WellFormed p.w t
  pop_eq : ∀ x < p.powB, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x
  sel_eq : ∀ x < p.powB, ∀ k < p.b,
    readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + k) = select1Entry p.b x k

variable {p : FRTablesParams} {s₀ t : Memory.State}

private theorem popSelInv_mem1_step {k : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powB * p.b) (hsel : selTableOk p hv k t.mem)
    (hpop : ∀ x < k / p.b, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x) :
    (∀ x < k / p.b,
      readPacked (p.base + p.offPop) p.b p.w (popSelMem1 p hv.b_pos k t.mem) x =
        popcountEntry p.b x) ∧
      selTableOk p hv (k + 1) (popSelMem1 p hv.b_pos k t.mem) := by
  set x0 := k / p.b with hx0_def
  set bit := k % p.b with hbit_def
  have hb := hv.b_pos
  have hw := hv.w_pos
  have hx0 : x0 < p.powB := by stride_omega
  have hbit : bit < p.b := Nat.mod_lt k hb
  have hx0_pow : x0 < 2 ^ p.b := hv.powB_eq ▸ hx0
  have hcnt0_eq := popSelCnt0_eq_rank1 hb hx0_pow
  simp only [← hx0_def, ← hbit_def] at hcnt0_eq
  have hcnt0_lt := popSelCnt0_lt hb hx0_pow
  refine ⟨fun x hx => ?_, fun x hx rk hrk => ?_⟩
  · -- `popcountTab` is untouched by the `select1Tab` write because the regions are disjoint.
    unfold popSelMem1
    split_ifs
    · rw [pop_preserved_by_sel hv (p.selIdx_lt hx0 hcnt0_lt) _ (hx.trans hx0)]
      exact hpop x hx
    · exact hpop x hx
  · -- Update `selTableOk` at `(x, rk)`, splitting on whether `x = x0` is the active word.
    rcases eq_or_ne x x0 with rfl | hne
    · have hsucc := FourRussians.rank1_succ_of_testBit p.b ⟨x0, hx0_pow⟩ hbit
      have hsb0 : seenBitsFin p.b x0 k = ⟨bit, hbit.trans (Nat.lt_succ_self p.b)⟩ :=
        Fin.ext (seenBits_succ_self hb (k := k)).1
      have hsb1 : seenBitsFin p.b x0 (k + 1) = ⟨bit + 1, Nat.succ_lt_succ hbit⟩ :=
        Fin.ext (seenBits_succ_self hb (k := k)).2
      rw [hsb1, hsucc]
      by_cases htb : x0.testBit bit
      · simp only [popSelMem1, ← hx0_def, ← hbit_def, htb, ↓reduceIte]
        rcases eq_or_ne rk (popSelCnt0 p.b k hb) with rfl | hrne
        · rw [readPacked_writePacked_self _ _ _ _ _ (hbit.trans Nat.lt_two_pow_self),
            hcnt0_eq, select1Entry_rank1_of_testBit hx0_pow hbit htb]
          simp
        · have hne_idx : x0 * p.b + rk ≠ x0 * p.b + popSelCnt0 p.b k hb := fun h => hrne (by omega)
          rw [readPacked_writePacked_of_ne hw t.mem hne_idx bit, hsel x0 hx rk hrk, hsb0]
          simp only [← hcnt0_eq]
          split_ifs <;> first | rfl | omega
      · simp only [popSelMem1, ← hx0_def, ← hbit_def, ite_eq_right_iff.mpr fun h => absurd h htb]
        rw [hsel x0 hx rk hrk, hsb0]
        simp
    · rw [seenBitsFin_succ_ne hb hne]
      by_cases htb : x0.testBit bit
      · simp only [popSelMem1, ← hx0_def, ← hbit_def, htb, ↓reduceIte]
        rw [readPacked_writePacked_of_ne hw t.mem (fun h => hne (by nlinarith)) bit]
        exact hsel x hx rk hrk
      · simp only [popSelMem1, ← hx0_def, ← hbit_def, ite_eq_right_iff.mpr fun h => absurd h htb]
        exact hsel x hx rk hrk

private theorem popSelInv_sel_step {k : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powB * p.b) (hsel : selTableOk p hv k t.mem)
    (hpop : ∀ x < k / p.b, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x) :
    (∀ x < (k + 1) / p.b,
      readPacked (p.base + p.offPop) p.b p.w
          (popSelMem2 p hv.b_pos k (popSelMem1 p hv.b_pos k t.mem)) x =
        popcountEntry p.b x) ∧
      selTableOk p hv (k + 1) (popSelMem2 p hv.b_pos k (popSelMem1 p hv.b_pos k t.mem)) := by
  set x0 := k / p.b with hx0_def
  set bit := k % p.b with hbit_def
  have hb := hv.b_pos
  have hw := hv.w_pos
  have hx0 : x0 < p.powB := by stride_omega
  have hx0_pow : x0 < 2 ^ p.b := hv.powB_eq ▸ hx0
  have hbit : bit < p.b := Nat.mod_lt k hb
  obtain ⟨hpop1, hsel1⟩ := popSelInv_mem1_step hv hk hsel hpop
  refine ⟨?_, fun x hx rk hrk => ?_⟩
  · -- Either `bit + 1 = p.b` completes word `x0` in `popcountTab`, or `popcountTab` is unchanged.
    by_cases hm : k % p.b + 1 = p.b
    · rw [div_succ_of_mod_succ_eq hm]
      intro x hx
      simp only [popSelMem2, hm, ↓reduceIte, ← hx0_def]
      rcases eq_or_ne x x0 with rfl | hne
      · have hcnt1 : popSelCnt1 p.b k hb = popcountEntry p.b x0 := by
          rw [popSelCnt1_eq_rank1 hb hx0_pow]
          have hfin : (⟨x0 % 2 ^ p.b, Nat.mod_lt _ (Nat.two_pow_pos p.b)⟩ : Fin (2 ^ p.b)) =
              ⟨x0, hx0_pow⟩ := Fin.ext (Nat.mod_eq_of_lt hx0_pow)
          simp only [popcountEntry, ← FourRussians.rank1_eq_popcount, hfin]
          congr 1
          exact Fin.ext hm
        rw [hcnt1, readPacked_writePacked_self _ _ _ _ _ (popcountEntry_lt_two_pow p.b x0)]
      · rw [readPacked_writePacked_of_ne hw _ hne]
        exact hpop1 x (by omega)
    · rw [div_succ_of_mod_succ_ne hb hm]
      simp only [popSelMem2, ite_eq_right_iff.mpr fun h => absurd h hm]
      exact hpop1
  · -- Writing `popcountTab` preserves `select1Tab` by region disjointness.
    by_cases hm : k % p.b + 1 = p.b
    · simp only [popSelMem2, hm, ↓reduceIte, ← hx0_def,
        sel_preserved_by_pop hv hx0 _ (p.selIdx_lt hx hrk)]
      exact hsel1 x hx rk hrk
    · simp only [popSelMem2, ite_eq_right_iff.mpr fun h => absurd h hm]
      exact hsel1 x hx rk hrk

private theorem initPopSel_step_post {k : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powB * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hpop : ∀ x < k / p.b, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x)
    (hsel : selTableOk p hv k t.mem) :
    PopSelInv p s₀ hv (k + 1) (k + 1, popSelCnt1 p.b k hv.b_pos)
      ⟨popSelMem2 p hv.b_pos k (popSelMem1 p hv.b_pos k t.mem), t.frontier⟩ := by
  have hb := hv.b_pos
  have hbw := hv.b_le_w
  have hwf1 : ∀ a, popSelMem1 p hb k t.mem a < 2 ^ p.w := fun a => by
    unfold popSelMem1
    split_ifs
    · exact writePacked_lt_two_pow hbw htwf.mem_fits _ _ a
    · exact htwf.mem_fits a
  have hwf2 : Memory.WellFormed p.w ⟨popSelMem2 p hb k (popSelMem1 p hb k t.mem), t.frontier⟩ :=
    ⟨htfr ▸ htwf.frontier_fits, fun a => by
      unfold popSelMem2
      split_ifs
      · exact writePacked_lt_two_pow hbw hwf1 _ _ a
      · exact hwf1 a⟩
  obtain ⟨hpop_next, hsel_next⟩ := popSelInv_sel_step hv hk hsel hpop
  refine ⟨rfl, htfr, hwf2, fun hm => ?_, hpop_next, hsel_next⟩
  by_cases hmod : k % p.b + 1 = p.b
  · exact absurd (mod_succ_of_mod_succ_eq hmod) hm
  · have hmod_eq := mod_succ_of_mod_succ_ne hb hmod
    have hdiv_eq := div_succ_of_mod_succ_ne hb hmod
    have hx0_pow : k / p.b < 2 ^ p.b := hv.powB_eq ▸ by stride_omega
    have hx1_pow : (k + 1) / p.b < 2 ^ p.b := hdiv_eq ▸ hx0_pow
    rw [popSelCnt1_eq_rank1 hb hx0_pow, popSelCnt0_eq_rank1 hb hx1_pow]
    exact congrArg₂ (FourRussians.rank1 p.b) (Fin.ext hdiv_eq.symm) (Fin.ext hmod_eq.symm)

private theorem initPopSel_afterCnt_ft {k cnt1 : ℕ} {mem1 : ℕ → ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powB * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hpop : ∀ x < k / p.b, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x)
    (hsel : selTableOk p hv k t.mem)
    (hcnt1 : cnt1 = popSelCnt1 p.b k hv.b_pos)
    (hmem1 : mem1 = popSelMem1 p hv.b_pos k t.mem) :
    Memory.FramedTriple p.w ⟨mem1, t.frontier⟩
      (if k % p.b + 1 = p.b then
        writePackedGenProg ((((p.base, p.offPop), (p.b, p.w)), k / p.b), cnt1) >>=
          fun _ => pure (k + 1, cnt1)
       else pure (k + 1, cnt1))
      4 (p.popRegion ∪ p.selRegion) (PopSelInv p s₀ hv (k + 1)) := by
  subst cnt1
  have hx0 : k / p.b < p.powB := by stride_omega
  have hpost := initPopSel_step_post hv hk htfr htwf hpop hsel
  by_cases hbm : k % p.b + 1 = p.b
  · simp only [hbm, ↓reduceIte]
    have hwf1 : Memory.WellFormed p.w ⟨mem1, t.frontier⟩ := ⟨htwf.frontier_fits, fun a => by
      rw [hmem1]
      unfold popSelMem1
      split_ifs
      · exact writePacked_lt_two_pow hv.b_le_w htwf.mem_fits _ _ a
      · exact htwf.mem_fits a⟩
    have h2 := framedTriple_writePackedGen (S := p.popRegion ∪ p.selRegion) hv.w_pos hv.b_le_w
      hx0 hwf1 (htfr ▸ hv.pop_in_bounds) Set.subset_union_left (val := popSelCnt1 p.b k hv.b_pos)
    refine Memory.FramedTriple.call_eq h2 Set.Subset.rfl (c₂ := 0) ?_
    framed_triple
    simpa [popSelMem2, hmem1, hbm] using hpost
  · simp only [ite_eq_right_iff.mpr fun h => absurd h hbm]
    have hpure : Memory.FramedTriple p.w ⟨mem1, t.frontier⟩
        (pure (k + 1, popSelCnt1 p.b k hv.b_pos))
        0 (p.popRegion ∪ p.selRegion) (PopSelInv p s₀ hv (k + 1)) := by
      framed_triple
      simpa [popSelMem2, hmem1, hbm] using hpost
    exact hpure.mono (Nat.zero_le 4) fun _ _ => id

private theorem initPopSel_step_iter_ft
    (hv : p.Valid s₀.frontier) {k : ℕ} (hk : k < p.powB * p.b) {st : ℕ × ℕ}
    (hinv : PopSelInv p s₀ hv k st t) :
    (p.w = p.w ∧ p.Valid t.frontier) ∧
      Memory.FramedTriple p.w t (initPopSelStepGenProg (p, st)) 9 (p.popRegion ∪ p.selRegion)
        (PopSelInv p s₀ hv (k + 1)) := by
  have hb := hv.b_pos
  rcases hinv with ⟨hst, htfr, htwf, hacc, hpop, hsel'⟩
  rcases st with ⟨s1, acc⟩
  dsimp only at hst hacc
  subst s1
  set x0 := k / p.b
  set bit := k % p.b
  have hx0 : x0 < p.powB := by stride_omega
  have hcnt0_eq : (if bit = 0 then 0 else acc) = popSelCnt0 p.b k hb := by
    split_ifs with h0
    · have h0' : k % p.b = 0 := h0
      simp [popSelCnt0, h0', FourRussians.rank1]
    · exact hacc h0
  have hc : popSelCnt0 p.b k hb < p.b := popSelCnt0_lt hb (hv.powB_eq ▸ hx0)
  -- Step through the leading guard read and pure bindings, then branch on bit `x0[bit]`.
  refine ⟨⟨rfl, htfr ▸ hv⟩, ?_⟩
  unfold initPopSelStepGenProg
  have hbase_lt : p.base < t.frontier := htfr ▸ hv.base_lt_frontier
  have hrd : Memory.FramedTriple p.w t (Memory.read p.base) 1 (p.popRegion ∪ p.selRegion)
      fun r t' => r = t.mem p.base ∧ t' = t := by
    framed_triple
  refine Memory.FramedTriple.call_eq hrd Set.Subset.rfl (c₂ := 8) ?_
  simp only [pure_bind, hk, ↓reduceIte]
  rw [hcnt0_eq]
  by_cases htb : (k / p.b).testBit (k % p.b)
  · simp only [Nat.shiftRight_and_one, htb, Bool.toNat_true, ↓reduceIte, hc]
    have h1 := framedTriple_writePackedGen (S := p.popRegion ∪ p.selRegion) hv.w_pos hv.b_le_w
      (p.selIdx_lt hx0 hc) htwf (htfr ▸ hv.sel_in_bounds) Set.subset_union_right (val := bit)
    refine Memory.FramedTriple.call_eq h1 Set.Subset.rfl (c₂ := 4) ?_
    exact initPopSel_afterCnt_ft hv hk htfr htwf hpop hsel'
      (by simp [popSelCnt1, htb]) (by simp [popSelMem1, x0, bit, htb])
  · have hbf : (k / p.b).testBit (k % p.b) = false := Bool.eq_false_iff.mpr htb
    simp only [Nat.shiftRight_and_one, hbf, Bool.toNat_false, ↓reduceIte, zero_ne_one]
    exact (initPopSel_afterCnt_ft hv hk htfr htwf hpop hsel'
      (cnt1 := popSelCnt0 p.b k hb) (mem1 := t.mem)
      (by simp [popSelCnt1, hbf]) (by simp [popSelMem1, hbf])).mono (by decide) fun _ _ => id

private theorem initPopSel_framedTriple (p : FRTablesParams) (s₀ : Memory.State)
    (hwf : Memory.WellFormed p.w s₀) (hv : p.Valid s₀.frontier)
    (hsel : ∀ i < p.powB * p.b, readPacked (p.base + p.offSel) p.b p.w s₀.mem i = p.b) :
    iterationSafe initPopSelStepGenProg
        (fun w' (p', _) s' => p'.w = w' ∧ p'.Valid s'.frontier) p.w p (p.powB * p.b) (0, 0) s₀ ∧
      Memory.FramedTriple p.w s₀ (initPopSelIterGenProg ((p, (0, 0)), p.powB * p.b))
        (9 * (p.powB * p.b)) (p.popRegion ∪ p.selRegion) (fun _ t => PopSelPost p s₀ t) := by
  refine Memory.FramedTriple.iterate (PopSelInv p s₀ hv)
    ⟨rfl, rfl, hwf, fun h => absurd (Nat.zero_mod _) h, fun _ h => by simp at h,
      fun x hx rk hrk => by
        simpa [seenBitsFin, seenBits_zero, FourRussians.rank1] using
          hsel _ (p.selIdx_lt hx hrk)⟩
    (fun _ hk _ _ hinv _ => initPopSel_step_iter_ft hv hk hinv)
    fun _ _ hinv _ => ?_
  rcases hinv with ⟨_, htfr, htwf, _, hpop, hsel'⟩
  rw [Nat.mul_div_cancel _ hv.b_pos] at hpop
  refine ⟨htfr, htwf, hpop, fun x hx k hk => ?_⟩
  have hfull : seenBitsFin p.b x (p.powB * p.b) = ⟨p.b, Nat.lt_succ_self _⟩ :=
    Fin.ext (seenBits_full (by stride_omega))
  have hrk_eq : FourRussians.rank1 p.b ⟨x, hv.powB_eq ▸ hx⟩ (seenBitsFin p.b x (p.powB * p.b)) =
      popcountEntry p.b x := by
    rw [hfull, FourRussians.rank1_eq_popcount]
    simp [popcountEntry, Nat.mod_eq_of_lt (hv.powB_eq ▸ hx)]
  rw [hsel' x hx k hk, hrk_eq]
  split_ifs with hlt
  · rfl
  · exact (select1Entry_eq_of_ge_popcount (not_lt.mp hlt)).symm

end InitPopSel

/-! ## Section 4: Pass 3 — `findKickTab` Construction -/

section InitFindKick

private def probeFindKickStepProg : ((FRTablesParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((p, word), (bS, thr)), r) => do
    let pLast ← readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), word * p.b + (bS - 1))
    let pPrev ←
      if r = 0 then pure 0
      else do
        let v ← readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), word * p.b + (r - 1))
        pure (v + 1)
    let pCur ← readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), word * p.b + r)
    if r ≤ pPrev then
      if pPrev ≤ pCur then
        if pCur ≤ p.b then
          let startNib := pPrev - r
          let nibCnt := pCur - r - startNib
          let dataWord := word >>> (pLast + 1)
          let entry := (dataWord >>> (4 * startNib)) &&& ((1 <<< (4 * nibCnt)) - 1)
          if thr ≤ entry then pure 1 else pure 0
        else pure 0
      else pure 0
    else pure 0

private structure ProbeStepBounds (p : FRTablesParams) (word bS r : ℕ) : Prop where
  last_lt : word * p.b + (bS - 1) < p.powB * p.b
  prev_lt : word * p.b + (r - 1) < p.powB * p.b
  cur_lt : word * p.b + r < p.powB * p.b

private theorem probe_step_bounds {p : FRTablesParams} {word bS r frontier : ℕ}
    (hv : p.Valid frontier) (hw : word < p.powBHalf) (hbS : bS < p.b) (hr : r < bS) :
    ProbeStepBounds p word bS r := by
  have h1 : ∀ k < p.b, word * p.b + k < p.powB * p.b := fun k hk =>
    p.selIdx_lt (hw.trans_le hv.powBHalf_le_powB) hk
  exact ⟨h1 _ (by omega), h1 _ (by omega), h1 _ (hr.trans hbS)⟩

private theorem probe_read_sel_spec {p : FRTablesParams} {s : Memory.State} {idx : ℕ}
    (hv : p.Valid s.frontier) (hidx : idx < p.powB * p.b) :
    (Memory.spec 0).clientState s (readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), idx)) = s ∧
      (Memory.spec 0).clientResult s
        (readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), idx)) < 2 ^ p.b := by
  have hft := framedTriple_readPackedGen hv.w_pos hidx hv.sel_in_bounds
  refine ⟨?_, ?_⟩
  · rw [← clientState_width p.w]
    exact hft.post.2
  · rw [← clientResult_width p.w, hft.post.1]
    exact readPacked_lt _ _ _ _ _

private theorem realizesBounded_probeFindKickStep :
    RealizesBounded .exact probeFindKickStepProg
      (appendWords (appendWords (appendWords frTablesParamsWords wordWords)
        (WordEncoding.encode (α := ℕ × ℕ))) wordWords)
      (WordEncoding.encode (α := ℕ))
      (fun w (((p, word), (bS, _)), r) s => p.w = w ∧ p.Valid s.frontier ∧
        word < p.powBHalf ∧ bS < p.b ∧ 0 < bS ∧ r < bS)
      (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  all_goals (
    rcases d with ⟨⟨⟨p, word⟩, ⟨bS, thr⟩⟩, r⟩
    dsimp only at *
    obtain ⟨hwEq, hv, hwd, hbS, hbS0, hr⟩ := h
    subst hwEq
    have h4b := hv.four_b_lt_w
    have := hv.b_pos
    have := hv.w_pos
    have := hv.b_le_w
    have := hv.powB_mul_b_lt
    obtain ⟨hLast, hPrev, hCur⟩ := probe_step_bounds hv hwd hbS hr
    have hsel_fit : Fits p.w (p.base + p.offSel + packedWords (p.powB * p.b) p.b p.w) := by
      fits [hv.sel_in_bounds])
  all_goals try first
    | exact ⟨p.powB * p.b, rfl, hv.w_pos, hv.b_le_w, hLast, hsel_fit⟩
    | exact ⟨p.powB * p.b, rfl, hv.w_pos, hv.b_le_w, hPrev, hsel_fit⟩
    | exact ⟨p.powB * p.b, rfl, hv.w_pos, hv.b_le_w, hCur, hsel_fit⟩
  all_goals (
    obtain ⟨hst0, hr0⟩ := probe_read_sel_spec hv hLast
    obtain ⟨hst1, hr1⟩ := probe_read_sel_spec hv hPrev
    obtain ⟨_, hr2⟩ := probe_read_sel_spec hv hCur
    have hpb_lt := hv.two_pow_b_lt_two_pow_w
    simp only [hst0, hst1] at *)
  all_goals first
    | fits
    | omega
    | (rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.one_le_two_pow)
    | (rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))

private def initFindKickStepGenProg : FRTablesParams × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (p, (stepIdx, found)) => do
    let _ ← Memory.read p.base
    let limit ← pure (p.powBHalf * p.b * p.b * p.b)
    if stepIdx < limit then
      let r ← pure (stepIdx % p.b)
      let q0 ← pure (stepIdx / p.b)
      let thr ← pure (q0 % p.b)
      let q1 ← pure (q0 / p.b)
      let bS ← pure (q1 % p.b)
      let word ← pure (q1 / p.b)
      let cur ← pure (if r = 0 then p.b else found)
      let nxt ←
        if r < bS then
          if cur = p.b then do
            let ok ← probeFindKickStepProg (((p, word), (bS, thr)), r)
            if ok = 1 then pure r else pure cur
          else pure cur
        else pure cur
      if r + 1 = p.b then
        writePackedGenProg ((((p.base, p.offKick), (p.b, p.w)), q0), nxt)
        pure (stepIdx + 1, nxt)
      else
        pure (stepIdx + 1, nxt)
    else
      pure (stepIdx, found)

private theorem one_le_memoryCost_initFindKickStep (d : FRTablesParams × (ℕ × ℕ))
    (s : Memory.State) :
    1 ≤ memoryCost (initFindKickStepGenProg d) s := by
  rcases d with ⟨p, stepIdx, found⟩
  exact one_le_memoryCost_liftBind _ _ s

private structure FindKickStepBounds (p : FRTablesParams) (step : ℕ) : Prop where
  q0_lt : step / p.b < p.powBHalf * p.b * p.b
  word_lt : ((step / p.b) / p.b) / p.b < p.powBHalf
  bS_lt : ((step / p.b) / p.b) % p.b < p.b

private theorem findKick_step_bounds {p : FRTablesParams} {step frontier : ℕ}
    (hv : p.Valid frontier) (hstep : step < p.powBHalf * p.b * p.b * p.b) :
    FindKickStepBounds p step := by
  have hb := hv.two_le_b
  have hq0 : step / p.b < p.powBHalf * p.b * p.b := by stride_omega
  have hq1 : (step / p.b) / p.b < p.powBHalf * p.b := by stride_omega
  exact ⟨hq0, by stride_omega, by stride_omega⟩

private theorem realizesBounded_initFindKickStep :
    RealizesBounded .exact initFindKickStepGenProg
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (p, _) s => p.w = w ∧ p.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_probeFindKickStep, realizesBounded_writePackedGen]
  all_goals (
    rcases d with ⟨p, step, found⟩
    dsimp only at *
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    have hf_w : Fits p.w found := fits_pair_snd frTablesParamsWords hwords
    have := hv.b_pos
    have := hv.w_pos
    have := hv.b_le_w
    have := hv.base_lt_frontier
    have := hv.powBHalf_mul_cube_lt
    have := hv.four_b_lt_w
    have hpK3_w : Fits p.w (p.powBHalf * p.b * p.b) := by fits
    have hpK2_w : Fits p.w (p.powBHalf * p.b) := by fits
    have hpBh_w : Fits p.w p.powBHalf := by fits)
  all_goals first
    | fits
    | omega
    | (have hstep : step < p.powBHalf * p.b * p.b * p.b := by assumption
       have hs := findKick_step_bounds hv hstep
       exact ⟨p.powBHalf * p.b * p.b, rfl, hv.w_pos, hv.b_le_w, hs.q0_lt,
         by fits [hv.kick_in_bounds]⟩)
    | (have hstep : step < p.powBHalf * p.b * p.b * p.b := by assumption
       exact (findKick_step_bounds hv hstep).word_lt)
    | (have hstep : step < p.powBHalf * p.b * p.b * p.b := by assumption
       exact (findKick_step_bounds hv hstep).bS_lt)

private def initFindKickIterGenProg : (FRTablesParams × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((p, st), fuel) => iterate initFindKickStepGenProg p fuel st

private theorem realizesBounded_initFindKickIter :
    RealizesBounded .exact initFindKickIterGenProg
      (appendWords (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
        wordWords)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((p, st), fuel) s => iterationSafe initFindKickStepGenProg
        (fun w' (p', _) s' => p'.w = w' ∧ p'.Valid s'.frontier) w p fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ))
    realizesBounded_initFindKickStep one_le_memoryCost_initFindKickStep

private def partialFindKick (b word bS thr m : ℕ) : ℕ :=
  if bS = 0 then b
  else ((List.range (min m bS)).find? (findKickPred b word bS thr)).getD b

private theorem partialFindKick_le {b : ℕ} (word bS thr m : ℕ) (hbS : bS ≤ b) :
    partialFindKick b word bS thr m ≤ b := by
  unfold partialFindKick
  split_ifs with h0
  · exact le_rfl
  · cases hf : (List.range (min m bS)).find? (findKickPred b word bS thr) with
    | none => simp
    | some r => exact ((List.mem_range.mp (List.mem_of_find?_eq_some hf)).le.trans
        (Nat.min_le_right _ _)).trans hbS

private theorem partialFindKick_full {b : ℕ} (word bS thr : ℕ) (hbS : bS ≤ b) :
    partialFindKick b word bS thr b = findKickPure b word bS thr := by
  unfold partialFindKick findKickPure
  rw [Nat.min_eq_right hbS]

private theorem partialFindKick_step {b : ℕ} (word bS thr m : ℕ) (hbS : bS ≤ b) :
    partialFindKick b word bS thr (m + 1) =
      if m < bS ∧ partialFindKick b word bS thr m = b then
        if findKickPred b word bS thr m then m else b
      else partialFindKick b word bS thr m := by
  unfold partialFindKick
  by_cases h0 : bS = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hm : m < bS
    · rw [Nat.min_eq_left hm.le, Nat.min_eq_left hm, List.range_succ, List.find?_append]
      cases hf : (List.range m).find? (findKickPred b word bS thr) with
      | none =>
        simp only [Option.none_or, hm, true_and, Option.getD_none, ↓reduceIte, List.find?_cons]
        cases findKickPred b word bS thr m <;> simp
      | some r =>
        have hr : r < m := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hne : r ≠ b := by omega
        simp [hm, hne]
    · simp [hm, Nat.min_eq_right (not_lt.mp hm), Nat.min_eq_right (by omega : bS ≤ m + 1)]

/-- Pure partial scan value for step `k` before probing `r = k % b`. -/
private def findKickCur (b k : ℕ) : ℕ :=
  partialFindKick b (((k / b) / b) / b) (((k / b) / b) % b) ((k / b) % b) (k % b)

/-- Pure partial scan value for step `k` after probing `r = k % b`. -/
private def findKickNext (b k : ℕ) : ℕ :=
  partialFindKick b (((k / b) / b) / b) (((k / b) / b) % b) ((k / b) % b) (k % b + 1)

/-- Memory after the conditional `findKickTab` write at the end of step `k`. -/
private def findKickMem' (p : FRTablesParams) (k : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  if k % p.b + 1 = p.b then
    writePacked (p.base + p.offKick) p.b p.w mem (k / p.b) (findKickNext p.b k)
  else mem

private theorem probeFindKick_framedTriple {p : FRTablesParams} {s : Memory.State}
    {word bS thr r : ℕ} (hv : p.Valid s.frontier)
    (hsel : ∀ x < p.powB, ∀ k < p.b,
      readPacked (p.base + p.offSel) p.b p.w s.mem (x * p.b + k) = select1Entry p.b x k)
    (hwd : word < p.powBHalf) (hbS : bS < p.b) (hr : r < bS) :
    Memory.FramedTriple p.w s (probeFindKickStepProg (((p, word), (bS, thr)), r)) 6 ∅
      fun res t => t = s ∧ res = if findKickPred p.b word bS thr r then 1 else 0 := by
  have hwd_pow : word < p.powB := hwd.trans_le hv.powBHalf_le_powB
  have hrSel : ∀ k < p.b,
      Memory.FramedTriple p.w s
        (readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), word * p.b + k)) 2 ∅
        fun res t => res = select1Entry p.b word k ∧ t = s := fun k hk => by
    have hft := framedTriple_readPackedGen hv.w_pos (p.selIdx_lt hwd_pow hk) hv.sel_in_bounds
    exact hft.mono (Q' := fun res t => res = select1Entry p.b word k ∧ t = s) le_rfl
      fun _ _ ⟨hrd, ht⟩ => ⟨hrd.trans (hsel word hwd_pow k hk), ht⟩
  have hL := hrSel (bS - 1) (by omega)
  have hC := hrSel r (hr.trans hbS)
  have hshl : ∀ n, (1 <<< n) = 2 ^ n := fun n => by rw [Nat.shiftLeft_eq, one_mul]
  unfold probeFindKickStepProg
  refine Memory.FramedTriple.call_eq hL (Set.empty_subset _) (c₂ := 4) ?_
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte, pure_bind]
    refine (Memory.FramedTriple.call_eq (hr0 ▸ hC) (Set.empty_subset _) (c₂ := 0) ?_).mono
      (by decide) fun _ _ => id
    framed_triple [hshl]
    all_goals simp_all [findKickPred, extractSubChunkEntry]
  · simp only [hr0, ↓reduceIte]
    refine Memory.FramedTriple.call_eq (hrSel (r - 1) (by omega)) (Set.empty_subset _) (c₂ := 2) ?_
    simp only [pure_bind]
    refine Memory.FramedTriple.call_eq hC (Set.empty_subset _) (c₂ := 0) ?_
    framed_triple [hshl]
    all_goals simp_all [findKickPred, extractSubChunkEntry]

private structure FindKickInv (p : FRTablesParams) (s₀ : Memory.State) (k : ℕ) (st : ℕ × ℕ)
    (t : Memory.State) : Prop where
  step_eq : st.1 = k
  frontier_eq : t.frontier = s₀.frontier
  wellFormed : Memory.WellFormed p.w t
  found_eq : k % p.b ≠ 0 → st.2 = findKickCur p.b k
  kick_done : ∀ q < k / p.b,
    readPacked (p.base + p.offKick) p.b p.w t.mem q =
      findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b)

private structure FindKickPost (p : FRTablesParams) (s₀ t : Memory.State) : Prop where
  frontier_eq : t.frontier = s₀.frontier
  wellFormed : Memory.WellFormed p.w t
  kick_eq : ∀ word < p.powBHalf, ∀ bS < p.b, ∀ thr < p.b,
    readPacked (p.base + p.offKick) p.b p.w t.mem ((word * p.b + bS) * p.b + thr) =
      findKickPure p.b word bS thr

variable {p : FRTablesParams} {s₀ t : Memory.State}

private theorem initFindKick_step_post {k : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powBHalf * p.b * p.b * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hkick : ∀ q < k / p.b, readPacked (p.base + p.offKick) p.b p.w t.mem q =
      findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b)) :
    FindKickInv p s₀ (k + 1) (k + 1, findKickNext p.b k) ⟨findKickMem' p k t.mem, t.frontier⟩ := by
  have hb := hv.b_pos
  have hs := findKick_step_bounds hv hk
  have hle : findKickNext p.b k ≤ p.b := partialFindKick_le _ _ _ _ hs.bS_lt.le
  have hwf' : Memory.WellFormed p.w ⟨findKickMem' p k t.mem, t.frontier⟩ :=
    ⟨htfr ▸ htwf.frontier_fits, fun a => by
      unfold findKickMem'
      split_ifs
      · exact writePacked_lt_two_pow hv.b_le_w htwf.mem_fits _ _ a
      · exact htwf.mem_fits a⟩
  refine ⟨rfl, htfr, hwf', fun hm => ?_, fun q hq => ?_⟩
  · -- While `k + 1` stays in the same `p.b`-step scan, `findKickCur` advances to `findKickNext`.
    by_cases hfin : k % p.b + 1 = p.b
    · exact absurd (mod_succ_of_mod_succ_eq hfin) hm
    · unfold findKickCur findKickNext
      rw [mod_succ_of_mod_succ_ne hb hfin, div_succ_of_mod_succ_ne hb hfin]
  · -- When `k % p.b + 1 = p.b`, the completed entry `k / p.b` is committed to `findKickTab`.
    by_cases hfin : k % p.b + 1 = p.b
    · simp only [findKickMem', hfin, ↓reduceIte]
      rw [div_succ_of_mod_succ_eq hfin] at hq
      rcases eq_or_ne q (k / p.b) with rfl | hne
      · rw [readPacked_writePacked_self (p.base + p.offKick) p.b p.w t.mem (k / p.b)
          (hle.trans_lt Nat.lt_two_pow_self)]
        unfold findKickNext
        rw [hfin, partialFindKick_full _ _ _ hs.bS_lt.le]
      · rw [readPacked_writePacked_of_ne hv.w_pos t.mem hne]
        exact hkick q (by omega)
    · simp only [findKickMem', ite_eq_right_iff.mpr fun h => absurd h hfin]
      rw [div_succ_of_mod_succ_ne hb hfin] at hq
      exact hkick q hq

private theorem sel_preserved_in_kick
    (hv : p.Valid s₀.frontier) (htfr : t.frontier = s₀.frontier)
    (hmod : Memory.Modifies p.kickRegion s₀ t)
    (hsel : ∀ x < p.powB, ∀ k' < p.b,
      readPacked (p.base + p.offSel) p.b p.w s₀.mem (x * p.b + k') = select1Entry p.b x k') :
    ∀ x < p.powB, ∀ k' < p.b,
      readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + k') = select1Entry p.b x k' := by
  intro x hx k' hk'
  rw [← hsel x hx k' hk']
  refine readPacked_congr hv.w_pos (fun a haSel => hmod.mem_eq_of_not_mem (htfr ▸ (by
    have haS := hv.sel_in_bounds
    omega)) (Set.disjoint_left.mp hv.disjoint_sel_kick haSel)) (p.selIdx_lt hx hk')

private theorem initFindKick_done
    (hb : 0 < p.b) (hkick : ∀ q < (p.powBHalf * p.b * p.b * p.b) / p.b,
      readPacked (p.base + p.offKick) p.b p.w t.mem q =
        findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b)) :
    ∀ word < p.powBHalf, ∀ bS < p.b, ∀ thr < p.b,
      readPacked (p.base + p.offKick) p.b p.w t.mem ((word * p.b + bS) * p.b + thr) =
        findKickPure p.b word bS thr := by
  rw [Nat.mul_div_cancel _ hb] at hkick
  intro word hwd bS hbS thr hthr
  rw [hkick _ (p.kickIdx_lt hwd hbS hthr)]
  have hm1 : ∀ x y, y < p.b → (x * p.b + y) / p.b = x ∧ (x * p.b + y) % p.b = y :=
    fun x y hy => ⟨by stride_omega, by stride_omega⟩
  rw [(hm1 (word * p.b + bS) thr hthr).1, (hm1 (word * p.b + bS) thr hthr).2,
    (hm1 word bS hbS).1, (hm1 word bS hbS).2]

private theorem initFindKick_afterNxt_ft {k nxt : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powBHalf * p.b * p.b * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hkick : ∀ q < k / p.b, readPacked (p.base + p.offKick) p.b p.w t.mem q =
      findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b))
    (hnxt : nxt = findKickNext p.b k) :
    Memory.FramedTriple p.w t
      (if k % p.b + 1 = p.b then
        writePackedGenProg ((((p.base, p.offKick), (p.b, p.w)), k / p.b), nxt) >>=
          fun _ => pure (k + 1, nxt)
       else pure (k + 1, nxt))
      4 p.kickRegion (FindKickInv p s₀ (k + 1)) := by
  have hs := findKick_step_bounds hv hk
  have hpost := initFindKick_step_post hv hk htfr htwf hkick
  by_cases hbm : k % p.b + 1 = p.b
  · simp only [hbm, ↓reduceIte]
    have hwr := framedTriple_writePackedGen (S := p.kickRegion) hv.w_pos hv.b_le_w hs.q0_lt htwf
      (htfr ▸ hv.kick_in_bounds) Set.Subset.rfl (val := nxt)
    refine Memory.FramedTriple.call_eq hwr Set.Subset.rfl (c₂ := 0) ?_
    framed_triple
    simpa [findKickMem', hbm, hnxt] using hpost
  · simp only [ite_eq_right_iff.mpr fun h => absurd h hbm]
    have hpure : Memory.FramedTriple p.w t (pure (k + 1, nxt)) 0 p.kickRegion
        (FindKickInv p s₀ (k + 1)) := by
      framed_triple
      simpa [findKickMem', hbm, hnxt] using hpost
    exact hpure.mono (Nat.zero_le 4) fun _ _ => id

private theorem initFindKick_step_ft {k found : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powBHalf * p.b * p.b * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hsel : ∀ x < p.powB, ∀ k' < p.b,
      readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + k') = select1Entry p.b x k')
    (hacc : k % p.b ≠ 0 → found = findKickCur p.b k)
    (hkick : ∀ q < k / p.b, readPacked (p.base + p.offKick) p.b p.w t.mem q =
      findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b)) :
    Memory.FramedTriple p.w t (initFindKickStepGenProg (p, (k, found))) 11 p.kickRegion
      (FindKickInv p s₀ (k + 1)) := by
  have hs := findKick_step_bounds hv hk
  have hcur : (if k % p.b = 0 then p.b else found) = findKickCur p.b k := by
    split_ifs with hr0
    · unfold findKickCur partialFindKick
      rw [hr0]
      split_ifs <;> simp
    · exact hacc hr0
  have hstep_eq : findKickNext p.b k =
      if k % p.b < ((k / p.b) / p.b) % p.b ∧ findKickCur p.b k = p.b then
        if findKickPred p.b (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b)
            ((k / p.b) % p.b) (k % p.b) then k % p.b else p.b
      else findKickCur p.b k :=
    partialFindKick_step (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b)
      ((k / p.b) % p.b) (k % p.b) hs.bS_lt.le
  -- Step past the guard read and pure index unpacking, then case-split on the probe guards.
  unfold initFindKickStepGenProg
  have hbase_lt : p.base < t.frontier := (htfr ▸ hv).base_lt_frontier
  have hrd : Memory.FramedTriple p.w t (Memory.read p.base) 1 p.kickRegion fun res t' =>
      res = t.mem p.base ∧ t' = t := by
    framed_triple
  refine Memory.FramedTriple.call_eq hrd Set.Subset.rfl (c₂ := 10) ?_
  simp only [pure_bind, hk, ↓reduceIte]
  by_cases hr : k % p.b < ((k / p.b) / p.b) % p.b
  · simp only [hr, ↓reduceIte]
    by_cases hc : findKickCur p.b k = p.b
    · simp only [hcur, hc, ↓reduceIte]
      have hpr := (probeFindKick_framedTriple (thr := (k / p.b) % p.b) (htfr ▸ hv) hsel
        hs.word_lt hs.bS_lt hr).mono (Q' := fun res t' => res = (if findKickPred p.b
          (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b) ((k / p.b) % p.b)
            (k % p.b) then 1 else 0) ∧ t' = t) le_rfl fun _ _ h => ⟨h.2, h.1⟩
      refine Memory.FramedTriple.call_eq hpr (Set.empty_subset _) (c₂ := 4) ?_
      by_cases hp : findKickPred p.b (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b)
          ((k / p.b) % p.b) (k % p.b) = true
      · simp only [hp, ↓reduceIte]
        exact initFindKick_afterNxt_ft hv hk htfr htwf hkick
          (by simpa [hr, hc, hp] using hstep_eq.symm)
      · have hpf := Bool.eq_false_iff.mpr hp
        simp only [hpf, ↓reduceIte, zero_ne_one, Bool.false_eq_true]
        exact initFindKick_afterNxt_ft hv hk htfr htwf hkick
          (by simpa [hr, hc, hpf] using hstep_eq.symm)
    · simp only [hcur, ite_eq_right_iff.mpr fun h => absurd h hc]
      exact (initFindKick_afterNxt_ft hv hk htfr htwf hkick
        (by simpa [hr, hc] using hstep_eq.symm)).mono (Nat.le_add_left 4 6) fun _ _ => id
  · simp only [hcur, ite_eq_right_iff.mpr fun h => absurd h hr]
    exact (initFindKick_afterNxt_ft hv hk htfr htwf hkick
      (by simpa [hr] using hstep_eq.symm)).mono (Nat.le_add_left 4 6) fun _ _ => id

private theorem initFindKick_framedTriple (p : FRTablesParams) (s₀ : Memory.State)
    (hwf : Memory.WellFormed p.w s₀) (hv : p.Valid s₀.frontier)
    (hsel : ∀ x < p.powB, ∀ k < p.b,
      readPacked (p.base + p.offSel) p.b p.w s₀.mem (x * p.b + k) = select1Entry p.b x k) :
    iterationSafe initFindKickStepGenProg
        (fun w' (p', _) s' => p'.w = w' ∧ p'.Valid s'.frontier) p.w p
        (p.powBHalf * p.b * p.b * p.b) (0, p.b) s₀ ∧
      Memory.FramedTriple p.w s₀
        (initFindKickIterGenProg ((p, (0, p.b)), p.powBHalf * p.b * p.b * p.b))
        (11 * (p.powBHalf * p.b * p.b * p.b)) p.kickRegion (fun _ t => FindKickPost p s₀ t) := by
  refine Memory.FramedTriple.iterate (FindKickInv p s₀)
    ⟨rfl, rfl, hwf, fun h => absurd (Nat.zero_mod _) h, fun _ h => by simp at h⟩
    (fun k hk st t hinv hm => ?_)
    fun _ _ hinv _ => ⟨hinv.frontier_eq, hinv.wellFormed, initFindKick_done hv.b_pos hinv.kick_done⟩
  rcases hinv with ⟨hst, htfr, htwf, hacc, hkick⟩
  rcases st with ⟨s1, found⟩
  dsimp only at hst hacc
  subst s1
  exact ⟨⟨rfl, htfr ▸ hv⟩,
    initFindKick_step_ft hv hk htfr htwf (sel_preserved_in_kick hv htfr hm hsel) hacc hkick⟩

end InitFindKick

/-! ## Section 5: Combined Initialization Program and Specifications -/

/-- Deterministic `O(p.powB * p.b + p.powBHalf * p.b ^ 3)` Word-RAM subroutine initializing
`popcountTab`, `select1Tab`, and `findKickTab` in `p.allRegion`. -/
def initFRTablesGenProg (p : FRTablesParams) : Memory.Prog Unit := do
  let limSel ← pure (p.powB * p.b)
  let _ ← fillSelectIterGenProg ((p, 0), limSel)
  let _ ← initPopSelIterGenProg ((p, (0, 0)), limSel)
  let limKick ← pure (p.powBHalf * p.b * p.b * p.b)
  let _ ← initFindKickIterGenProg ((p, (0, p.b)), limKick)
  pure ()

/-- Postcondition of `initFRTablesGenProg`: frontier preserved, word well-formedness maintained,
and all three Four-Russians lookup tables populated in `t.mem`. -/
structure FRTablesInitPost (p : FRTablesParams) (s₀ t : Memory.State) : Prop where
  /-- Heap frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Resulting memory state fits in `p.w`-bit machine words. -/
  wellFormed : Memory.WellFormed p.w t
  /-- Lookup tables match their pure specifications. -/
  rep : FRTablesRep p t.mem

/-- Frontier-bounded `RealizesBounded .exact` certificate for `initFRTablesGenProg`. -/
theorem realizesBounded_initFRTablesGen :
    RealizesBounded .exact initFRTablesGenProg frTablesParamsWords
      (WordEncoding.encode (α := Unit))
      (fun w p s => p.w = w ∧ p.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fillSelectIter, realizesBounded_initPopSelIter,
    realizesBounded_initFindKickIter]
  all_goals (
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    have := hv.b_pos
    have := hv.w_pos
    have := hv.powB_mul_b_lt
    have := hv.powBHalf_mul_cube_lt
    have := hv.four_b_lt_w)
  all_goals first
    | fits
    | exact (fillSelect_framedTriple d s hmem hv).1
    | (obtain ⟨_, hft1⟩ := fillSelect_framedTriple d s hmem hv
       obtain ⟨hfr1, hwf1, hsel1⟩ := hft1.post
       obtain ⟨hsafe2, _⟩ := initPopSel_framedTriple d _ hwf1 (hfr1 ▸ hv) hsel1
       simpa only [clientState_width d.w] using hsafe2)
    | (obtain ⟨_, hft1⟩ := fillSelect_framedTriple d s hmem hv
       obtain ⟨hfr1, hwf1, hsel1⟩ := hft1.post
       obtain ⟨_, hft2⟩ := initPopSel_framedTriple d _ hwf1 (hfr1 ▸ hv) hsel1
       obtain ⟨hfr2, hwf2, _, hsel2⟩ := hft2.post
       obtain ⟨hsafe3, _⟩ := initFindKick_framedTriple d _ hwf2 ((hfr2.trans hfr1) ▸ hv) hsel2
       simpa only [clientState_width d.w] using hsafe3)

/-- `Memory.FramedTriple` specification for `initFRTablesGenProg`: initializes `FRTablesRep` in
`p.allRegion` within `14 * (p.powB * p.b) + 11 * (p.powBHalf * p.b * p.b * p.b)` charges. -/
theorem framedTriple_initFRTablesGen (p : FRTablesParams) (s₀ : Memory.State)
    (hwf : Memory.WellFormed p.w s₀) (hv : p.Valid s₀.frontier) :
    Memory.FramedTriple p.w s₀ (initFRTablesGenProg p)
      (14 * (p.powB * p.b) + 11 * (p.powBHalf * p.b * p.b * p.b)) p.allRegion
      (fun _ t => FRTablesInitPost p s₀ t) := by
  -- Extract concrete post-states for each of the three sequential initialization passes.
  obtain ⟨_, t₁, _, _, h1e, _, hfr1, hwf1, hsel1⟩ :=
    (fillSelect_framedTriple p s₀ hwf hv).2.exists_eq
  obtain ⟨_, t₂, _, _, h2e, _, hfr2, hwf2, hpop2, hsel2⟩ :=
    (initPopSel_framedTriple p t₁ hwf1 (hfr1 ▸ hv) hsel1).2.exists_eq
  obtain ⟨_, t₃, _, _, h3e, hmod3, hfr3, hwf3, hkick3⟩ :=
    (initFindKick_framedTriple p t₂ hwf2 (hfr2 ▸ hfr1 ▸ hv) hsel2).2.exists_eq
  -- Transport `popcountTab` and `select1Tab` across Pass 3 using region disjointness.
  have hQ : FRTablesInitPost p s₀ t₃ := by
    refine ⟨hfr3.trans (hfr2.trans hfr1), hwf3, ?_, ?_, hkick3⟩
    · intro x hx
      rw [← hpop2 x hx]
      exact readPacked_congr hv.w_pos (fun a haP =>
        hmod3.mem_eq_of_not_mem (by
          rw [hfr2, hfr1]
          have := hv.pop_in_bounds
          omega) (Set.disjoint_left.mp hv.disjoint_pop_kick haP)) hx
    · intro x hx k hk
      rw [← hsel2 x hx k hk]
      exact readPacked_congr hv.w_pos (fun a haS =>
        hmod3.mem_eq_of_not_mem (by
          rw [hfr2, hfr1]
          have := hv.sel_in_bounds
          omega) (Set.disjoint_left.mp hv.disjoint_sel_kick haS)) (p.selIdx_lt hx hk)
  -- Compose the three framed triples into `initFRTablesGenProg`.
  have hStep3 : Memory.FramedTriple p.w t₂
      (pure (p.powBHalf * p.b * p.b * p.b) >>= fun limKick =>
        initFindKickIterGenProg ((p, (0, p.b)), limKick) >>= fun _ => pure ())
      (11 * (p.powBHalf * p.b * p.b * p.b)) p.allRegion
      (fun _ t => FRTablesInitPost p s₀ t) := by
    simp only [pure_bind]
    refine Memory.FramedTriple.call_eq h3e Set.subset_union_right (c₂ := 0) ?_
    framed_triple
  have hStep2 : Memory.FramedTriple p.w t₁
      (initPopSelIterGenProg ((p, (0, 0)), p.powB * p.b) >>= fun _ =>
        pure (p.powBHalf * p.b * p.b * p.b) >>= fun limKick =>
          initFindKickIterGenProg ((p, (0, p.b)), limKick) >>= fun _ => pure ())
      (9 * (p.powB * p.b) + 11 * (p.powBHalf * p.b * p.b * p.b)) p.allRegion
      (fun _ t => FRTablesInitPost p s₀ t) :=
    Memory.FramedTriple.call_eq h2e Set.subset_union_left hStep3
  unfold initFRTablesGenProg
  simp only [pure_bind]
  exact (Memory.FramedTriple.call_eq h1e (Set.subset_union_right.trans Set.subset_union_left)
    hStep2).mono (le_of_eq (by omega)) fun _ _ => id

end Cslib.DataStructure.Dictionary.WordRAM.FourRussians

end
