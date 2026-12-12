/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.ScanBucket

/-!
# Internal `PermRt` Projections and Segment-Safety Helpers for `SuccinctWhpPermHealProg`

Internal projection accessors (`prW` .. `prOffPoolOwner`), parameter-bound lemmas (`perm_bounds`),
packed-array safety helpers (`pr_act_safe`, `pr_bp_safe`, `pr_po_safe`), and segment-disjointness
identities (`perm_seg_disjoint`) shared across `PermEval`, `Permute`, and `ToCsr`. This module is
imported privately by those submodules and is never re-exported publicly.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Machine word width `w` extracted from `PermRt`. -/
@[expose] def prW (p : PermRt) : ℕ := p.1.1.2
/-- Capacity `n_max` extracted from `PermRt`. -/
@[expose] def prNMax (p : PermRt) : ℕ := p.1.2.1
/-- Bucket count `numBucketsWhp n_max` extracted from `PermRt`. -/
@[expose] def prM (p : PermRt) : ℕ := p.1.2.2
/-- Front-yard capacity `capFrontWhp n_max` extracted from `PermRt`. -/
@[expose] def prCF (p : PermRt) : ℕ := p.2.1.1.1
/-- Backyard pointer capacity `capBackWhp n_max` extracted from `PermRt`. -/
@[expose] def prCB (p : PermRt) : ℕ := p.2.1.1.2
/-- Total front-yard slot count `M * cf` extracted from `PermRt`. -/
@[expose] def prFrontTotal (p : PermRt) : ℕ := p.2.1.2.1
/-- Backyard pool size `poolSizeWhp n_max` extracted from `PermRt`. -/
@[expose] def prPoolSize (p : PermRt) : ℕ := p.2.1.2.2
/-- Global pointer bit-width `globalPtrBits n_max` extracted from `PermRt`. -/
@[expose] def prGBits (p : PermRt) : ℕ := p.2.2.1.1.1
/-- Quotient bit-width `quotBitsWhp U n_max` extracted from `PermRt`. -/
@[expose] def prQuotBits (p : PermRt) : ℕ := p.2.2.1.1.2
/-- Value bit-width `valBits V` extracted from `PermRt`. -/
@[expose] def prValBits (p : PermRt) : ℕ := p.2.2.1.2.1
/-- Permutation active-flag bit-width extracted from `PermRt`. -/
@[expose] def prPermActBits (p : PermRt) : ℕ := p.2.2.1.2.2
/-- Offset `offQuotWhp` extracted from `PermRt`. -/
@[expose] def prOffQuot (p : PermRt) : ℕ := p.2.2.2.1.1
/-- Offset `offValWhp` extracted from `PermRt`. -/
@[expose] def prOffVal (p : PermRt) : ℕ := p.2.2.2.1.2
/-- Offset `offPermAct` extracted from `PermRt`. -/
@[expose] def prOffPermAct (p : PermRt) : ℕ := p.2.2.2.2.1.1
/-- Offset `offBktMeta` extracted from `PermRt`. -/
@[expose] def prOffBktMeta (p : PermRt) : ℕ := p.2.2.2.2.1.2
/-- Offset `offFbStart` extracted from `PermRt`. -/
@[expose] def prOffFbStart (p : PermRt) : ℕ := p.2.2.2.2.2.1
/-- Offset `offBackPtr` extracted from `PermRt`. -/
@[expose] def prOffBackPtr (p : PermRt) : ℕ := p.2.2.2.2.2.2.1
/-- Offset `offPoolOwner` extracted from `PermRt`. -/
@[expose] def prOffPoolOwner (p : PermRt) : ℕ := p.2.2.2.2.2.2.2

theorem perm_bounds {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let M := numBucketsWhp n_max
    M < n_max ∧
    M + 1 ≤ n_max ∧
    16 * M ≤ n_max ∧
    M * capBackWhp n_max ≤ n_max ∧
    poolSizeWhp n_max ≤ n_max ∧
    12 * logLogFactor n_max + 4 ≤ w ∧
    quotBitsWhp U n_max ≤ w ∧
    valBits V ≤ w ∧
    globalPtrBits n_max ≤ w := by
  have hth := henv.2.2.2.1
  have hL2 := two_le_slabScale n_max
  have hML12 := numBucketsWhp_mul_scale_pow12_le hth
  have hM_ge := (large_bounds_lt_n_max hth).1
  have h16M := sixteen_mul_numBuckets_le_n_max hth
  have hM_lt : numBucketsWhp n_max < n_max := by omega
  have hcb_le : capBackWhp n_max ≤ (slabScale n_max) ^ 12 := by
    unfold capBackWhp
    calc 2 * (slabScale n_max) ^ 11 ≤ slabScale n_max * (slabScale n_max) ^ 11 :=
          Nat.mul_le_mul_right _ hL2
      _ = (slabScale n_max) ^ 12 := by ring
  have hMcb : numBucketsWhp n_max * capBackWhp n_max ≤ n_max :=
    (Nat.mul_le_mul_left _ hcb_le).trans hML12
  have hps : poolSizeWhp n_max ≤ n_max := Nat.sub_le _ _
  have hlog_w := henv.log_lt_w
  have hlog_ge := log_ge_mul_ell hth
  have hell1 := one_le_logLogFactor n_max
  have hpa_w : 12 * logLogFactor n_max + 4 ≤ w := by omega
  have hqk : quotBitsWhp U n_max ≤ w :=
    (Nat.sub_le _ _).trans (keyBits_le_w henv.2.2.2.2.2.1)
  exact ⟨hM_lt, by omega, h16M, hMcb, hps, hpa_w, hqk,
    valBits_le_w henv.2.2.2.2.2.2.1,
    globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1⟩

theorem pr_act_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (idx : ℕ) (hidx : idx < n_max) :
    ∃ N, w = w ∧ 0 < w ∧ 12 * logLogFactor n_max + 4 ≤ w ∧ idx < N ∧
      Fits w (base + offPermAct c U V w n_max + packedWords N (12 * logLogFactor n_max + 4) w) :=
  henv.packed_safe_of_le (perm_bounds henv).2.2.2.2.2.1 hidx
    (WhpLargeEnv.seg_end_le c U V w n_max).2.2.1

theorem pr_bp_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (idx : ℕ)
    (hidx : idx < numBucketsWhp n_max * capBackWhp n_max) :
    ∃ N, w = w ∧ 0 < w ∧ globalPtrBits n_max ≤ w ∧ idx < N ∧
      Fits w (base + offBackPtr c U V w n_max + packedWords N (globalPtrBits n_max) w) :=
  henv.packed_safe_of_le (perm_bounds henv).2.2.2.2.2.2.2.2 hidx
    (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.1

theorem pr_po_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (idx : ℕ) (hidx : idx < poolSizeWhp n_max) :
    ∃ N, w = w ∧ 0 < w ∧ globalPtrBits n_max ≤ w ∧ idx < N ∧
      Fits w (base + offPoolOwner c U V w n_max + packedWords N (globalPtrBits n_max) w) :=
  henv.packed_safe_of_le (perm_bounds henv).2.2.2.2.2.2.2.2 hidx
    (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.2.1

theorem perm_seg_disjoint (c U V w n_max : ℕ) :
    offQuotWhp c w n_max + packedWords n_max (quotBitsWhp U n_max) w = offValWhp c U w n_max ∧
    offValWhp c U w n_max + packedWords n_max (valBits V) w = offPermAct c U V w n_max ∧
    offPermAct c U V w n_max + packedWords n_max (12 * logLogFactor n_max + 4) w =
      offLocState c U V w n_max :=
  ⟨rfl, rfl, rfl⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
