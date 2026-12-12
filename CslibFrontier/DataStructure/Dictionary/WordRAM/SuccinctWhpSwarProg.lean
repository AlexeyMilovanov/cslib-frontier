/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.RWConfined
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValidProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpLayout
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# `Memory.Prog` Envelopes, SWAR Word-Lane Subroutines, and B+-Tree Slice Primitives

This module establishes the parameter-free runtime envelopes (`WhpLargeEnv`, `WhpLargeEnvGen`,
`WhpSmallEnv`, `WhpSmallEnvGen`), `Succinct.ValidProg` primitive admissibility lemmas, packed-array
safety projections, SWAR word-lane `Memory.Prog` subroutines (`laneGetGenProg`,
`wordTakeLowGenProg`, `wordDropLowGenProg`, `wordInsertAtGenProg`, `wordDeleteAtGenProg`,
`wordUpdateAtGenProg`, `swarRankScalarProg`, `splitFullNodeScalarProg`), and packed B+-tree
slice reset (`resetBTreeSliceGenProg`), all certified over `Basis.exact` with zero local
work via `realize`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.WhpLargeEnv`,
  `WhpLargeEnvGen`, `WhpSmallEnv`, `WhpSmallEnvGen`: runtime parameter envelopes.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.swarRankScalarProg`,
  `splitFullNodeScalarProg`, `wordInsertAtGenProg`, `wordDeleteAtGenProg`, `wordUpdateAtGenProg`:
  certified `O(1)` SWAR `Memory.Prog` helpers.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.resetBTreeSliceGenProg`:
  packed B+-tree slice header reset `Memory.Prog` primitive.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_swarRankScalar`,
  `realizesBounded_splitFullNodeScalar`, `realizes_resetBTreeSliceGen`:
  parameter-free `RealizesBounded .exact` / `Realizes .exact` certificates.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.BitString (swarOnes swarOnes_eq_sum)

/-! ## Section 1: `Succinct.ValidProg` Primitive Lemmas and Runtime Envelopes -/

theorem _root_.Cslib.DataStructure.Dictionary.WordRAM.Succinct.ValidProg.validHistory
    {α : Type} {w F : ℕ} {s : Memory.State} {p : Memory.Prog α}
    (hp : ValidProg w F s p) (hwf : Memory.WellFormed w s) (hf : F ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) :=
  hp ⟨hwf, hf⟩

theorem validProg_read {w F addr : ℕ} {s : Memory.State} (ha : addr < F) :
    ValidProg w F s (Memory.read addr) :=
  fun ⟨_, hf⟩ => ⟨ha.trans_le hf, trivial⟩

theorem validProg_write {w F addr val : ℕ} {s : Memory.State}
    (ha : addr < F) (hv : Fits w val) :
    ValidProg w F s (Memory.write addr val) :=
  fun ⟨_, hf⟩ => ⟨⟨ha.trans_le hf, hv⟩, trivial⟩

theorem validProg_readPacked {w F base offset N k idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < N) (ha : base + offset + packedWords N k w ≤ F) :
    ValidProg w F s (readPackedGenProg (((base, offset), (k, w)), idx)) :=
  fun ⟨_, hf⟩ => validHistory_readPackedProg hw hidx (ha.trans hf)

theorem validProg_writePacked {w F base offset N k idx val : ℕ} {s : Memory.State}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N)
    (ha : base + offset + packedWords N k w ≤ F) :
    ValidProg w F s (writePackedGenProg ((((base, offset), (k, w)), idx), val)) :=
  fun ⟨hwf, hf⟩ => validHistory_writePackedProg hw hkw hidx hwf (ha.trans hf)

theorem clientResult_pure_whp {α : Type} {w : ℕ} (x : α) (s : Memory.State) :
    (Memory.spec w).clientResult s (pure x) = x := by
  rw [clientResult_width]; rfl

theorem clientState_pure_whp {α : Type} {w : ℕ} (x : α) (s : Memory.State) :
    (Memory.spec w).clientState s (pure x) = s := by
  rw [clientState_width]; rfl

theorem clientResult_memRead {w : ℕ} (addr : ℕ) (s : Memory.State) :
    (Memory.spec w).clientResult s (Memory.read addr) = s.mem addr := by
  rw [clientResult_width]; rfl

theorem clientState_memRead {w : ℕ} (addr : ℕ) (s : Memory.State) :
    (Memory.spec w).clientState s (Memory.read addr) = s := by
  rw [clientState_width]; rfl

theorem clientState_memWrite {w : ℕ} (addr val : ℕ) (s : Memory.State) :
    (Memory.spec w).clientState s (Memory.write addr val) =
      { mem := Function.update s.mem addr val, frontier := s.frontier } := by
  rw [clientState_width]; rfl

theorem memoryCost_memRead_and_write :
    (∀ addr s, memoryCost (Memory.read addr) s = 1) ∧
    (∀ addr val s, memoryCost (Memory.write addr val) s = 1) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem clientResult_readPackedGen {w' : ℕ} (base offset k w idx : ℕ) (s : Memory.State) :
    (Memory.spec w').clientResult s (readPackedGenProg (((base, offset), (k, w)), idx)) =
      readPacked (base + offset) k w s.mem idx := by
  rw [clientResult_width]
  exact clientResult_readPackedProg base offset k w idx s

theorem clientState_readPackedGen {w' : ℕ} (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    (Memory.spec w').clientState s (readPackedGenProg d) = s := by
  rcases d with ⟨⟨⟨base, offset⟩, ⟨k, w⟩⟩, idx⟩
  rw [clientState_width]; rfl

theorem clientState_writePackedGen {w' : ℕ} (base offset k w idx val : ℕ) (s : Memory.State) :
    (Memory.spec w').clientState s (writePackedGenProg ((((base, offset), (k, w)), idx), val)) =
      { mem := writePacked (base + offset) k w s.mem idx val, frontier := s.frontier } := by
  rw [clientState_width]; rfl

theorem val_lt_two_pow_valBits {V v : ℕ} (hv : v < V) : v < 2 ^ valBits V :=
  hv.trans_le (Nat.le_pow_clog Nat.one_lt_two V)

theorem to_true_exists {w : ℕ} {P : ℕ → Prop} (h : ∃ N, w = w ∧ P N) : ∃ N, True ∧ P N :=
  let ⟨N, _, hP⟩ := h; ⟨N, trivial, hP⟩

/-- Entry admissibility envelope in the small regime (`n_max < whpThreshold c`). -/
@[expose] def WhpSmallEnv (c U V w₀ n_max w base : ℕ) : Prop :=
  0 < c ∧ 0 < w₀ ∧ w = w₀ ∧ n_max < whpThreshold c ∧ n_max ≤ U ∧
  Fits w₀ U ∧ Fits w₀ V ∧ Fits w₀ (base + whpSpace c U V w₀ n_max)

/-- Parameter-free small-regime envelope for `cp : WhpCoreParams`. -/
@[expose] def WhpSmallEnvGen (w : ℕ) (cp : WhpCoreParams) (base : ℕ) : Prop :=
  ∃ c U V w₀ n_max, WhpSmallEnv c U V w₀ n_max w base ∧ cp = mkWhpCoreParams c U V w₀ n_max

/-- Entry admissibility envelope in the large regime (`whpThreshold c ≤ n_max`). -/
@[expose] def WhpLargeEnv (c U V w₀ n_max w base : ℕ) : Prop :=
  0 < c ∧ 0 < w₀ ∧ w = w₀ ∧ whpThreshold c ≤ n_max ∧ n_max ≤ U ∧
  Fits w₀ U ∧ Fits w₀ V ∧ Fits w₀ (base + whpSpace c U V w₀ n_max)

/-- Parameter-free large-regime envelope for `cp : WhpCoreParams`. -/
@[expose] def WhpLargeEnvGen (w : ℕ) (cp : WhpCoreParams) (base : ℕ) : Prop :=
  ∃ c U V w₀ n_max, WhpLargeEnv c U V w₀ n_max w base ∧ cp = mkWhpCoreParams c U V w₀ n_max

section ParamSimp

variable {c U V w n_max : ℕ}

theorem wp_small_w (h : n_max < whpThreshold c) :
    wpW (mkWhpCoreParams c U V w n_max) = w := by simp [wpW, mkWhpCoreParams, h]
theorem wp_small_nMax (h : n_max < whpThreshold c) :
    wpNMax (mkWhpCoreParams c U V w n_max) = n_max := by simp [wpNMax, mkWhpCoreParams, h]
theorem wp_small_keyBits (h : n_max < whpThreshold c) :
    wpKeyBits (mkWhpCoreParams c U V w n_max) = keyBits U := by
  simp [wpKeyBits, mkWhpCoreParams, h]
theorem wp_small_valBits (h : n_max < whpThreshold c) :
    wpValBits (mkWhpCoreParams c U V w n_max) = valBits V := by
  simp [wpValBits, mkWhpCoreParams, h]
theorem wp_small_offPres (h : n_max < whpThreshold c) :
    wpOffSmallPres (mkWhpCoreParams c U V w n_max) = offSmallPres := by
  simp [wpOffSmallPres, mkWhpCoreParams, h]
theorem wp_small_offKeys (h : n_max < whpThreshold c) :
    wpOffSmallKeys (mkWhpCoreParams c U V w n_max) = offSmallKeys U w n_max := by
  simp [wpOffSmallKeys, mkWhpCoreParams, h]
theorem wp_small_offVals (h : n_max < whpThreshold c) :
    wpOffSmallVals (mkWhpCoreParams c U V w n_max) = offSmallVals U w n_max := by
  simp [wpOffSmallVals, mkWhpCoreParams, h]

theorem wp_large_w (h : whpThreshold c ≤ n_max) :
    wpW (mkWhpCoreParams c U V w n_max) = w := by simp [wpW, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_nMax (h : whpThreshold c ≤ n_max) :
    wpNMax (mkWhpCoreParams c U V w n_max) = n_max := by
  simp [wpNMax, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_U (h : whpThreshold c ≤ n_max) :
    wpU (mkWhpCoreParams c U V w n_max) = U := by simp [wpU, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_V (h : whpThreshold c ≤ n_max) :
    wpV (mkWhpCoreParams c U V w n_max) = V := by simp [wpV, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_valBits (h : whpThreshold c ≤ n_max) :
    wpValBits (mkWhpCoreParams c U V w n_max) = valBits V := by
  simp [wpValBits, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_bWhp (h : whpThreshold c ≤ n_max) :
    wpBWhp (mkWhpCoreParams c U V w n_max) = bWhp n_max := by
  simp [wpBWhp, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_M (h : whpThreshold c ≤ n_max) :
    wpM (mkWhpCoreParams c U V w n_max) = numBucketsWhp n_max := by
  simp [wpM, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_maskBkt (h : whpThreshold c ≤ n_max) :
    wpMaskBkt (mkWhpCoreParams c U V w n_max) = numBucketsWhp n_max - 1 := by
  simp [wpMaskBkt, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_quotBits (h : whpThreshold c ≤ n_max) :
    wpQuotBits (mkWhpCoreParams c U V w n_max) = quotBitsWhp U n_max := by
  simp [wpQuotBits, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_fpBits (h : whpThreshold c ≤ n_max) :
    wpFpBits (mkWhpCoreParams c U V w n_max) = fpBitsWhp n_max := by
  simp [wpFpBits, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_powFp (h : whpThreshold c ≤ n_max) :
    wpPowFp (mkWhpCoreParams c U V w n_max) = 2 ^ fpBitsWhp n_max := by
  simp [wpPowFp, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_bChar (h : whpThreshold c ≤ n_max) :
    wpBChar (mkWhpCoreParams c U V w n_max) = bCharWhp n_max := by
  simp [wpBChar, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_powBChar (h : whpThreshold c ≤ n_max) :
    wpPowBChar (mkWhpCoreParams c U V w n_max) = 2 ^ bCharWhp n_max := by
  simp [wpPowBChar, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_maskBChar (h : whpThreshold c ≤ n_max) :
    wpMaskBChar (mkWhpCoreParams c U V w n_max) = 2 ^ bCharWhp n_max - 1 := by
  simp [wpMaskBChar, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_cTab (h : whpThreshold c ≤ n_max) :
    wpCTab (mkWhpCoreParams c U V w n_max) = cTabWhp c := by
  simp [wpCTab, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_sMax (h : whpThreshold c ≤ n_max) :
    wpSMax (mkWhpCoreParams c U V w n_max) = sMaxWhp c n_max := by
  simp [wpSMax, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_bufItemCap (h : whpThreshold c ≤ n_max) :
    wpBufItemCap (mkWhpCoreParams c U V w n_max) = 2 * sMaxWhp c n_max := by
  simp [wpBufItemCap, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_qEpoch (h : whpThreshold c ≤ n_max) :
    wpQEpoch (mkWhpCoreParams c U V w n_max) = qEpochWhp n_max := by
  simp [wpQEpoch, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_delta (h : whpThreshold c ≤ n_max) :
    wpDelta (mkWhpCoreParams c U V w n_max) = deltaWhp n_max := by
  simp [wpDelta, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_capFront (h : whpThreshold c ≤ n_max) :
    wpCapFront (mkWhpCoreParams c U V w n_max) = capFrontWhp n_max := by
  simp [wpCapFront, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_capBack (h : whpThreshold c ≤ n_max) :
    wpCapBack (mkWhpCoreParams c U V w n_max) = capBackWhp n_max := by
  simp [wpCapBack, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_totalLoc (h : whpThreshold c ≤ n_max) :
    wpTotalLoc (mkWhpCoreParams c U V w n_max) = totalLocalCoordsWhp n_max := by
  simp [wpTotalLoc, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_frontTotal (h : whpThreshold c ≤ n_max) :
    wpFrontTotal (mkWhpCoreParams c U V w n_max) = numBucketsWhp n_max * capFrontWhp n_max := by
  simp [wpFrontTotal, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_poolSize (h : whpThreshold c ≤ n_max) :
    wpPoolSize (mkWhpCoreParams c U V w n_max) = poolSizeWhp n_max := by
  simp [wpPoolSize, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_overmarsThresh (h : whpThreshold c ≤ n_max) :
    wpOvermarsThresh (mkWhpCoreParams c U V w n_max) = 5 * (slabScale n_max) ^ 12 := by
  simp [wpOvermarsThresh, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_globalPtrBits (h : whpThreshold c ≤ n_max) :
    wpGlobalPtrBits (mkWhpCoreParams c U V w n_max) = globalPtrBits n_max := by
  simp [wpGlobalPtrBits, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_permActBits (h : whpThreshold c ≤ n_max) :
    wpPermActBits (mkWhpCoreParams c U V w n_max) = 12 * logLogFactor n_max + 4 := by
  simp [wpPermActBits, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_trieChildEntries (h : whpThreshold c ≤ n_max) :
    wpTrieChildEntries (mkWhpCoreParams c U V w n_max) = trieChildEntriesWhp c n_max := by
  simp [wpTrieChildEntries, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_maxTrieNodes (h : whpThreshold c ≤ n_max) :
    wpMaxTrieNodes (mkWhpCoreParams c U V w n_max) = maxTrieNodesWhp c n_max := by
  simp [wpMaxTrieNodes, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_hMaxBTree (h : whpThreshold c ≤ n_max) :
    wpHMaxBTree (mkWhpCoreParams c U V w n_max) = hMaxBTree := by
  simp [wpHMaxBTree, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_tMin (h : whpThreshold c ≤ n_max) :
    wpTMin (mkWhpCoreParams c U V w n_max) = tMinWhp n_max := by
  simp [wpTMin, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_capLanes (h : whpThreshold c ≤ n_max) :
    wpCapLanes (mkWhpCoreParams c U V w n_max) = 2 * tMinWhp n_max := by
  simp [wpCapLanes, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_wKey (h : whpThreshold c ≤ n_max) :
    wpWKey (mkWhpCoreParams c U V w n_max) = keyLaneBitsWhp n_max := by
  simp [wpWKey, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_valsWordBits (h : whpThreshold c ≤ n_max) :
    wpValsWordBits (mkWhpCoreParams c U V w n_max) = valsWordBitsWhp n_max := by
  simp [wpValsWordBits, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_keysWordBits (h : whpThreshold c ≤ n_max) :
    wpKeysWordBits (mkWhpCoreParams c U V w n_max) = keysWordBitsWhp n_max := by
  simp [wpKeysWordBits, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_wVal (h : whpThreshold c ≤ n_max) :
    wpWVal (mkWhpCoreParams c U V w n_max) = valLaneBitsWhp n_max := by
  simp [wpWVal, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_nodeMetaBits (h : whpThreshold c ≤ n_max) :
    wpNodeMetaBits (mkWhpCoreParams c U V w n_max) = nodeMetaBitsWhp n_max := by
  simp [wpNodeMetaBits, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_nSlice (h : whpThreshold c ≤ n_max) :
    wpNSlice (mkWhpCoreParams c U V w n_max) = nSliceWhp n_max := by
  simp [wpNSlice, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offHashFp (h : whpThreshold c ≤ n_max) :
    wpOffHashFp (mkWhpCoreParams c U V w n_max) = offHashFp c w n_max := by
  simp [wpOffHashFp, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offQuot (h : whpThreshold c ≤ n_max) :
    wpOffQuot (mkWhpCoreParams c U V w n_max) = offQuotWhp c w n_max := by
  simp [wpOffQuot, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offVal (h : whpThreshold c ≤ n_max) :
    wpOffVal (mkWhpCoreParams c U V w n_max) = offValWhp c U w n_max := by
  simp [wpOffVal, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offPermAct (h : whpThreshold c ≤ n_max) :
    wpOffPermAct (mkWhpCoreParams c U V w n_max) = offPermAct c U V w n_max := by
  simp [wpOffPermAct, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offLocState (h : whpThreshold c ≤ n_max) :
    wpOffLocState (mkWhpCoreParams c U V w n_max) = offLocState c U V w n_max := by
  simp [wpOffLocState, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offBktMeta (h : whpThreshold c ≤ n_max) :
    wpOffBktMeta (mkWhpCoreParams c U V w n_max) = offBktMeta c U V w n_max := by
  simp [wpOffBktMeta, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offFbStart (h : whpThreshold c ≤ n_max) :
    wpOffFbStart (mkWhpCoreParams c U V w n_max) = offFbStart c U V w n_max := by
  simp [wpOffFbStart, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offBackPtr (h : whpThreshold c ≤ n_max) :
    wpOffBackPtr (mkWhpCoreParams c U V w n_max) = offBackPtr c U V w n_max := by
  simp [wpOffBackPtr, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offPoolFreeStack (h : whpThreshold c ≤ n_max) :
    wpOffPoolFreeStack (mkWhpCoreParams c U V w n_max) = offPoolFreeStack c U V w n_max := by
  simp [wpOffPoolFreeStack, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offPoolOwner (h : whpThreshold c ≤ n_max) :
    wpOffPoolOwner (mkWhpCoreParams c U V w n_max) = offPoolOwner c U V w n_max := by
  simp [wpOffPoolOwner, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offBtMeta (h : whpThreshold c ≤ n_max) :
    wpOffBtMeta (mkWhpCoreParams c U V w n_max) = offBtMeta c U V w n_max := by
  simp [wpOffBtMeta, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offBtKeys (h : whpThreshold c ≤ n_max) :
    wpOffBtKeys (mkWhpCoreParams c U V w n_max) = offBtKeys c U V w n_max := by
  simp [wpOffBtKeys, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offBtVals (h : whpThreshold c ≤ n_max) :
    wpOffBtVals (mkWhpCoreParams c U V w n_max) = offBtVals c U V w n_max := by
  simp [wpOffBtVals, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offTrieChild0 (h : whpThreshold c ≤ n_max) :
    wpOffTrieChild0 (mkWhpCoreParams c U V w n_max) = offTrieChild0 c U V w n_max := by
  simp [wpOffTrieChild0, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offTrieChild1 (h : whpThreshold c ≤ n_max) :
    wpOffTrieChild1 (mkWhpCoreParams c U V w n_max) = offTrieChild1 c U V w n_max := by
  simp [wpOffTrieChild1, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offTrieMeta0 (h : whpThreshold c ≤ n_max) :
    wpOffTrieMeta0 (mkWhpCoreParams c U V w n_max) = offTrieMeta0 c U V w n_max := by
  simp [wpOffTrieMeta0, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offTrieMeta1 (h : whpThreshold c ≤ n_max) :
    wpOffTrieMeta1 (mkWhpCoreParams c U V w n_max) = offTrieMeta1 c U V w n_max := by
  simp [wpOffTrieMeta1, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offTrieItems0 (h : whpThreshold c ≤ n_max) :
    wpOffTrieItems0 (mkWhpCoreParams c U V w n_max) = offTrieItems0 c U V w n_max := by
  simp [wpOffTrieItems0, mkWhpCoreParams, Nat.not_lt.mpr h]
theorem wp_large_offTrieItems1 (h : whpThreshold c ≤ n_max) :
    wpOffTrieItems1 (mkWhpCoreParams c U V w n_max) = offTrieItems1 c U V w n_max := by
  simp [wpOffTrieItems1, mkWhpCoreParams, Nat.not_lt.mpr h]

end ParamSimp

namespace WhpLargeEnv

variable {c U V w₀ n_max w base : ℕ}

theorem fits_largeSpace (h : WhpLargeEnv c U V w₀ n_max w base) :
    Fits w (base + largeSpaceWhp c U V w₀ n_max) := by
  rcases h with ⟨_, _, rfl, hth, _, _, _, hfit⟩
  rwa [whpSpace, ite_eq_right (Nat.not_lt.mpr hth)] at hfit

theorem log_lt_w (h : WhpLargeEnv c U V w₀ n_max w base) :
    Nat.log 2 n_max < w := by
  rcases h with ⟨_, _, rfl, hth, hnU, hU, _, _⟩
  exact log_n_max_lt_w hth hnU hU

theorem two_le_w (h : WhpLargeEnv c U V w₀ n_max w base) : 2 ≤ w := by
  have := (le_bMinWhp c).trans ((bMinWhp_le_log h.2.2.2.1).trans h.log_lt_w.le)
  omega

theorem three_le_w (h : WhpLargeEnv c U V w₀ n_max w base) : 3 ≤ w := by
  have h1 := log_ge_mul_ell h.2.2.2.1
  have h2 := one_le_logLogFactor n_max
  exact Nat.succ_le_of_lt ((by omega : 2 ≤ Nat.log 2 n_max).trans_lt h.log_lt_w)

theorem keysWordBits_lt_w (h : WhpLargeEnv c U V w₀ n_max w base) :
    keysWordBitsWhp n_max < w :=
  ((Nat.le_add_right _ _).trans_lt (keysWordBitsWhp_lt_log h.2.2.2.1)).trans h.log_lt_w

theorem valsWordBits_lt_w (h : WhpLargeEnv c U V w₀ n_max w base) :
    valsWordBitsWhp n_max < w :=
  ((Nat.le_add_right _ _).trans_lt (valsWordBitsWhp_lt_log h.2.2.2.1)).trans h.log_lt_w

theorem fits_of_le_n_max (h : WhpLargeEnv c U V w₀ n_max w base) {x : ℕ} (hx : x ≤ n_max) :
    Fits w x := by
  rcases h with ⟨_, _, rfl, _, hnU, hU, _, _⟩
  exact (hx.trans hnU).trans_lt hU

theorem numBuckets_le_n_max (h : WhpLargeEnv c U V w₀ n_max w base) :
    numBucketsWhp n_max ≤ n_max :=
  numBucketsWhp_le ((whpThreshold_pos c).trans_le h.2.2.2.1)

theorem fits_const (h : WhpLargeEnv c U V w₀ n_max w base) {K : ℕ} (hK : K ≤ 1024) :
    Fits w K := by
  have hM := (large_bounds_lt_n_max h.2.2.2.1).1
  exact h.fits_of_le_n_max ((hK.trans hM).trans h.numBuckets_le_n_max)

theorem fits_hdr_addr (h : WhpLargeEnv c U V w₀ n_max w base) {off : ℕ} (hoff : off < 32) :
    Fits w (base + off) :=
  h.fits_largeSpace.of_le (Nat.add_le_add_left (hoff.le.trans
    (headerWords_le_largeSpaceWhp c U V w₀ n_max)) base)

/-- Helper producing the `Realizes` precondition of `readPackedGenProg` / `writePackedGenProg`
for any array segment inside `largeSpaceWhp`. -/
theorem packed_safe_of_le (h : WhpLargeEnv c U V w₀ n_max w base)
    {off N k idx : ℕ} (hk : k ≤ w₀) (hidx : idx < N)
    (hend : off + packedWords N k w₀ ≤ largeSpaceWhp c U V w₀ n_max) :
    ∃ N', w = w₀ ∧ 0 < w ∧ k ≤ w ∧ idx < N' ∧ Fits w (base + off + packedWords N' k w) := by
  obtain rfl := h.2.2.1
  exact ⟨N, rfl, h.2.1, hk, hidx, by fits [h.fits_largeSpace]⟩

/-- Full offset bound ladder for `largeSpaceWhp` segments. -/
theorem seg_end_le (c U V w₀ n_max : ℕ) :
    offQuotWhp c w₀ n_max + packedWords n_max (quotBitsWhp U n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offValWhp c U w₀ n_max + packedWords n_max (valBits V) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offPermAct c U V w₀ n_max + packedWords n_max (12 * logLogFactor n_max + 4) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offLocState c U V w₀ n_max +
        packedWords (numBucketsWhp n_max * totalLocalCoordsWhp n_max) 2 w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offBktMeta c U V w₀ n_max +
        packedWords (16 * numBucketsWhp n_max) (globalPtrBits n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offFbStart c U V w₀ n_max +
        packedWords (numBucketsWhp n_max + 1) (globalPtrBits n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offBackPtr c U V w₀ n_max +
        packedWords (numBucketsWhp n_max * capBackWhp n_max) (globalPtrBits n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offPoolFreeStack c U V w₀ n_max + packedWords (poolSizeWhp n_max) (globalPtrBits n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offPoolOwner c U V w₀ n_max + packedWords (poolSizeWhp n_max) (globalPtrBits n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offBtMeta c U V w₀ n_max +
        packedWords (totalBTreeNodesWhp n_max) (nodeMetaBitsWhp n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offBtKeys c U V w₀ n_max +
        packedWords (totalBTreeNodesWhp n_max) (keysWordBitsWhp n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offBtVals c U V w₀ n_max +
        packedWords (totalBTreeNodesWhp n_max) (valsWordBitsWhp n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offTrieChild0 c U V w₀ n_max +
        packedWords (trieChildEntriesWhp c n_max) (globalPtrBits n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offTrieChild1 c U V w₀ n_max +
        packedWords (trieChildEntriesWhp c n_max) (globalPtrBits n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offTrieMeta0 c U V w₀ n_max +
        packedWords (6 * maxTrieNodesWhp c n_max) (globalPtrBits n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offTrieMeta1 c U V w₀ n_max +
        packedWords (6 * maxTrieNodesWhp c n_max) (globalPtrBits n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offTrieItems0 c U V w₀ n_max +
        packedWords (6 * qEpochWhp n_max + 6) (globalPtrBits n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max ∧
    offTrieItems1 c U V w₀ n_max +
        packedWords (6 * qEpochWhp n_max + 6) (globalPtrBits n_max) w₀ ≤
      largeSpaceWhp c U V w₀ n_max := by
  have hch := largeOffsetChain c U V w₀ n_max
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem quot_safe (h : WhpLargeEnv c U V w₀ n_max w base) {idx : ℕ}
    (hidx : idx < n_max) :
    ∃ N, w = w₀ ∧ 0 < w ∧ quotBitsWhp U n_max ≤ w ∧ idx < N ∧
      Fits w (base + offQuotWhp c w₀ n_max + packedWords N (quotBitsWhp U n_max) w) :=
  h.packed_safe_of_le ((Nat.sub_le _ _).trans (keyBits_le_w h.2.2.2.2.2.1)) hidx
    (seg_end_le c U V w₀ n_max).1

theorem val_safe (h : WhpLargeEnv c U V w₀ n_max w base) {idx : ℕ}
    (hidx : idx < n_max) :
    ∃ N, w = w₀ ∧ 0 < w ∧ valBits V ≤ w ∧ idx < N ∧
      Fits w (base + offValWhp c U w₀ n_max + packedWords N (valBits V) w) :=
  h.packed_safe_of_le (valBits_le_w h.2.2.2.2.2.2.1) hidx
    (seg_end_le c U V w₀ n_max).2.1

theorem fbStart_safe (h : WhpLargeEnv c U V w₀ n_max w base) {idx : ℕ}
    (hidx : idx < numBucketsWhp n_max + 1) :
    ∃ N, w = w₀ ∧ 0 < w ∧ globalPtrBits n_max ≤ w ∧ idx < N ∧
      Fits w (base + offFbStart c U V w₀ n_max + packedWords N (globalPtrBits n_max) w) :=
  h.packed_safe_of_le (globalPtrBits_le_w h.2.2.2.2.1 h.2.2.2.2.2.1) hidx
    (seg_end_le c U V w₀ n_max).2.2.2.2.2.1

theorem bktMeta_safe (h : WhpLargeEnv c U V w₀ n_max w base) {idx : ℕ}
    (hidx : idx < 16 * numBucketsWhp n_max) :
    ∃ N, w = w₀ ∧ 0 < w ∧ globalPtrBits n_max ≤ w ∧ idx < N ∧
      Fits w (base + offBktMeta c U V w₀ n_max + packedWords N (globalPtrBits n_max) w) :=
  h.packed_safe_of_le (globalPtrBits_le_w h.2.2.2.2.1 h.2.2.2.2.2.1) hidx
    (seg_end_le c U V w₀ n_max).2.2.2.2.1

/-- Segment-end bounds and adjacent-offset equations for `offBktMeta` and `offFbStart`. -/
theorem bktMeta_fbStart_seg (c U V w n_max base : ℕ) :
    base + offBktMeta c U V w n_max +
        packedWords (16 * numBucketsWhp n_max) (globalPtrBits n_max) w ≤
      base + largeSpaceWhp c U V w n_max ∧
    base + offFbStart c U V w n_max +
        packedWords (numBucketsWhp n_max + 1) (globalPtrBits n_max) w ≤
      base + largeSpaceWhp c U V w n_max ∧
    offBktMeta c U V w n_max +
        packedWords (16 * numBucketsWhp n_max) (globalPtrBits n_max) w =
      offFbStart c U V w n_max ∧
    offFbStart c U V w n_max +
        packedWords (numBucketsWhp n_max + 1) (globalPtrBits n_max) w =
      offBackPtr c U V w n_max :=
  ⟨(Nat.add_assoc base (offBktMeta c U V w n_max) _).symm ▸
     Nat.add_le_add_left (seg_end_le c U V w n_max).2.2.2.2.1 base,
   (Nat.add_assoc base (offFbStart c U V w n_max) _).symm ▸
     Nat.add_le_add_left (seg_end_le c U V w n_max).2.2.2.2.2.1 base,
   rfl, rfl⟩

theorem btMeta_safe (h : WhpLargeEnv c U V w₀ n_max w base) {idx : ℕ}
    (hidx : idx < totalBTreeNodesWhp n_max) :
    ∃ N, w = w₀ ∧ 0 < w ∧ nodeMetaBitsWhp n_max ≤ w ∧ idx < N ∧
      Fits w (base + offBtMeta c U V w₀ n_max + packedWords N (nodeMetaBitsWhp n_max) w) := by
  have hnm : nodeMetaBitsWhp n_max ≤ w₀ := by
    have h1 := log_ge_mul_ell h.2.2.2.1
    have h2 := one_le_logLogFactor n_max
    have h3 := log_n_max_lt_w h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    unfold nodeMetaBitsWhp
    omega
  exact h.packed_safe_of_le hnm hidx (seg_end_le c U V w₀ n_max).2.2.2.2.2.2.2.2.2.1

theorem btKeys_safe (h : WhpLargeEnv c U V w₀ n_max w base) {idx : ℕ}
    (hidx : idx < totalBTreeNodesWhp n_max) :
    ∃ N, w = w₀ ∧ 0 < w ∧ keysWordBitsWhp n_max ≤ w ∧ idx < N ∧
      Fits w (base + offBtKeys c U V w₀ n_max + packedWords N (keysWordBitsWhp n_max) w) :=
  h.packed_safe_of_le (h.2.2.1 ▸ h.keysWordBits_lt_w.le) hidx
    (seg_end_le c U V w₀ n_max).2.2.2.2.2.2.2.2.2.2.1

theorem btVals_safe (h : WhpLargeEnv c U V w₀ n_max w base) {idx : ℕ}
    (hidx : idx < totalBTreeNodesWhp n_max) :
    ∃ N, w = w₀ ∧ 0 < w ∧ valsWordBitsWhp n_max ≤ w ∧ idx < N ∧
      Fits w (base + offBtVals c U V w₀ n_max + packedWords N (valsWordBitsWhp n_max) w) :=
  h.packed_safe_of_le (h.2.2.1 ▸ h.valsWordBits_lt_w.le) hidx
    (seg_end_le c U V w₀ n_max).2.2.2.2.2.2.2.2.2.2.2.1

end WhpLargeEnv

/-! ## Section 2: Certified SWAR Word-Lane `Memory.Prog` Subroutines

Lane reads, insertions, updates and ranking use only registers. Their `_eq_pure` lemmas
substitute the computed word in continuations. The `realizes_` theorems certify the arithmetic
and shifts performed by the corresponding Word-RAM programs. -/

open WordEncoding (encode)

/-- 3-word register encoding `[metaWord, keysWord, valsWord]` of `BTreeNode`. -/
word_enc_structure encBTreeNode : BTreeNode where
  metaWord : wordWords, keysWord : wordWords, valsWord : wordWords

instance : WordEncoding BTreeNode := ⟨3, encBTreeNode⟩

/-- Parameter-free `laneGet` (`d = ((W, word), j)`). -/
@[expose] def laneGetGenProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((W, word), j) => do
    let sh ← pure (j * W)
    let msk ← pure ((1 <<< W) - 1)
    pure ((word >>> sh) &&& msk)

theorem laneGetGenProg_eq_pure (W word j : ℕ) :
    laneGetGenProg ((W, word), j) = pure (laneGet W word j) := by
  simp only [laneGetGenProg, pure_bind, Nat.one_shiftLeft]
  rfl

@[simp]
theorem clientResult_laneGetGenProg (W word j : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (laneGetGenProg ((W, word), j)) = laneGet W word j := by
  rw [laneGetGenProg_eq_pure, StateTransitionSpec.clientResult_pure]

theorem clientState_laneGetGenProg (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (laneGetGenProg d) = s := rfl

@[simp]
theorem memoryCost_laneGetGenProg (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (laneGetGenProg d) s = 0 := rfl

theorem rwConfined_laneGetGenProg (R W : Set ℕ) (s : Memory.State) (d : (ℕ × ℕ) × ℕ) :
    Memory.RWConfined R W s (laneGetGenProg d) := by
  rcases d with ⟨⟨W, word⟩, j⟩
  rw [laneGetGenProg_eq_pure]
  exact Memory.RWConfined.pure _

theorem realizesBounded_laneGetGen :
    RealizesBounded .exact laneGetGenProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((W, _), j) _ => W < w ∧ Fits w (j * W))
      (fun _ _ => 0) := by
  realize <;> first | exact Nat.one_shiftLeft _ ▸ Nat.two_pow_pos _ | fits [h.1, h.2]

/-- Parameter-free `wordTakeLow` (`d = ((W, j), word)`). -/
@[expose] def wordTakeLowGenProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((W, j), word) => do
    let sh ← pure (j * W)
    let msk ← pure ((1 <<< sh) - 1)
    pure (word &&& msk)

private theorem wordTakeLowGenProg_eq_pure (W j word : ℕ) :
    wordTakeLowGenProg ((W, j), word) = pure (wordTakeLow W j word) := by
  simp only [wordTakeLowGenProg, pure_bind, Nat.one_shiftLeft]
  rfl

@[simp]
private theorem clientResult_wordTakeLowGenProg (W j word : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (wordTakeLowGenProg ((W, j), word)) =
      wordTakeLow W j word := by
  rw [wordTakeLowGenProg_eq_pure, StateTransitionSpec.clientResult_pure]

private theorem realizesBounded_wordTakeLowGen :
    RealizesBounded .exact wordTakeLowGenProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((W, j), _) _ => j * W < w)
      (fun _ _ => 0) := by
  realize <;> (rcases d with ⟨⟨W, j⟩, _⟩; dsimp only at h ⊢) <;>
    first | exact Nat.one_shiftLeft _ ▸ Nat.two_pow_pos _ | fits

/-- Parameter-free `wordDropLow` (`d = ((W, j), word)`). -/
@[expose] def wordDropLowGenProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((W, j), word) => do
    let sh ← pure (j * W)
    pure (word >>> sh)

private theorem wordDropLowGenProg_eq_pure (W j word : ℕ) :
    wordDropLowGenProg ((W, j), word) = pure (wordDropLow W j word) :=
  rfl

@[simp]
private theorem clientResult_wordDropLowGenProg (W j word : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (wordDropLowGenProg ((W, j), word)) = wordDropLow W j word :=
  rfl

private theorem realizesBounded_wordDropLowGen :
    RealizesBounded .exact wordDropLowGenProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((W, j), _) _ => Fits w (j * W))
      (fun _ _ => 0) := by
  realize
  exact h

/-- Parameter-free `wordInsertAt` (`d = (((W, j), v), word)`). -/
@[expose] def wordInsertAtGenProg : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((W, j), v), word) => do
    let sh ← pure (j * W)
    let low ← pure (word &&& ((1 <<< sh) - 1))
    let hi ← pure (word >>> sh)
    pure (low + ((v + (hi <<< W)) <<< sh))

theorem wordInsertAtGenProg_eq_pure (W j v word : ℕ) :
    wordInsertAtGenProg (((W, j), v), word) = pure (wordInsertAt W j v word) := by
  simp only [wordInsertAtGenProg, pure_bind, Nat.one_shiftLeft]
  rfl

@[simp]
theorem clientResult_wordInsertAtGenProg (W j v word : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (wordInsertAtGenProg (((W, j), v), word)) =
      wordInsertAt W j v word := by
  rw [wordInsertAtGenProg_eq_pure, StateTransitionSpec.clientResult_pure]

theorem clientState_wordInsertAtGenProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (wordInsertAtGenProg d) = s := rfl

@[simp]
theorem memoryCost_wordInsertAtGenProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (wordInsertAtGenProg d) s = 0 := rfl

theorem rwConfined_wordInsertAtGenProg (R W : Set ℕ) (s : Memory.State)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.RWConfined R W s (wordInsertAtGenProg d) := by
  rcases d with ⟨⟨⟨W0, j⟩, v⟩, word⟩
  rw [wordInsertAtGenProg_eq_pure]
  exact Memory.RWConfined.pure _

theorem realizesBounded_wordInsertAtGen :
    RealizesBounded .exact wordInsertAtGenProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (((W, j), v), word) _ => ∃ m, j ≤ m ∧ (m + 1) * W < w ∧
        v < 2 ^ W ∧ word < 2 ^ (m * W))
      (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨⟨⟨W, j⟩, v⟩, word⟩
    obtain ⟨m, hj, hmW, hv, hword⟩ := h
    dsimp only at *
    have hsh : j * W < w := by stride_omega
    simp only [Fits, Nat.one_shiftLeft]
  · exact hsh.trans Nat.lt_two_pow_self
  · exact Nat.two_pow_pos _
  · exact Nat.pow_lt_pow_right (by decide) hsh
  · exact (wordInsertAt_lt hj hv hword).trans (Nat.pow_lt_pow_right (by decide) hmW)

/-- Parameter-free `wordDeleteAt` (`d = ((W, j), word)`). -/
@[expose] def wordDeleteAtGenProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((W, j), word) => do
    let sh ← pure (j * W)
    let sh1 ← pure ((j + 1) * W)
    let low ← pure (word &&& ((1 <<< sh) - 1))
    pure (low + ((word >>> sh1) <<< sh))

/-- Pure reduction of `wordDeleteAtGenProg` to `pure (wordDeleteAt W j word)`. -/
theorem wordDeleteAtGenProg_eq_pure (W j word : ℕ) :
    wordDeleteAtGenProg ((W, j), word) = pure (wordDeleteAt W j word) := by
  simp only [wordDeleteAtGenProg, pure_bind, Nat.one_shiftLeft]
  rfl

@[simp]
theorem clientResult_wordDeleteAtGenProg (W j word : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (wordDeleteAtGenProg ((W, j), word)) =
      wordDeleteAt W j word := by
  rw [wordDeleteAtGenProg_eq_pure, StateTransitionSpec.clientResult_pure]

theorem clientState_wordDeleteAtGenProg (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (wordDeleteAtGenProg d) = s := rfl

@[simp]
theorem memoryCost_wordDeleteAtGenProg (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (wordDeleteAtGenProg d) s = 0 := rfl

theorem rwConfined_wordDeleteAtGenProg (R W : Set ℕ) (s : Memory.State)
    (d : (ℕ × ℕ) × ℕ) : Memory.RWConfined R W s (wordDeleteAtGenProg d) := by
  rcases d with ⟨⟨W0, j⟩, word⟩
  exact Memory.RWConfined.pure _

theorem realizesBounded_wordDeleteAtGen :
    RealizesBounded .exact wordDeleteAtGenProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((W, j), word) _ => ∃ m, 0 < W ∧ j ≤ m ∧ (m + 1) * W < w ∧
        word < 2 ^ ((m + 1) * W))
      (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨⟨W, j⟩, word⟩
    obtain ⟨m, hW, hj, hmW, hword⟩ := h
    dsimp only at *
    have hsh1 : (j + 1) * W < w := by stride_omega
    have hsh : j * W < w := by stride_omega
    first
    | exact Nat.one_shiftLeft _ ▸ Nat.two_pow_pos _
    | fits [Nat.le_mul_of_pos_right (j + 1) hW]
    | (simp only [Nat.one_shiftLeft]
       exact (wordDeleteAt_lt hj hword).trans (Nat.pow_lt_pow_right (by decide) (by stride_omega)))

/-- Parameter-free `wordUpdateAt` (`d = (((W, j), v), word)`). -/
@[expose] def wordUpdateAtGenProg : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((W, j), v), word) => do
    let sh ← pure (j * W)
    let sh1 ← pure ((j + 1) * W)
    let low ← pure (word &&& ((1 <<< sh) - 1))
    let hi ← pure (word >>> sh1)
    pure (low + ((v + (hi <<< W)) <<< sh))

theorem wordUpdateAtGenProg_eq_pure (W j v word : ℕ) :
    wordUpdateAtGenProg (((W, j), v), word) = pure (wordUpdateAt W j v word) := by
  simp only [wordUpdateAtGenProg, pure_bind, Nat.one_shiftLeft]
  rfl

@[simp]
theorem clientResult_wordUpdateAtGenProg (W j v word : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (wordUpdateAtGenProg (((W, j), v), word)) =
      wordUpdateAt W j v word := by
  rw [wordUpdateAtGenProg_eq_pure, StateTransitionSpec.clientResult_pure]

theorem clientState_wordUpdateAtGenProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (wordUpdateAtGenProg d) = s := rfl

@[simp]
theorem memoryCost_wordUpdateAtGenProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (wordUpdateAtGenProg d) s = 0 := rfl

theorem rwConfined_wordUpdateAtGenProg (R W : Set ℕ) (s : Memory.State)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.RWConfined R W s (wordUpdateAtGenProg d) := by
  rcases d with ⟨⟨⟨W0, j⟩, v⟩, word⟩
  rw [wordUpdateAtGenProg_eq_pure]
  exact Memory.RWConfined.pure _

theorem realizesBounded_wordUpdateAtGen :
    RealizesBounded .exact wordUpdateAtGenProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (((W, j), v), word) _ => ∃ m, 0 < W ∧ j < m ∧ m * W < w ∧
        v < 2 ^ W ∧ word < 2 ^ (m * W))
      (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨⟨⟨W, j⟩, v⟩, word⟩
    dsimp only at *
    obtain ⟨m, hW, hj, hmW, hv, hword⟩ := h
    have hsh1 : (j + 1) * W < w := by stride_omega
    have hsh : j * W < w := by stride_omega
    first
    | exact Nat.one_shiftLeft _ ▸ Nat.two_pow_pos _
    | fits [Nat.le_mul_of_pos_right (j + 1) hW]
    | (simp only [Nat.one_shiftLeft]
       exact (wordUpdateAt_lt hj hv hword).trans (Nat.pow_lt_pow_right (by decide) hmW))

/-- Borrow-free subtraction definedness and upper bound for `swarRank`. -/
theorem swarRank_lhs_bounds {fpBits m q keysWord : ℕ}
    (hq : q ≤ 2 ^ fpBits) (hkw : keysWord < 2 ^ (m * (fpBits + 2)))
    (hlanes : ∀ j < m, laneGet (fpBits + 2) keysWord j < 2 ^ fpBits) :
    let W := fpBits + 2
    let onesM := swarOnes W m
    keysWord + onesM ≤ (2 ^ fpBits + q) * onesM ∧
      (2 ^ fpBits + q) * onesM < 2 ^ (m * W) := by
  set W := fpBits + 2
  have hW : 1 ≤ W := by omega
  have hW_pos : 0 < W := by omega
  have hkw_sum := word_eq_sum_laneGet hW_pos hkw
  have hones := swarOnes_eq_sum hW m
  refine ⟨?_, ?_⟩
  · rw [hkw_sum, hones, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hk := hlanes j (mem_range.mp hj)
    calc laneGet W keysWord j * 2 ^ (j * W) + 2 ^ (j * W)
        = (laneGet W keysWord j + 1) * 2 ^ (j * W) := by ring
      _ ≤ (2 ^ fpBits + q) * 2 ^ (j * W) := Nat.mul_le_mul_right _ (by omega)
  · have h2W : 2 ^ fpBits + q ≤ 2 ^ W - 1 := by
      dsimp only [W]
      rw [Nat.pow_add]
      have : 0 < 2 ^ fpBits := Nat.two_pow_pos fpBits
      omega
    calc (2 ^ fpBits + q) * swarOnes W m
        ≤ (2 ^ W - 1) * ((2 ^ (m * W) - 1) / (2 ^ W - 1)) := Nat.mul_le_mul_right _ h2W
      _ ≤ 2 ^ (m * W) - 1 := Nat.mul_div_le _ _
      _ < 2 ^ (m * W) := Nat.sub_lt (Nat.two_pow_pos _) one_pos

/-- Scalar-parameterized SWAR rank (`d = ((fp, t), ((m, q), kw))`), computing
`swarRank fp (2 * t) m q kw`. -/
@[expose] def swarRankScalarProg : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | ((fp, t), ((m, q), kw)) => do
    let wK ← pure (fp + 2)
    let pF ← pure (1 <<< fp)
    let mK ← pure ((1 <<< wK) - 1)
    let cap ← pure (2 * t)
    let cW ← pure (cap * wK)
    let oC ← pure (((1 <<< cW) - 1) / mK)
    let mW ← pure (m * wK)
    let oM ← pure (((1 <<< mW) - 1) / mK)
    let lhs ← pure ((pF + q) * oM)
    let rhs ← pure (kw + oM)
    let ltm ← pure (((lhs - rhs) >>> fp) &&& oM)
    let pr ← pure (ltm * oC)
    let sh ← pure ((cap - 1) * wK)
    pure ((pr >>> sh) &&& mK)

theorem swarRankScalarProg_eq_pure (fp t m q kw : ℕ) :
    swarRankScalarProg ((fp, t), ((m, q), kw)) = pure (swarRank fp (2 * t) m q kw) := by
  simp only [swarRankScalarProg, pure_bind, Nat.one_shiftLeft]
  rfl

@[simp]
theorem clientResult_swarRankScalarProg (fp t m q kw : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (swarRankScalarProg ((fp, t), ((m, q), kw))) =
      swarRank fp (2 * t) m q kw := by
  rw [swarRankScalarProg_eq_pure, StateTransitionSpec.clientResult_pure]

theorem clientState_swarRankScalarProg (d : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (swarRankScalarProg d) = s := rfl

@[simp]
theorem memoryCost_swarRankScalarProg (d : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) (s : Memory.State) :
    memoryCost (swarRankScalarProg d) s = 0 := rfl

theorem rwConfined_swarRankScalarProg (R W : Set ℕ) (s : Memory.State)
    (d : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) :
    Memory.RWConfined R W s (swarRankScalarProg d) := by
  rcases d with ⟨⟨fp, t⟩, ⟨⟨m, q⟩, kw⟩⟩
  rw [swarRankScalarProg_eq_pure]
  exact Memory.RWConfined.pure _

theorem realizesBounded_swarRankScalar :
    RealizesBounded .exact swarRankScalarProg
      (encode (α := (ℕ × ℕ) × ((ℕ × ℕ) × ℕ))) (encode (α := ℕ))
      (fun w ((fp, t), ((m, q), kw)) _ => 2 ≤ t ∧ 4 * t * (fp + 2) ≤ w ∧ m < 2 * t ∧
        q < 2 ^ fp ∧ kw < 2 ^ (m * (fp + 2)) ∧ ∀ j < m, laneGet (fp + 2) kw j < 2 ^ fp)
      (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨⟨fp, t⟩, ⟨⟨m, q⟩, kw⟩⟩
    dsimp only at h ⊢
    obtain ⟨ht, hw_le, hm, hq, hkw, hlanes⟩ := h
    have h2t_lt : 2 * t * (fp + 2) < w := by stride_omega
    have hwK_lt : fp + 2 < w :=
      (Nat.le_mul_of_pos_left (fp + 2) (by omega : 0 < 2 * t)).trans_lt h2t_lt
    have hmW : m * (fp + 2) < w := by stride_omega
    have hconv : (4 * t - 1) * (fp + 2) < w := by stride_omega
    have hpow4 : 4 ≤ 2 ^ (fp + 2) := by
      rw [Nat.pow_add]
      have := Nat.two_pow_pos fp
      omega
    have hfpq_lt : 2 ^ fp + q < 2 ^ w := by
      have h1 : 2 ^ fp + q < 2 ^ (fp + 2) := by
        rw [Nat.pow_add]
        omega
      exact h1.trans (Nat.pow_lt_pow_right (by decide) hwK_lt)
    have hones := swarRank_lhs_bounds hq.le hkw hlanes
    try simp only [Nat.one_shiftLeft]
    first
    | exact Nat.two_pow_pos _
    | exact (by omega : 1 ≤ 2 * t)
    | exact hfpq_lt
    | exact Nat.pow_lt_pow_right (by decide) (by omega : fp < w)
    | exact Nat.pow_lt_pow_right (by decide) hwK_lt
    | exact Nat.pow_lt_pow_right (by decide) h2t_lt
    | exact Nat.pow_lt_pow_right (by decide) hmW
    | exact (by omega : 2 ^ (fp + 2) - 1 ≠ 0)
    | exact (by fits [hw_le])
    | exact hones.2.trans (Nat.pow_lt_pow_right (by decide) hmW)
    | exact hones.1
    | exact (ltMask_mul_swarOnes_lt_two_pow (fpBits := fp) (capLanes := 2 * t) (q := q)
        (keysWord := kw) hm).trans (Nat.pow_lt_pow_right (by decide) (by
        convert hconv using 2
        omega))

/-- Scalar-parameterized `splitFullNode` (`d = (((wK, wV), t), nd)`), returning
`(left, (sep, right))`. -/
@[expose] def splitFullNodeScalarProg :
    ((ℕ × ℕ) × ℕ) × BTreeNode → Memory.Prog (BTreeNode × (ℕ × BTreeNode))
  | (((wK, wV), t), nd) => do
    let tm1 ← pure (t - 1)
    let sep ← laneGetGenProg ((wK, nd.keysWord), tm1)
    let isLf ← pure (nd.metaWord % 2)
    let z1 ← pure 1
    if isLf = z1 then do
      let lMeta ← pure (1 + 2 * t)
      let lKeys ← wordTakeLowGenProg ((wK, t), nd.keysWord)
      let lVals ← wordTakeLowGenProg ((wV, t), nd.valsWord)
      let rMeta ← pure (1 + 2 * tm1)
      let rKeys ← wordDropLowGenProg ((wK, t), nd.keysWord)
      let rVals ← wordDropLowGenProg ((wV, t), nd.valsWord)
      pure (⟨lMeta, lKeys, lVals⟩, (sep, ⟨rMeta, rKeys, rVals⟩))
    else do
      let lMeta ← pure (2 * tm1)
      let lKeys ← wordTakeLowGenProg ((wK, tm1), nd.keysWord)
      let lVals ← wordTakeLowGenProg ((wV, t), nd.valsWord)
      let rMeta ← pure (2 * tm1)
      let rKeys ← wordDropLowGenProg ((wK, t), nd.keysWord)
      let rVals ← wordDropLowGenProg ((wV, t), nd.valsWord)
      pure (⟨lMeta, lKeys, lVals⟩, (sep, ⟨rMeta, rKeys, rVals⟩))

theorem splitFullNodeScalarProg_eq_pure (fp wV t : ℕ) (nd : BTreeNode) :
    let o := splitFullNode fp wV t nd
    splitFullNodeScalarProg (((fp + 2, wV), t), nd) = pure (o.left, (o.sep, o.right)) := by
  have hmod : (nd.metaWord % 2 = 1) ↔ (metaIsLeaf nd.metaWord = true) := by
    rcases Nat.mod_two_eq_zero_or_one nd.metaWord with h | h <;> simp [metaIsLeaf, h]
  unfold splitFullNodeScalarProg splitFullNode
  simp only [pure_bind, laneGetGenProg_eq_pure, wordTakeLowGenProg_eq_pure,
    wordDropLowGenProg_eq_pure]
  cases h : metaIsLeaf nd.metaWord <;>
    simp [hmod, h, mkNodeMeta]

@[simp]
theorem clientResult_splitFullNodeScalarProg (fp wV t : ℕ) (nd : BTreeNode) (s : Memory.State) :
    let o := splitFullNode fp wV t nd
    (Memory.spec 0).clientResult s (splitFullNodeScalarProg (((fp + 2, wV), t), nd)) =
      (o.left, (o.sep, o.right)) := by
  rw [splitFullNodeScalarProg_eq_pure, StateTransitionSpec.clientResult_pure]

theorem clientState_splitFullNodeScalarProg (d : ((ℕ × ℕ) × ℕ) × BTreeNode) (s : Memory.State) :
    (Memory.spec 0).clientState s (splitFullNodeScalarProg d) = s := by
  rcases d with ⟨⟨⟨wK, wV⟩, t⟩, nd⟩
  unfold splitFullNodeScalarProg
  simp only [pure_bind, laneGetGenProg_eq_pure]
  split_ifs <;> rfl

@[simp]
theorem memoryCost_splitFullNodeScalarProg (d : ((ℕ × ℕ) × ℕ) × BTreeNode) (s : Memory.State) :
    memoryCost (splitFullNodeScalarProg d) s = 0 := by
  rcases d with ⟨⟨⟨wK, wV⟩, t⟩, nd⟩
  unfold splitFullNodeScalarProg
  simp only [pure_bind, laneGetGenProg_eq_pure]
  split_ifs <;> rfl

theorem rwConfined_splitFullNodeScalarProg (R W : Set ℕ) (s : Memory.State)
    (d : ((ℕ × ℕ) × ℕ) × BTreeNode) :
    Memory.RWConfined R W s (splitFullNodeScalarProg d) := by
  rcases d with ⟨⟨⟨wK, wV⟩, t⟩, nd⟩
  unfold splitFullNodeScalarProg
  simp only [pure_bind, laneGetGenProg_eq_pure]
  split_ifs <;> exact Memory.RWConfined.pure _

theorem realizesBounded_splitFullNodeScalar :
    RealizesBounded .exact splitFullNodeScalarProg
      (encode (α := ((ℕ × ℕ) × ℕ) × BTreeNode))
      (encode (α := BTreeNode × (ℕ × BTreeNode)))
      (fun w (((wK, wV), t), _) _ => 2 ≤ t ∧ 2 ≤ wK ∧ 2 * t * wK < w ∧ 2 * t * wV < w)
      (fun _ _ => 0) := by
  realize [realizesBounded_laneGetGen, realizesBounded_wordTakeLowGen,
    realizesBounded_wordDropLowGen]
  all_goals
    rcases d with ⟨⟨⟨wK, wV⟩, t⟩, nd⟩
    dsimp only at h ⊢
    obtain ⟨ht2, hwK2, hkw_lt, hvw_lt⟩ := h
    have hwK_lt : wK < w := (Nat.le_mul_of_pos_left wK (by omega : 0 < 2 * t)).trans_lt hkw_lt
    have h1_2t_lt : 1 + 2 * t < w := by
      have : 2 * t * 2 ≤ 2 * t * wK := by stride_omega
      omega
    stride_omega

/-! ## Section 3: Packed B+-Tree Slice Header Reset Primitive -/

/-- Arithmetic fit and packed-array safety bounds for bucket-metadata accesses under
`WhpLargeEnvGen`. -/
private theorem bktMeta_realize_bounds {w base : ℕ} {cp : WhpCoreParams}
    (henv : WhpLargeEnvGen w cp base) :
    (∀ x ≤ 16 * wpM cp, Fits w x) ∧
    (∀ idx < 16 * wpM cp,
      ∃ N, w = wpW cp ∧ 0 < w ∧ wpGlobalPtrBits cp ≤ w ∧ idx < N ∧
        Fits w (base + wpOffBktMeta cp + packedWords N (wpGlobalPtrBits cp) w)) := by
  obtain ⟨c, U, V, w₀, n_max, he, rfl⟩ := henv
  have hth := he.2.2.2.1
  simp only [wp_large_M hth, wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth]
  exact ⟨fun _ hx => he.fits_of_le_n_max (hx.trans (sixteen_mul_numBuckets_le_n_max hth)),
    fun _ hidx => he.bktMeta_safe hidx⟩

/-- Reset slice `sIdx = d.2` to `zeroBTreeSlice` (`alloc := 0`, `root := 0`). -/
@[expose] def resetBTreeSliceGenProg : (WhpCoreParams × ℕ) × ℕ → Memory.Prog Unit
  | ((cp, base), sIdx) => do
    let b ← pure (sIdx / 3)
    let role ← pure (sIdx % 3)
    let idxAlloc ← pure (16 * b + 10 + 2 * role)
    let idxRoot ← pure (16 * b + 11 + 2 * role)
    let z0 ← pure 0
    writePackedGenProg ((((base, wpOffBktMeta cp),
      (wpGlobalPtrBits cp, wpW cp)), idxAlloc), z0)
    writePackedGenProg ((((base, wpOffBktMeta cp),
      (wpGlobalPtrBits cp, wpW cp)), idxRoot), z0)

/-- Node `v` of B-tree slice `sIdx` indexes inside the packed node arrays. -/
private theorem sliceNodeIdx_lt {n_max sIdx v : ℕ} (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hv : v < nSliceWhp n_max) : sIdx * nSliceWhp n_max + v < totalBTreeNodesWhp n_max :=
  calc sIdx * nSliceWhp n_max + v < (sIdx + 1) * nSliceWhp n_max := by
        rw [Nat.add_one_mul]; omega
    _ ≤ totalBTreeNodesWhp n_max := Nat.mul_le_mul_right _ hsIdx

theorem resetBTreeSliceGenProg_spec {c U V w n_max base sIdx : ℕ}
    {s : Memory.State} (hth : whpThreshold c ≤ n_max) (hw : 0 < w)
    (hnU : n_max ≤ U) (hU : Fits w U)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max) :
    let prog := resetBTreeSliceGenProg ((mkWhpCoreParams c U V w n_max, base), sIdx)
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 8 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    BTreeSliceMemRep base c U V w n_max sIdx zeroBTreeSlice s'.mem ∧
    (∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl',
      BTreeSliceMemRep base c U V w n_max sIdx' sl' s.mem →
      BTreeSliceMemRep base c U V w n_max sIdx' sl' s'.mem) ∧
    (∀ idx < 16 * numBucketsWhp n_max,
      idx ≠ 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3) →
      idx ≠ 16 * (sIdx / 3) + 11 + 2 * (sIdx % 3) →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx) ∧
    (∀ a, a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a →
      s'.mem a = s.mem a) := by
  have hch := largeOffsetChain c U V w n_max
  have hba_le : base + offBktMeta c U V w n_max +
      packedWords (16 * numBucketsWhp n_max) (globalPtrBits n_max) w ≤
      base + largeSpaceWhp c U V w n_max := by omega
  have hgk : globalPtrBits n_max ≤ w := globalPtrBits_le_w hnU hU
  have h0_lt : 0 < 2 ^ globalPtrBits n_max := Nat.two_pow_pos _
  set idxA := 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3)
  set idxR := 16 * (sIdx / 3) + 11 + 2 * (sIdx % 3)
  have hidxA : idxA < 16 * numBucketsWhp n_max := by omega
  have hidxR : idxR < 16 * numBucketsWhp n_max := by omega
  have hAR_ne : idxA ≠ idxR := by omega
  unfold resetBTreeSliceGenProg
  simp only [wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth, pure_bind]
  set mem₁ := writePacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idxA 0
  set mem₂ := writePacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w mem₁ idxR 0
  have hs'_eq : (Memory.spec 0).clientState s
      (writePackedGenProg ((((base, offBktMeta c U V w n_max), (globalPtrBits n_max, w)), idxA), 0)
        >>= fun _ => writePackedGenProg
          ((((base, offBktMeta c U V w n_max), (globalPtrBits n_max, w)), idxR), 0)) =
      { mem := mem₂, frontier := s.frontier } := rfl
  have hout : ∀ a, a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a →
      mem₂ a = s.mem a := fun a ha =>
    (writePacked_outside hw _ hidxR _ (by omega)).trans
      (writePacked_outside hw _ hidxA _ (by omega))
  have hother_bm : ∀ idx < 16 * numBucketsWhp n_max, idx ≠ idxA → idx ≠ idxR →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w mem₂ idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx :=
    fun idx _ h1 h2 =>
      (readPacked_writePacked_of_ne hw mem₁ h2 0).trans
        (readPacked_writePacked_of_ne hw s.mem h1 0)
  refine ⟨rfl, rfl, ?_, ?_, ?_, hother_bm, hout⟩
  · exact validProg_bind (validProg_writePacked hw hgk hidxA hba_le)
      (validProg_writePacked hw hgk hidxR hba_le)
  · rw [hs'_eq]
    refine ⟨Nat.zero_le _, ?_, readPacked_writePacked_self _ _ _ mem₁ idxR h0_lt,
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
    exact (readPacked_writePacked_of_ne hw mem₁ hAR_ne 0).trans
      (readPacked_writePacked_self _ _ _ s.mem idxA h0_lt)
  · intro sIdx' hsIdx' hne sl' hrep'
    rw [hs'_eq]
    refine ⟨hrep'.1,
      (hother_bm _ (by omega) (by omega) (by omega)).trans hrep'.2.1,
      (hother_bm _ (by omega) (by omega) (by omega)).trans hrep'.2.2.1,
      fun u hu => ?_⟩
    have hidx_n := sliceNodeIdx_lt hsIdx' (hu.trans_le hrep'.1)
    exact ⟨(readPacked_congr hw (hidx := hidx_n) fun a ⟨ha1, _⟩ => hout a (Or.inr (by omega))).trans
        (hrep'.2.2.2 u hu).1,
      (readPacked_congr hw (hidx := hidx_n) fun a ⟨ha1, _⟩ => hout a (Or.inr (by omega))).trans
        (hrep'.2.2.2 u hu).2.1,
      (readPacked_congr hw (hidx := hidx_n) fun a ⟨ha1, _⟩ => hout a (Or.inr (by omega))).trans
        (hrep'.2.2.2 u hu).2.2⟩

private theorem realizesBounded_resetBTreeSliceGen :
    RealizesBounded .exact resetBTreeSliceGenProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((cp, base), sIdx) _ => WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp)
      (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen]
  all_goals
    obtain ⟨hfits, hsafe⟩ := bktMeta_realize_bounds h.1
    have hsIdx := h.2
    first | decide | exact hfits _ (by omega) | exact hsafe _ (by omega)

theorem realizes_resetBTreeSliceGen :
    Realizes .exact resetBTreeSliceGenProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((cp, base), sIdx) _ => WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp)
      (fun _ _ => 0) :=
  realizesBounded_resetBTreeSliceGen.toRealizes

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
