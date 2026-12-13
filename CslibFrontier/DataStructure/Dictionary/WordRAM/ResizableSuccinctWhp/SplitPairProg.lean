/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PairStreamProg
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.ValidProg

/-!
# Split 2-Slice Pair Streams and Batched Split-Pair Sliding (`SplitPairProg`)

This module is an **intermediate building block toward `#3167` and `#5356`**, defining split
2-slice `(q_bits, v_bits)` pair streams (`SplitPairCfg`, `splitPairRead`, `splitPair_word_lt`)
and parameter-free (`¬ReadsWidth`) `RealizesBounded .exact` batched Phase 1 / Phase 3 split-pair
sliding (`slideUpBatchProg`, `slideDownBatchProg`) across `V ≤ 2 ^ w` (including `V = 2 ^ w`); full
deamortized migration phases and top-level dynamic dictionary operations remain open under `#3167`
and `#5356`.

All definitions and theorems in this module are **original** Word-RAM `Memory.Prog` adaptations,
motivated by [Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA
2024][BenderFarachColtonKuszmaulKuszmaul2024].

Each batched routine (`slideUpBatchProg`, `slideDownBatchProg`) is certified with
`RealizesBounded .exact` (`¬ReadsWidth`) via `RealizesBounded.iterate₀` and specified via
`Memory.FramedTriple` and `Memory.FramedTriple.iterate`, yielding admissibility (`ValidHistory`),
exact frame preservation (`Memory.Modifies`), frontier invariance, `Memory.WellFormed` propagation,
and a worst-case memory cost bound of at most `12 * fuel` memory operations.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SplitPairCfg`, `encSplitPairCfg`,
  `SplitPairCfg.Valid`: `word_enc_structure`-encoded split-pair stream configuration and bit-width,
  separation, and frontier validity predicate.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.splitPairRead`: logical pair read
  across the low (`< s_split`) and high (`≥ s_split`) pair streams.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.slideUpBatchProg`,
  `slideDownBatchProg`: batched Phase 1 upward and Phase 3 downward pair-slide programs.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.splitPair_word_lt`,
  `pair_eq_of_writePair_outside`: strict word disjointness and cross-stream preservation laws
  across low and high pair streams.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slideUpBatch`,
  `slideUpBatchProg_spec`: frontier-bounded realization and `Memory.FramedTriple` specification for
  `slideUpBatchProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slideDownBatch`,
  `slideDownBatchProg_spec`: frontier-bounded realization and `Memory.FramedTriple` specification
  for `slideDownBatchProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made
  Simple*][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: Split 2-Slice `(q_bits, v_bits)` Pair Stream and Validity -/

/-- Strict split-pair word disjointness: whenever `0 < w`, `q_lo + v_lo ≤ q_hi + v_hi`,
`A_lo + 2 ≤ A_hi`, and `idx < idx'`, every word accessed by slot `idx` at `(A_lo, q_lo, v_lo)`
lies strictly below every word accessed by slot `idx'` at `(A_hi, q_hi, v_hi)`, across all
`V ≤ 2 ^ w` (including `V = 2 ^ w`). -/
theorem splitPair_word_lt {A_lo q_lo v_lo A_hi q_hi v_hi w idx idx' : ℕ}
    (hw : 0 < w) (hsum : q_lo + v_lo ≤ q_hi + v_hi) (hA : A_lo + 2 ≤ A_hi)
    (hidx : idx < idx') :
    A_lo + wOffV q_lo v_lo w idx + 1 < A_hi + wOffQ q_hi v_hi w idx' := by
  have hbit : idx * (q_lo + v_lo) + q_lo ≤ idx' * (q_hi + v_hi) := by
    calc idx * (q_lo + v_lo) + q_lo
        ≤ idx * (q_lo + v_lo) + (q_lo + v_lo) := Nat.add_le_add_left (Nat.le_add_right _ _) _
      _ = (idx + 1) * (q_lo + v_lo) := by ring
      _ ≤ idx' * (q_lo + v_lo) := Nat.mul_le_mul_right _ hidx
      _ ≤ idx' * (q_hi + v_hi) := Nat.mul_le_mul_left _ hsum
  have hdiv := Nat.div_le_div_right (c := w) hbit
  rw [← wOffV_mul_add_bOffV, Nat.mul_comm _ w, Nat.mul_add_div hw,
    Nat.div_eq_of_lt (bOffV_lt hw), add_zero, ← wOffQ_eq_div hw] at hdiv
  omega

/-- Named configuration for a 2-slice `(qBits, vBits)` split pair stream. -/
structure SplitPairCfg where
  /-- Base word address of the low (`< s_split`) pair slice. -/
  baseLo : ℕ
  /-- Quotient bit-width in the low pair slice. -/
  qBitsLo : ℕ
  /-- Value bit-width in the low pair slice. -/
  vBitsLo : ℕ
  /-- Base word address of the high (`≥ s_split`) pair slice. -/
  baseHi : ℕ
  /-- Quotient bit-width in the high pair slice. -/
  qBitsHi : ℕ
  /-- Value bit-width in the high pair slice. -/
  vBitsHi : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ

/-- Faithful 7-word register encoding of `SplitPairCfg`: slot 0 `baseLo`, slot 1 `qBitsLo`,
slot 2 `vBitsLo`, slot 3 `baseHi`, slot 4 `qBitsHi`, slot 5 `vBitsHi`, slot 6 `w`. -/
word_enc_structure encSplitPairCfg : SplitPairCfg where
  baseLo : wordWords, qBitsLo : wordWords, vBitsLo : wordWords,
  baseHi : wordWords, qBitsHi : wordWords, vBitsHi : wordWords, w : wordWords

instance : WordEncoding SplitPairCfg := ⟨7, encSplitPairCfg⟩

/-- Read `(q, v)` from a split 2-slice pair stream at `s_split`. -/
@[expose] def splitPairRead (cfg : SplitPairCfg) (s_split : ℕ) (mem : ℕ → ℕ) (idx : ℕ) :
    ℕ × ℕ :=
  if idx < s_split then
    (pairQuotAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem idx,
      pairValAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem idx)
  else
    (pairQuotAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem idx,
      pairValAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem idx)

private def slideUpPair (cfg : SplitPairCfg) (s_split : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let q := pairQuotAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem (s_split - 1)
  let v := pairValAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem (s_split - 1)
  writePair cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem (s_split - 1) q v

private def slideDownPair (cfg : SplitPairCfg) (s_split : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let q := pairQuotAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem s_split
  let v := pairValAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem s_split
  writePair cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem s_split q v

/-- Writing `(q, v)` to slot `d₂` at `(b₂, q₂, v₂)` preserves `(pairQuotAt, pairValAt)` at
slot `d₁` of `(b₁, q₁, v₁)` whenever their accessed word intervals are disjoint. -/
theorem pair_eq_of_writePair_outside {b₁ q₁ v₁ b₂ q₂ v₂ w d₁ d₂ q v : ℕ} (mem : ℕ → ℕ)
    (hdisj : b₁ + wOffV q₁ v₁ w d₁ + 1 < b₂ + wOffQ q₂ v₂ w d₂ ∨
      b₂ + wOffV q₂ v₂ w d₂ + 1 < b₁ + wOffQ q₁ v₁ w d₁) :
    (pairQuotAt b₁ q₁ v₁ w (writePair b₂ q₂ v₂ w mem d₂ q v) d₁,
      pairValAt b₁ q₁ v₁ w (writePair b₂ q₂ v₂ w mem d₂ q v) d₁) =
    (pairQuotAt b₁ q₁ v₁ w mem d₁, pairValAt b₁ q₁ v₁ w mem d₁) := by
  have hle₁ : wOffQ q₁ v₁ w d₁ ≤ wOffV q₁ v₁ w d₁ := Nat.le_add_right _ _
  have hstep : ∀ wOff bOff k, wOffQ q₁ v₁ w d₁ ≤ wOff → wOff ≤ wOffV q₁ v₁ w d₁ →
      readBitSlice b₁ wOff bOff k w (writePair b₂ q₂ v₂ w mem d₂ q v) =
        readBitSlice b₁ wOff bOff k w mem := fun wOff bOff k hlo hhi => by
    rcases hdisj with h | h
    · exact readBitSlice_congr (writePair_apply_of_outside mem (Or.inl (by omega)))
        (writePair_apply_of_outside mem (Or.inl (by omega)))
    · exact readBitSlice_congr (writePair_apply_of_outside mem (Or.inr (by omega)))
        (writePair_apply_of_outside mem (Or.inr (by omega)))
  exact Prod.ext (hstep _ _ _ le_rfl hle₁) (hstep _ _ _ hle₁ le_rfl)

private theorem splitPair_slideUpPair {cfg : SplitPairCfg} {s_split : ℕ}
    (hw : 0 < cfg.w) (hq_le : cfg.qBitsLo ≤ cfg.qBitsHi) (hv_le : cfg.vBitsLo ≤ cfg.vBitsHi)
    (hA : cfg.baseLo + 2 ≤ cfg.baseHi) (hs : 0 < s_split)
    (mem : ℕ → ℕ) (idx : ℕ) :
    splitPairRead cfg (s_split - 1) (slideUpPair cfg s_split mem) idx =
      splitPairRead cfg s_split mem idx := by
  have hsum : cfg.qBitsLo + cfg.vBitsLo ≤ cfg.qBitsHi + cfg.vBitsHi := Nat.add_le_add hq_le hv_le
  unfold splitPairRead slideUpPair
  dsimp only
  by_cases hlt : idx < s_split - 1
  · have hlt' : idx < s_split := by omega
    rw [ite_eq_left hlt, ite_eq_left hlt']
    exact pair_eq_of_writePair_outside mem (Or.inl (splitPair_word_lt hw hsum hA hlt))
  · by_cases heq : idx = s_split - 1
    · subst idx
      have hlt' : s_split - 1 < s_split := by omega
      rw [ite_eq_right (lt_irrefl _), ite_eq_left hlt']
      have hq_lt : pairQuotAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem (s_split - 1) <
          2 ^ cfg.qBitsHi :=
        (pairQuotAt_lt ..).trans_le (Nat.pow_le_pow_right (by decide) hq_le)
      have hv_lt : pairValAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w mem (s_split - 1) <
          2 ^ cfg.vBitsHi :=
        (pairValAt_lt ..).trans_le (Nat.pow_le_pow_right (by decide) hv_le)
      exact Prod.ext (pairQuotAt_writePair_self hw mem hq_lt) (pairValAt_writePair_self mem hv_lt)
    · have hgt : ¬(idx < s_split) := by omega
      rw [ite_eq_right hlt, ite_eq_right hgt]
      exact Prod.ext (pairQuotAt_writePair_of_ne hw mem heq) (pairValAt_writePair_of_ne hw mem heq)

private theorem splitPair_slideDownPair {cfg : SplitPairCfg} {s_split : ℕ}
    (hw : 0 < cfg.w) (hsum : cfg.qBitsLo + cfg.vBitsLo ≤ cfg.qBitsHi + cfg.vBitsHi)
    (hA : cfg.baseLo + 2 ≤ cfg.baseHi) (mem : ℕ → ℕ)
    (hq_fit : pairQuotAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem s_split < 2 ^ cfg.qBitsLo)
    (hv_fit : pairValAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w mem s_split < 2 ^ cfg.vBitsLo)
    (idx : ℕ) :
    splitPairRead cfg (s_split + 1) (slideDownPair cfg s_split mem) idx =
      splitPairRead cfg s_split mem idx := by
  unfold splitPairRead slideDownPair
  dsimp only
  by_cases hlt : idx < s_split
  · have hlt1 : idx < s_split + 1 := by omega
    rw [ite_eq_left hlt1, ite_eq_left hlt]
    exact Prod.ext
      (pairQuotAt_writePair_of_ne hw mem (Nat.ne_of_lt hlt))
      (pairValAt_writePair_of_ne hw mem (Nat.ne_of_lt hlt))
  · by_cases heq : idx = s_split
    · subst idx
      rw [ite_eq_left (Nat.lt_succ_self s_split), ite_eq_right (lt_irrefl _)]
      exact Prod.ext (pairQuotAt_writePair_self hw mem hq_fit)
        (pairValAt_writePair_self mem hv_fit)
    · have hgt1 : ¬(idx < s_split + 1) := by omega
      rw [ite_eq_right hgt1, ite_eq_right hlt]
      exact pair_eq_of_writePair_outside mem (Or.inr (splitPair_word_lt hw hsum hA (by omega)))

/-- Frontier, separation, and bit-width validity predicate for `SplitPairCfg` over `n_tot` pair
slots. -/
structure SplitPairCfg.Valid (cfg : SplitPairCfg) (w_mach n_tot frontier : ℕ) : Prop where
  /-- Ambient machine word width is strictly positive. -/
  hw : 0 < w_mach
  /-- Ambient machine word width agrees with `cfg.w`. -/
  hwEq : w_mach = cfg.w
  /-- Low-slice quotient bit-width fits in a machine word. -/
  hqLo : cfg.qBitsLo ≤ w_mach
  /-- Low-slice value bit-width fits in a machine word. -/
  hvLo : cfg.vBitsLo ≤ w_mach
  /-- High-slice quotient bit-width fits in a machine word. -/
  hqHi : cfg.qBitsHi ≤ w_mach
  /-- High-slice value bit-width fits in a machine word. -/
  hvHi : cfg.vBitsHi ≤ w_mach
  /-- Combined high-slice pair width is at least the low-slice pair width. -/
  hsum : cfg.qBitsLo + cfg.vBitsLo ≤ cfg.qBitsHi + cfg.vBitsHi
  /-- High-slice base starts at least two words above the low-slice base. -/
  hbase : cfg.baseLo + 2 ≤ cfg.baseHi
  /-- High-slice pair stream fits below `frontier`. -/
  hfr : cfg.baseHi + packedWords n_tot (cfg.qBitsHi + cfg.vBitsHi) cfg.w ≤ frontier

private theorem valid_lo_stream_frontier {cfg : SplitPairCfg} {w n_tot frontier : ℕ}
    (hv : cfg.Valid w n_tot frontier) :
    cfg.baseLo + packedWords n_tot (cfg.qBitsLo + cfg.vBitsLo) cfg.w ≤ frontier := by
  have hpw := packedWords_mono (le_refl n_tot) hv.hsum (w := cfg.w)
  have := hv.hbase
  have := hv.hfr
  omega

private theorem valid_baseLo_lt {cfg : SplitPairCfg} {w n_tot frontier : ℕ}
    (hv : cfg.Valid w n_tot frontier) : cfg.baseLo < frontier := by
  have h1 := valid_lo_stream_frontier hv
  have h2 : 2 ≤ packedWords n_tot (cfg.qBitsLo + cfg.vBitsLo) cfg.w := Nat.le_add_left 2 _
  omega

private theorem valid_lo_frontier {cfg : SplitPairCfg} {w n_tot frontier d : ℕ}
    (hv : cfg.Valid w n_tot frontier) (hd : d < n_tot) :
    cfg.baseLo + wOffV cfg.qBitsLo cfg.vBitsLo w d + 1 < frontier := by
  have h1 := valid_lo_stream_frontier hv
  have h2 := wOffV_add_one_lt_packedWords
    (q_bits := cfg.qBitsLo) (v_bits := cfg.vBitsLo) (hv.hwEq ▸ hv.hw) hd
  rw [hv.hwEq]
  omega

private theorem valid_hi_frontier {cfg : SplitPairCfg} {w n_tot frontier d : ℕ}
    (hv : cfg.Valid w n_tot frontier) (hd : d < n_tot) :
    cfg.baseHi + wOffV cfg.qBitsHi cfg.vBitsHi w d + 1 < frontier := by
  have h2 := wOffV_add_one_lt_packedWords
    (q_bits := cfg.qBitsHi) (v_bits := cfg.vBitsHi) (hv.hwEq ▸ hv.hw) hd
  have := hv.hfr
  rw [hv.hwEq]
  omega

/-! ## Section 2: Batched Phase-1 Upward Pair Slide (`slideUpBatchProg`) -/

private def slideUpStepProg : SplitPairCfg × ℕ → Memory.Prog ℕ
  | (cfg, s_cur) =>
    if s_cur = 0 then do
      let _ ← Memory.read cfg.baseLo
      pure 0
    else do
      let idx ← pure (s_cur - 1)
      let qv ← readPairGenProg (⟨cfg.baseLo, cfg.qBitsLo, cfg.vBitsLo, cfg.w⟩, idx)
      writePairGenProg ((⟨cfg.baseHi, cfg.qBitsHi, cfg.vBitsHi, cfg.w⟩, idx), qv)
      pure idx

private theorem memoryCost_slideUpStepProg_pos (x : SplitPairCfg × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (slideUpStepProg x) s := by
  prog_cost [slideUpStepProg, memoryCost_readPairGenProg, memoryCost_writePairGenProg]

private def SlideUpStepPre (w : ℕ) : SplitPairCfg × ℕ → Memory.State → Prop
  | (cfg, s_cur), s => ∃ n_tot, s_cur ≤ n_tot ∧ cfg.Valid w n_tot s.frontier

private theorem slideUpStep_preserves (cfg : SplitPairCfg) (s_cur : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (slideUpStepProg (cfg, s_cur))).frontier = s.frontier ∧
    (Memory.spec 0).clientResult s (slideUpStepProg (cfg, s_cur)) ≤ s_cur := by
  unfold slideUpStepProg
  dsimp only
  by_cases hs0 : s_cur = 0
  · rw [ite_eq_left hs0]
    refine ⟨?_, ?_⟩
    · rw [StateTransitionSpec.clientState_bind, clientState_read,
        StateTransitionSpec.clientState_pure]
    · rw [StateTransitionSpec.clientResult_bind, clientState_read,
        StateTransitionSpec.clientResult_pure]
      exact Nat.zero_le _
  · rw [ite_eq_right hs0]
    refine ⟨?_, ?_⟩
    · rw [pure_bind, StateTransitionSpec.clientState_bind, clientState_readPairGenProg,
        clientResult_readPairGenProg, StateTransitionSpec.clientState_bind,
        clientState_writePairGenProg, StateTransitionSpec.clientState_pure]
    · rw [pure_bind, StateTransitionSpec.clientResult_bind, clientState_readPairGenProg,
        clientResult_readPairGenProg, StateTransitionSpec.clientResult_bind,
        clientState_writePairGenProg, StateTransitionSpec.clientResult_pure]
      exact Nat.sub_le s_cur 1

private theorem iterationSafe_slideUp {w : ℕ} {cfg : SplitPairCfg} (fuel : ℕ) {s_split : ℕ}
    {s : Memory.State} (h : SlideUpStepPre w (cfg, s_split) s) :
    iterationSafe slideUpStepProg SlideUpStepPre w cfg fuel s_split s := by
  induction fuel generalizing s_split s with
  | zero => trivial
  | succ fuel ih =>
    obtain ⟨n_tot, hle, hv⟩ := h
    obtain ⟨hfr, hres⟩ := slideUpStep_preserves cfg s_split s
    exact ⟨⟨n_tot, hle, hv⟩, ih ⟨n_tot, hres.trans hle, hfr ▸ hv⟩⟩

private theorem realizesBounded_slideUpStep :
    RealizesBounded .exact slideUpStepProg
      (WordEncoding.encode (α := SplitPairCfg × ℕ))
      (WordEncoding.encode (α := ℕ))
      SlideUpStepPre (fun _ _ => 0) := by
  have hrp := realizesBounded_readPairGen
  have hwp := realizesBounded_writePairGen
  realize
  all_goals (
    rcases d with ⟨cfg, s_cur⟩
    obtain ⟨n_tot, hle, hv⟩ := h
    have hw := hv.hw
    have hwv := hv.hwEq
    have hqL := hv.hqLo
    have hvL := hv.hvLo
    have hqH := hv.hqHi
    have hvH := hv.hvHi
    have hA := hv.hbase
    subst hwv)
  all_goals try exact (by omega)
  all_goals try exact ⟨hw, rfl, hqL, hvL, valid_lo_frontier hv (by omega)⟩
  · rw [clientState_readPairGenProg]
    exact ⟨hw, rfl, hqH, hvH, valid_hi_frontier hv (by omega)⟩

/-- Batched Phase-1 upward pair slide parameterized explicitly by `fuel : ℕ` (`¬ReadsWidth`). -/
def slideUpBatchProg : (SplitPairCfg × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, s_split), fuel) => iterate slideUpStepProg cfg fuel s_split

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for
`slideUpBatchProg`. -/
theorem realizesBounded_slideUpBatch :
    RealizesBounded .exact slideUpBatchProg
      (WordEncoding.encode (α := (SplitPairCfg × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, s_split), _) s => ∃ n_tot, s_split ≤ n_tot ∧ cfg.Valid w n_tot s.frontier)
      (fun _ _ => 0) :=
  (RealizesBounded.iterate₀
    (WordEncoding.encode (α := SplitPairCfg))
    (WordEncoding.encode (α := ℕ))
    realizesBounded_slideUpStep
    memoryCost_slideUpStepProg_pos).consequence
    (fun _ ((_, _), fuel) _ _ _ h => iterationSafe_slideUp fuel h)
    (fun _ _ => le_rfl)

/-- `Memory.FramedTriple` specification for `slideUpBatchProg`: moves `min s_split fuel` items
upward in at most `12 * fuel` memory operations, modifying at most
`[cfg.baseHi, cfg.baseHi + packedWords n_tot (cfg.qBitsHi + cfg.vBitsHi) cfg.w)`, preserving
`s.frontier`, `Memory.WellFormed`, and `splitPairRead` at every index. -/
theorem slideUpBatchProg_spec {cfg : SplitPairCfg} {n_tot s_split : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed cfg.w s)
    (hv : cfg.Valid cfg.w n_tot s.frontier) (hq_le : cfg.qBitsLo ≤ cfg.qBitsHi)
    (hv_le : cfg.vBitsLo ≤ cfg.vBitsHi) (hs : s_split ≤ n_tot) (fuel : ℕ) :
    Memory.FramedTriple cfg.w s (slideUpBatchProg ((cfg, s_split), fuel)) (12 * fuel)
      (Set.Ico cfg.baseHi (cfg.baseHi + packedWords n_tot (cfg.qBitsHi + cfg.vBitsHi) cfg.w))
      fun res t =>
        res = s_split - fuel ∧
        t.frontier = s.frontier ∧
        Memory.WellFormed cfg.w t ∧
        ∀ idx, splitPairRead cfg (s_split - fuel) t.mem idx =
          splitPairRead cfg s_split s.mem idx := by
  unfold slideUpBatchProg
  dsimp only
  exact (Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (fun k cur t => cur = s_split - k ∧ t.frontier = s.frontier ∧ Memory.WellFormed cfg.w t ∧
      ∀ idx, splitPairRead cfg (s_split - k) t.mem idx = splitPairRead cfg s_split s.mem idx)
    ⟨(Nat.sub_zero s_split).symm, rfl, hwf, fun _ => by rw [Nat.sub_zero]⟩
    (fun k hk cur t ⟨hcur, hfr_t, hwf_t, hread_t⟩ _ => by
      subst cur
      have hvt : cfg.Valid cfg.w n_tot t.frontier := hfr_t ▸ hv
      refine ⟨trivial, ?_⟩
      unfold slideUpStepProg
      by_cases hs0 : s_split - k = 0
      · have hb_lt : cfg.baseLo < t.frontier := valid_baseLo_lt hvt
        framed_triple [hs0]
        refine ⟨by omega, hfr_t, hwf_t, fun idx => ?_⟩
        rw [show s_split - (k + 1) = s_split - k by omega]
        exact hread_t idx
      · have hs_pos : 0 < s_split - k := Nat.pos_of_ne_zero hs0
        have hr := readPairGenProg_framedTriple (cfg := ⟨cfg.baseLo, cfg.qBitsLo, cfg.vBitsLo,
          cfg.w⟩) (d := s_split - k - 1) (s := t) (valid_lo_frontier hvt (by omega))
        have hw := writePairGenProg_framedTriple (cfg := ⟨cfg.baseHi, cfg.qBitsHi, cfg.vBitsHi,
          cfg.w⟩) (n := n_tot) (d := s_split - k - 1)
          (q := pairQuotAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w t.mem (s_split - k - 1))
          (v := pairValAt cfg.baseLo cfg.qBitsLo cfg.vBitsLo cfg.w t.mem (s_split - k - 1))
          hwf_t hvt.hqHi hvt.hvHi (by omega) (valid_hi_frontier hvt (by omega))
        have hwf' : Memory.WellFormed cfg.w ⟨slideUpPair cfg (s_split - k) t.mem, t.frontier⟩ :=
          wellFormed_writePair (cfg := ⟨cfg.baseHi, cfg.qBitsHi, cfg.vBitsHi, cfg.w⟩)
            hwf_t hvt.hqHi hvt.hvHi
        framed_triple [pure_bind, hs0]
        refine ⟨by omega, hfr_t, hwf', fun idx => ?_⟩
        rw [show s_split - (k + 1) = s_split - k - 1 by omega]
        exact (splitPair_slideUpPair hvt.hw hq_le hv_le hvt.hbase hs_pos t.mem idx).trans
          (hread_t idx))
    fun _ _ h _ => h).2

/-! ## Section 3: Batched Phase-3 Downward Pair Slide (`slideDownBatchProg`) -/

private def slideDownStepProg : (SplitPairCfg × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, n_tot), s_cur) =>
    if s_cur < n_tot then do
      let qv ← readPairGenProg (⟨cfg.baseHi, cfg.qBitsHi, cfg.vBitsHi, cfg.w⟩, s_cur)
      writePairGenProg ((⟨cfg.baseLo, cfg.qBitsLo, cfg.vBitsLo, cfg.w⟩, s_cur), qv)
      pure (s_cur + 1)
    else do
      let _ ← Memory.read cfg.baseLo
      pure s_cur

private theorem memoryCost_slideDownStepProg_pos (x : (SplitPairCfg × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (slideDownStepProg x) s := by
  prog_cost [slideDownStepProg, memoryCost_readPairGenProg, memoryCost_writePairGenProg]

private def SlideDownStepPre (w : ℕ) : (SplitPairCfg × ℕ) × ℕ → Memory.State → Prop
  | ((cfg, n_tot), _s_cur), s => cfg.Valid w n_tot s.frontier

private theorem slideDownStep_frontier (cfg : SplitPairCfg) (n_tot s_cur : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (slideDownStepProg ((cfg, n_tot), s_cur))).frontier =
      s.frontier := by
  unfold slideDownStepProg
  dsimp only
  by_cases hlt : s_cur < n_tot
  · rw [ite_eq_left hlt, StateTransitionSpec.clientState_bind, clientState_readPairGenProg,
      clientResult_readPairGenProg, StateTransitionSpec.clientState_bind,
      clientState_writePairGenProg, StateTransitionSpec.clientState_pure]
  · rw [ite_eq_right hlt, StateTransitionSpec.clientState_bind, clientState_read,
      StateTransitionSpec.clientState_pure]

private theorem iterationSafe_slideDown {w : ℕ} {cfg : SplitPairCfg} {n_tot : ℕ} (fuel : ℕ)
    {s_split : ℕ} {s : Memory.State} (hv : cfg.Valid w n_tot s.frontier) :
    iterationSafe slideDownStepProg SlideDownStepPre w (cfg, n_tot) fuel s_split s := by
  induction fuel generalizing s_split s with
  | zero => trivial
  | succ fuel ih =>
    exact ⟨hv, ih (slideDownStep_frontier cfg n_tot s_split s ▸ hv)⟩

private theorem realizesBounded_slideDownStep :
    RealizesBounded .exact slideDownStepProg
      (WordEncoding.encode (α := (SplitPairCfg × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      SlideDownStepPre (fun _ _ => 0) := by
  have hrp := realizesBounded_readPairGen
  have hwp := realizesBounded_writePairGen
  realize
  all_goals (
    rcases d with ⟨⟨cfg, n_tot⟩, s_cur⟩
    have hv : cfg.Valid w n_tot s.frontier := h
    have hw := hv.hw
    have hwv := hv.hwEq
    have hqL := hv.hqLo
    have hvL := hv.hvLo
    have hqH := hv.hqHi
    have hvH := hv.hvHi
    have hA := hv.hbase
    have hfr := hv.hfr
    subst hwv
    dsimp only [Fits] at *)
  all_goals try exact ⟨hw, rfl, hqH, hvH, valid_hi_frontier hv ‹s_cur < n_tot›⟩
  · rw [clientState_readPairGenProg]
    exact ⟨hw, rfl, hqL, hvL, valid_lo_frontier hv ‹s_cur < n_tot›⟩
  · have hlt : s_cur < n_tot := ‹s_cur < n_tot›
    have hn_w : n_tot < 2 ^ cfg.w := by
      have h7 : appendWords (appendWords encSplitPairCfg wordWords) wordWords
          ((cfg, n_tot), s_cur) (Fin.castAdd 1 (Fin.natAdd 7 0)) < 2 ^ cfg.w :=
        hwords (Fin.castAdd 1 (Fin.natAdd 7 0))
      rw [appendWords_castAdd, appendWords_natAdd] at h7
      exact h7
    omega

/-- Batched Phase-3 downward pair slide parameterized explicitly by `fuel : ℕ` (`¬ReadsWidth`). -/
def slideDownBatchProg : ((SplitPairCfg × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((cfg, n_tot), s_split), fuel) => iterate slideDownStepProg (cfg, n_tot) fuel s_split

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for
`slideDownBatchProg`. -/
theorem realizesBounded_slideDownBatch :
    RealizesBounded .exact slideDownBatchProg
      (WordEncoding.encode (α := ((SplitPairCfg × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (((cfg, n_tot), _), _) s => cfg.Valid w n_tot s.frontier)
      (fun _ _ => 0) :=
  (RealizesBounded.iterate₀
    (WordEncoding.encode (α := SplitPairCfg × ℕ))
    (WordEncoding.encode (α := ℕ))
    realizesBounded_slideDownStep
    memoryCost_slideDownStepProg_pos).consequence
    (fun _ (((_, _), _), fuel) _ _ _ hv => iterationSafe_slideDown fuel hv)
    (fun _ _ => le_rfl)

/-- `Memory.FramedTriple` specification for `slideDownBatchProg`: moves `min (n_tot - s_split) fuel`
items downward in at most `12 * fuel` memory operations (leaving `s` unchanged and returning
`s_split` whenever `n_tot ≤ s_split`), modifying at most
`[cfg.baseLo, cfg.baseLo + packedWords n_tot (cfg.qBitsLo + cfg.vBitsLo) cfg.w)`, preserving
`s.frontier`, `Memory.WellFormed`, and `splitPairRead` at every index. -/
theorem slideDownBatchProg_spec {cfg : SplitPairCfg} {n_tot s_split : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed cfg.w s)
    (hv : cfg.Valid cfg.w n_tot s.frontier) (fuel : ℕ)
    (hfit : ∀ d, s_split ≤ d → d < min n_tot (s_split + fuel) →
      (splitPairRead cfg s_split s.mem d).1 < 2 ^ cfg.qBitsLo ∧
      (splitPairRead cfg s_split s.mem d).2 < 2 ^ cfg.vBitsLo) :
    Memory.FramedTriple cfg.w s (slideDownBatchProg (((cfg, n_tot), s_split), fuel)) (12 * fuel)
      (Set.Ico cfg.baseLo (cfg.baseLo + packedWords n_tot (cfg.qBitsLo + cfg.vBitsLo) cfg.w))
      fun res t =>
        res = min (max n_tot s_split) (s_split + fuel) ∧
        t.frontier = s.frontier ∧
        Memory.WellFormed cfg.w t ∧
        (n_tot ≤ s_split → t = s) ∧
        ∀ idx, splitPairRead cfg (min (max n_tot s_split) (s_split + fuel)) t.mem idx =
          splitPairRead cfg s_split s.mem idx := by
  unfold slideDownBatchProg
  dsimp only
  exact (Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (fun k cur t => cur = min (max n_tot s_split) (s_split + k) ∧ t.frontier = s.frontier ∧
      Memory.WellFormed cfg.w t ∧ (n_tot ≤ s_split → t = s) ∧
      ∀ idx, splitPairRead cfg (min (max n_tot s_split) (s_split + k)) t.mem idx =
        splitPairRead cfg s_split s.mem idx)
    ⟨by omega, rfl, hwf, fun _ => rfl, fun _ => by
      rw [show min (max n_tot s_split) (s_split + 0) = s_split by omega]⟩
    (fun k hk cur t ⟨hcur, hfr_t, hwf_t, ht_eq, hread_t⟩ _ => by
      subst cur
      have hvt : cfg.Valid cfg.w n_tot t.frontier := hfr_t ▸ hv
      refine ⟨trivial, ?_⟩
      unfold slideDownStepProg
      by_cases hlt : min (max n_tot s_split) (s_split + k) < n_tot
      · set c := min (max n_tot s_split) (s_split + k)
        have hr := readPairGenProg_framedTriple (cfg := ⟨cfg.baseHi, cfg.qBitsHi, cfg.vBitsHi,
          cfg.w⟩) (d := c) (s := t) (valid_hi_frontier hvt hlt)
        have hw := writePairGenProg_framedTriple (cfg := ⟨cfg.baseLo, cfg.qBitsLo, cfg.vBitsLo,
          cfg.w⟩) (n := n_tot) (d := c)
          (q := pairQuotAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w t.mem c)
          (v := pairValAt cfg.baseHi cfg.qBitsHi cfg.vBitsHi cfg.w t.mem c)
          hwf_t hvt.hqLo hvt.hvLo hlt (valid_lo_frontier hvt hlt)
        have hwf' : Memory.WellFormed cfg.w ⟨slideDownPair cfg c t.mem, t.frontier⟩ :=
          wellFormed_writePair (cfg := ⟨cfg.baseLo, cfg.qBitsLo, cfg.vBitsLo, cfg.w⟩)
            hwf_t hvt.hqLo hvt.hvLo
        have hfit_c := hfit c (by omega) (by omega)
        rw [← hread_t c] at hfit_c
        simp only [splitPairRead, lt_irrefl, ↓reduceIte] at hfit_c
        framed_triple [hlt]
        refine ⟨by omega, hfr_t, hwf', fun hge => by omega, fun idx => ?_⟩
        rw [show min (max n_tot s_split) (s_split + (k + 1)) = c + 1 by omega]
        exact (splitPair_slideDownPair hvt.hw hvt.hsum hvt.hbase t.mem hfit_c.1 hfit_c.2 idx).trans
          (hread_t idx)
      · have hb_lt : cfg.baseLo < t.frontier := valid_baseLo_lt hvt
        framed_triple [hlt]
        refine ⟨by omega, hfr_t, hwf_t, ht_eq, fun idx => ?_⟩
        rw [show min (max n_tot s_split) (s_split + (k + 1)) =
          min (max n_tot s_split) (s_split + k) by omega]
        exact hread_t idx)
    fun _ _ h _ => h).2

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
