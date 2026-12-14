/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpParams
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Params
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Epoch Budget Parameters and Single-Epoch Space Bounds

Single-epoch capacity safe-band invariants (`EpochCapSafe`), per-epoch metadata word-budget
parameters (`maxSlabsPerBktWhp`, `maxTailWhp`, `pageSizeWhp`, `epochMetaWordsWhp`), and dense
item-slot bit-widths (`epochItemBitsWhp`) for the resizable succinct high-probability dynamic
dictionary tracked by `#3167` and `#5356`. All definitions and theorems in this module are
**original**, motivated by [Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA
2024][BenderFarachColtonKuszmaulKuszmaul2024].

The definitions `maxSlabsPerBktWhp`, `maxTailWhp`, `pageSizeWhp`, and `epochMetaWordsWhp` are
arithmetic budget parameters. This module proves their `O(N log log N / w + 1)` space bounds
and the word-fit bounds for the large-epoch layout. Layout adequacy for a concrete
dual-epoch Word-RAM structure remains part of Milestone 6c in `#5356`. The slab and tail budget
parameters parallel
`SuccinctBucket.dirSlabsPerBucket`, `SuccinctBucket.maxFullSlabs`, and
`SuccinctBucket.maxTailItems`, which are not drop-in reuses because they scale with
`FeistelQuotient.numBuckets` rather than `SuccinctWhp.numBucketsWhp`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.EpochCapSafe`: single-epoch
  capacity safe-band predicate across the small (`N = 0`) and large hashed (`threshold ≤ N`)
  regimes.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.maxSlabsPerBktWhp`,
  `maxTailWhp`, `pageSizeWhp`: slab-directory, tail-pool, and paged-arena budget parameters for
  Milestone 6c (`#5356`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.epochMetaWordsWhp`,
  `epochItemBitsWhp`: per-epoch metadata word-budget expression and dense item-slot bit-width.

## Main results

* `pageSizeWhp_sq_le`: `pageSizeWhp N ^ 2 ≤ N` whenever `whpThreshold c ≤ N`.
* `bWhp_pos_of_whpThreshold`: positivity of `bWhp N` under `whpThreshold c ≤ N`.
* `largeEpoch_param_bounds`: bounds on the 13 table counts and seven layout widths
  and on `Nat.log 2 N` in the large regime.
* `epochMetaWordsWhp_le_bits`: bit-packed ceiling bound on the `epochMetaWordsWhp c w N` budget
  across all `N : ℕ` and `w : ℕ`.
* `epochMetaWordsWhp_le_of_le_four_mul`: whenever `N ≤ 4 * n_t`, the metadata word budget of epoch
  `N` is at most `(960000 * n_t * Dynamic.logLogFactor n_t + w - 1) / w + 120`.
* `epochSafe_itemBits_le_optBits`: under `EpochCapSafe (whpThreshold c) U N n_t`, `n_t` item slots
  of width `epochItemBitsWhp c U V N` use at most
  `Dynamic.optBits U V n_t + (bMinWhp c + 48) * n_t * Dynamic.logLogFactor n_t` bits.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made
  Simple*][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM

/-- Single-epoch safe-band invariant for epoch capacity `N` (`0` = small regime, `> 0` = large
hashed epoch) at live item count `n_t` under universe `U` and cutoff `threshold`.

In the large hashed regime (`N ≠ 0`), this extends `ResizableSuccinct.EpochValid U n_t N` with
the threshold floor `threshold ≤ N` and the strict shrink-trigger guard `N < 4 * n_t` (rather than
`N ≤ 4 * n_t`, because reaching `N = 4 * n_t` triggers epoch halving to `2 * n_t` before the next
deletion can break the `4×` capacity ratio). -/
@[expose] def EpochCapSafe (threshold U N n_t : ℕ) : Prop :=
  if N = 0 then
    n_t < 2 * threshold ∧ n_t ≤ U
  else
    threshold ≤ N ∧ ResizableSuccinct.EpochValid U n_t N ∧ N < 4 * n_t

/-- Budget parameter `4 * (slabScale N) ^ 10` (`= capMaxWhp N / slabSize N` when `0 < bucketBits N`)
for per-bucket full-slab directory entries in the planned Milestone 6c layout (`#5356`), where
adequacy is proved. Parallels `SuccinctBucket.dirSlabsPerBucket` under `SuccinctWhp.numBucketsWhp`
rather than `FeistelQuotient.numBuckets`. -/
@[expose] def maxSlabsPerBktWhp (N : ℕ) : ℕ :=
  4 * (slabScale N) ^ 10

/-- Budget parameter `numBucketsWhp N * slabSize N + 4` for the global partial-tail pool across
`numBucketsWhp N` buckets in the planned Milestone 6c layout (`#5356`), where `+ 4` reserves
boundary/sentinel slots and layout adequacy is proved. Parallels `SuccinctBucket.maxTailItems`,
which is not drop-in reused because it uses `FeistelQuotient.numBuckets` instead of
`SuccinctWhp.numBucketsWhp`. -/
@[expose] def maxTailWhp (N : ℕ) : ℕ :=
  numBucketsWhp N * slabSize N + 4

/-- Budget parameter `max 32 (Nat.clog 2 (N + 2))` for the paged pair-arena page size in the
planned Milestone 6c layout (`#5356`), floored at `32` so the page count `N / pgB` stays below
`N / 32` for word-fit and `pgB ^ 2 ≤ N` accounting. Adequacy is proved in Milestone 6c (`#5356`). -/
@[expose] def pageSizeWhp (N : ℕ) : ℕ :=
  max 32 (Nat.clog 2 (N + 2))

/-- Whenever `whpThreshold c ≤ N`, `pageSizeWhp N ^ 2 ≤ N`. -/
theorem pageSizeWhp_sq_le {c N : ℕ} (hth : whpThreshold c ≤ N) :
    pageSizeWhp N ^ 2 ≤ N := by
  have hell := Dynamic.one_le_logLogFactor N
  have hbc320 : 320 ≤ bCharWhp N :=
    (Nat.le_mul_of_pos_right 320 hell).trans (bCharWhp_ge_mul_ell hth)
  have hlt2 : N + 2 ≤ 2 ^ (Nat.log 2 N + 2) := by
    have := Nat.lt_pow_succ_log_self Nat.one_lt_two N
    have := four_le_of_whpThreshold_le hth
    rw [Nat.pow_succ]
    omega
  have hlog8 : Nat.log 2 N + 2 ≤ 8 * bCharWhp N := by
    unfold bCharWhp at hbc320 ⊢
    omega
  have hpg_le : pageSizeWhp N ≤ 2 ^ (bCharWhp N + 3) :=
    (max_le (by omega) (((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hlt2).trans hlog8)).trans
      ((Nat.mul_le_mul_left 8 (@Nat.lt_two_pow_self (bCharWhp N)).le).trans_eq (by
        rw [Nat.pow_add]
        ring))
  calc pageSizeWhp N ^ 2 ≤ (2 ^ (bCharWhp N + 3)) ^ 2 := Nat.pow_le_pow_left hpg_le 2
    _ = 2 ^ (2 * bCharWhp N + 6) := by
      rw [← Nat.pow_mul]
      ring_nf
    _ ≤ 2 ^ (3 * bCharWhp N) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ N := two_pow_three_mul_bCharWhp_le hth

/-- Whenever `whpThreshold c ≤ N`, the slab capacity satisfies `64 ≤ slabSize N`. -/
theorem sixtyFour_le_slabSize {c N : ℕ} (hth : whpThreshold c ≤ N) :
    64 ≤ slabSize N := by
  have h8 : 8 ≤ Nat.log 2 N := (by decide : 8 ≤ 6553600).trans
    ((le_bMinWhp c).trans (bMinWhp_le_log hth))
  have hell3 : 3 ≤ Dynamic.logLogFactor N :=
    (by decide : 3 ≤ Nat.clog 2 8).trans <|
      Nat.clog_mono_right 2 ((h8.trans (Nat.log_mono_right (le_max_left N 4))).trans
        (Nat.log_le_clog 2 _))
  have hL8 : 8 ≤ slabScale N :=
    (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hell3)
  rw [(slabSize_eq_sq_of_pos (bucketBits_pos_of_whpThreshold hth)).1]
  nlinarith

private theorem largeEpoch_bucket_bounds {c N : ℕ} (hth : whpThreshold c ≤ N)
    (hN_1024 : 1024 ≤ N) :
    64 ≤ slabSize N ∧
    numBucketsWhp N * maxSlabsPerBktWhp N ≤ N ∧
    8 * numBucketsWhp N * slabSize N ≤ N ∧
    16 * maxTailWhp N ≤ N := by
  have hslab := (slabSize_eq_sq_of_pos (bucketBits_pos_of_whpThreshold hth)).1
  have hK64 : 64 ≤ slabSize N := sixtyFour_le_slabSize hth
  have hM_L12 := numBucketsWhp_mul_scale_pow12_le hth
  have hML2 : numBucketsWhp N * slabScale N ^ 2 ≤ N / 1024 :=
    Nat.le_div_iff_mul_le (by decide : 0 < 1024) |>.mpr <| by
      have h1024 : 1024 ≤ slabScale N ^ 10 :=
        (by decide : 1024 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left (two_le_slabScale N) 10)
      calc numBucketsWhp N * slabScale N ^ 2 * 1024
          ≤ numBucketsWhp N * slabScale N ^ 2 * slabScale N ^ 10 := Nat.mul_le_mul_left _ h1024
        _ = numBucketsWhp N * slabScale N ^ 12 := by ring
        _ ≤ N := hM_L12
  have hslabBkt : numBucketsWhp N * maxSlabsPerBktWhp N ≤ N := by
    have h4 : 4 ≤ slabScale N ^ 2 :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (two_le_slabScale N) 2)
    calc numBucketsWhp N * maxSlabsPerBktWhp N
        = numBucketsWhp N * (4 * slabScale N ^ 10) := rfl
      _ ≤ numBucketsWhp N * (slabScale N ^ 2 * slabScale N ^ 10) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
      _ = numBucketsWhp N * slabScale N ^ 12 := by ring
      _ ≤ N := hM_L12
  refine ⟨hK64, hslabBkt, ?_, ?_⟩
  · rw [hslab, Nat.mul_assoc]
    omega
  · unfold maxTailWhp
    rw [hslab]
    omega

/-- In the large regime `whpThreshold c ≤ N`, the Feistel bucket width `bWhp N` is positive. -/
theorem bWhp_pos_of_whpThreshold {c N : ℕ} (hth : whpThreshold c ≤ N) : 0 < bWhp N :=
  Nat.sub_pos_of_lt ((Nat.mul_lt_mul_of_pos_right (by decide : 12 < 1280)
    (Dynamic.one_le_logLogFactor N)).trans_le (log_ge_mul_ell hth))

/-- Large-epoch bounds for the packed table counts, layout widths, and `Nat.log 2 N`
when the capacity `N` meets the threshold and fits in one `w`-bit word. -/
theorem largeEpoch_param_bounds {c w N : ℕ} (hth : whpThreshold c ≤ N)
    (hN : Cslib.WordRAM.Fits w N) :
    globalPtrBits N ≤ w ∧
    Nat.log 2 N < w ∧
    bCharWhp N < w ∧
    bWhp N < w ∧
    fpBitsWhp N < w ∧
    nodeMetaBitsWhp N < w ∧
    keysWordBitsWhp N < w ∧
    valsWordBitsWhp N < w ∧
    BitPackedDoubleTabulation.topEntries (cTabWhp c) (dTabWhp c) (bCharWhp N) ≤ N ∧
    BitPackedDoubleTabulation.botEntries (dTabWhp c) (bCharWhp N) ≤ N ∧
    16 * numBucketsWhp N ≤ N ∧
    numBucketsWhp N * maxSlabsPerBktWhp N ≤ N ∧
    8 * numBucketsWhp N * slabSize N ≤ N ∧
    4 * (N / slabSize N + 4) ≤ N ∧
    16 * maxTailWhp N ≤ N ∧
    totalBTreeNodesWhp N ≤ N ∧
    maxTrieNodesWhp c N * 2 ^ bCharWhp N ≤ N ∧
    6 * maxTrieNodesWhp c N ≤ N ∧
    6 * qEpochWhp N + 6 ≤ N ∧
    4 * (N / pageSizeWhp N + 4) ≤ N ∧
    16 * pageSizeWhp N ≤ N := by
  have hN_pos : 0 < N := (whpThreshold_pos c).trans_le hth
  have hptr_pos : 0 < globalPtrBits N := Nat.clog_pos Nat.one_lt_two (by omega)
  have hptr_w : globalPtrBits N ≤ w := globalPtrBits_le_of_lt_pow le_rfl hN
  have hlog_w : Nat.log 2 N < w := Nat.log_lt_of_lt_pow hN_pos.ne' hN
  have hlog_ell := log_ge_mul_ell hth
  have hell := Dynamic.one_le_logLogFactor N
  have hkl_log := keysWordBitsWhp_lt_log hth
  have hvl_log := valsWordBitsWhp_lt_log hth
  obtain ⟨htb1, htb2, _, htc, htm, htl⟩ := sublinear_table_bits_le hth
  have hN_1024 : 1024 ≤ N := (by decide : 1024 ≤ 2 ^ 10).trans <|
    (Nat.pow_le_pow_right (by decide) (by omega : 10 ≤ Nat.log 2 N)).trans
      (Nat.pow_log_le_self 2 hN_pos.ne')
  obtain ⟨hK64, hslabBkt, h8MK, h16tail⟩ := largeEpoch_bucket_bounds hth hN_1024
  have h16pg_le : 16 * pageSizeWhp N ≤ N := by
    nlinarith [pageSizeWhp_sq_le hth, le_max_left 32 (Nat.clog 2 (N + 2))]
  have hdiv4 : ∀ k, 32 ≤ k → 4 * (N / k + 4) ≤ N := fun k hk => by
    have := Nat.div_le_div_left (a := N) hk (by decide : 0 < 32)
    have := Nat.div_mul_le_self N 32
    omega
  have hbc_pos : 0 < bCharWhp N := by
    unfold bCharWhp
    omega
  have hbw_pos := bWhp_pos_of_whpThreshold hth
  refine ⟨hptr_w, hlog_w, ?_, ?_, ?_, ?_, by omega, by omega,
    (Nat.le_mul_of_pos_right _ hbc_pos).trans htb1,
    (Nat.le_mul_of_pos_right _ hbw_pos).trans htb2,
    sixteen_mul_numBuckets_le_n_max hth, hslabBkt, h8MK, hdiv4 _ (by omega), h16tail,
    totalBTreeNodesWhp_le_n_max hth,
    (Nat.le_mul_of_pos_right _ hptr_pos).trans htc,
    (Nat.le_mul_of_pos_right _ hptr_pos).trans htm,
    (Nat.le_mul_of_pos_right _ hptr_pos).trans htl,
    hdiv4 _ (le_max_left 32 _), h16pg_le⟩
  · unfold bCharWhp
    omega
  · unfold bWhp
    omega
  · unfold fpBitsWhp
    omega
  · unfold nodeMetaBitsWhp
    omega

/-- Per-epoch metadata word-budget expression `M(N)` for capacity `N` (`0` in the small regime
`N < whpThreshold c`). In the large regime (`whpThreshold c ≤ N`), sums the planned Milestone 6c
segment budgets (`#5356`, where layout adequacy is proved): a `36`-word epoch header, bucket and
fingerprint double-tabulation tables, `16 * M` per-bucket scalar fields (`16` scalars/bucket),
`M * maxSlabsPerBktWhp N` per-bucket slab-directory pointers, `8 * M * slabSize N` per-bucket tail
ring entries (`8` fields/slot), `4 * (N / slabSize N + 4)` global slab-owner entries (`4`
fields/slab plus `4` boundary slots, paralleling `SuccinctBucket.maxFullSlabs` without its
`bucketBits = 0` branch), `16 * maxTailWhp N` global tail-owner entries (`16` fields/slot),
3-role SWAR B+-tree arrays, dual (`2 *`) `BufTrie` arrays, `4 * (N / pgB + 4)` paged-arena page
directory entries (`4` fields/page plus `4` slack pages), and `16 * pgB` page-tail entries (`16`
fields/entry). Only the upper bound `epochMetaWordsWhp_le_bits` is proved here, where the `+ 120`
overhead covers the `36`-word header, `13` hash-table rounding words, `48` packed-block rounding
words, and ceiling-addition slack. -/
@[expose] def epochMetaWordsWhp (c w N : ℕ) : ℕ :=
  if N < whpThreshold c then
    0
  else
    let M := numBucketsWhp N
    let ptrB := globalPtrBits N
    let pgB := pageSizeWhp N
    36 +
    BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp N) (bWhp N) +
    BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp N) (fpBitsWhp N) +
    packedWords (16 * M) ptrB w +
    packedWords (M * maxSlabsPerBktWhp N) ptrB w +
    packedWords (8 * M * slabSize N) ptrB w +
    packedWords (4 * (N / slabSize N + 4)) ptrB w +
    packedWords (16 * maxTailWhp N) ptrB w +
    packedWords (totalBTreeNodesWhp N) (nodeMetaBitsWhp N) w +
    packedWords (totalBTreeNodesWhp N) (keysWordBitsWhp N) w +
    packedWords (totalBTreeNodesWhp N) (valsWordBitsWhp N) w +
    2 * packedWords (maxTrieNodesWhp c N * 2 ^ bCharWhp N) ptrB w +
    2 * packedWords (6 * maxTrieNodesWhp c N) ptrB w +
    2 * packedWords (6 * qEpochWhp N + 6) ptrB w +
    packedWords (4 * (N / pgB + 4)) ptrB w +
    packedWords (16 * pgB) ptrB w

/-- Per-item bit-width `w_epoch(N)` in the dense item arena: `keyBits U + valBits V` in the small
regime (`N < whpThreshold c`) and `quotBitsWhp U N + valBits V` in the large regime
(`whpThreshold c ≤ N`). -/
@[expose] def epochItemBitsWhp (c U V N : ℕ) : ℕ :=
  if N < whpThreshold c then
    keyBits U + valBits V
  else
    quotBitsWhp U N + valBits V

/-- Upper bound on `epochMetaWordsWhp c w N` in terms of `60000 * N * Dynamic.logLogFactor N` bits
plus `120` constant overhead words, valid for all `c`, `w`, and `N`. -/
theorem epochMetaWordsWhp_le_bits (c w N : ℕ) :
    epochMetaWordsWhp c w N ≤
      (60000 * N * Dynamic.logLogFactor N + w - 1) / w + 120 := by
  unfold epochMetaWordsWhp
  split_ifs with hsmall
  · exact Nat.zero_le _
  · have hth : whpThreshold c ≤ N := Nat.le_of_not_lt hsmall
    obtain ⟨_, _, _, htc, htm, htl⟩ := sublinear_table_bits_le hth
    have hM_L12 := numBucketsWhp_mul_scale_pow12_le hth
    have hell := Dynamic.one_le_logLogFactor N
    have hb_pos : 0 < bucketBits N := bucketBits_pos_of_whpThreshold hth
    have hptr := globalPtrBits_le_two_mul_slabScale hb_pos
    have hbt := totalBTreeNodesWhp_bits_le hth
    set ell := Dynamic.logLogFactor N
    set L := slabScale N
    set M := numBucketsWhp N
    set ptrB := globalPtrBits N
    set pgB := pageSizeWhp N
    have hne : N ≤ N * ell := Nat.le_mul_of_pos_right _ hell
    let auxList : List PackedBlock :=
      [⟨1, 16 * M, ptrB⟩, ⟨1, M * maxSlabsPerBktWhp N, ptrB⟩, ⟨1, 8 * M * slabSize N, ptrB⟩,
       ⟨1, 4 * (N / slabSize N + 4), ptrB⟩, ⟨1, 16 * maxTailWhp N, ptrB⟩,
       ⟨1, totalBTreeNodesWhp N, nodeMetaBitsWhp N⟩, ⟨1, totalBTreeNodesWhp N, keysWordBitsWhp N⟩,
       ⟨1, totalBTreeNodesWhp N, valsWordBitsWhp N⟩,
       ⟨2, maxTrieNodesWhp c N * 2 ^ bCharWhp N, ptrB⟩,
       ⟨2, 6 * maxTrieNodesWhp c N, ptrB⟩, ⟨2, 6 * qEpochWhp N + 6, ptrB⟩,
       ⟨1, 4 * (N / pgB + 4), ptrB⟩, ⟨1, 16 * pgB, ptrB⟩]
    let B_aux := (auxList.map fun b => b.copies * b.count * b.bits).sum
    have haux_w := sum_mul_packedWords_le w auxList
    conv_lhs at haux_w =>
      simp only [auxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, one_mul]
    rw [show 3 * (auxList.map PackedBlock.copies).sum = 48 by simp [auxList]] at haux_w
    have hhash := hash_tables_space_le (w := w) hth
    have hcomb := ceil_div_add_le (4 * N) B_aux w
    have hML_pow : ∀ k ≤ 12, M * L ^ k ≤ N := fun k hk =>
      (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (slabScale_pos N) hk)).trans hM_L12
    have hML1 : M * L ≤ N := by simpa only [pow_one] using hML_pow 1 (by decide)
    have hML3 : M * L ^ 3 ≤ N := hML_pow 3 (by decide)
    have hML11 : M * L ^ 11 ≤ N := hML_pow 11 (by decide)
    have hdiv_L2 : N / L ^ 2 * L ≤ N :=
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) L)).trans (Nat.div_mul_le_self N (L ^ 2))
    have hL_le_N : 128 * L ≤ N := by
      have h128 : 128 * L ≤ L ^ 12 :=
        (Nat.mul_le_mul_right L ((by decide : 128 ≤ 2 ^ 11).trans
          (Nat.pow_le_pow_left (two_le_slabScale N) 11))).trans_eq (by ring)
      exact (h128.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).trans hM_L12
    have hpg_sq : pgB ^ 2 ≤ N := pageSizeWhp_sq_le hth
    have hptr_le_pg : ptrB ≤ pgB :=
      (Nat.clog_mono_right 2 (by omega)).trans (le_max_right 32 _)
    have hslab_sum :
        (16 * M + M * maxSlabsPerBktWhp N + 8 * M * slabSize N +
          4 * (N / slabSize N + 4) + 16 * maxTailWhp N) * ptrB ≤ 106 * N :=
      calc _ ≤ _ * (2 * L) := Nat.mul_le_mul_left _ hptr
        _ = 32 * (M * L) + 8 * (M * L ^ 11) + 48 * (M * L ^ 3) +
              8 * (N / L ^ 2 * L) + 160 * L := by
            simp only [maxSlabsPerBktWhp, maxTailWhp, (slabSize_eq_sq_of_pos hb_pos).1, M, L]
            ring
        _ ≤ 106 * N := by omega
    have hpage_sum : (4 * (N / pgB + 4) + 16 * pgB) * ptrB ≤ 36 * N := by
      have h1 := Nat.mul_le_mul_left (4 * (N / pgB + 4) + 16 * pgB) hptr_le_pg
      have h2 := Nat.div_mul_le_self N pgB
      have h32 : 32 ≤ pgB := le_max_left 32 _
      nlinarith
    have htot_bits : 4 * N + B_aux ≤ 60000 * N * ell := by
      dsimp only [B_aux, auxList]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, one_mul]
      have h2a (a b : ℕ) : 2 * a * b = 2 * (a * b) := Nat.mul_assoc 2 a b
      rw [h2a (maxTrieNodesWhp c N * 2 ^ bCharWhp N), h2a (6 * maxTrieNodesWhp c N),
        h2a (6 * qEpochWhp N + 6)]
      simp only [Nat.add_mul] at hslab_sum hpage_sum
      dsimp only [ptrB] at hslab_sum hpage_sum ⊢
      have h60k : 60000 * (N * ell) = 60000 * N * ell := by ring
      linarith
    have hdiv := Nat.div_le_div_right (c := w)
      (show 4 * N + B_aux + w - 1 ≤ 60000 * N * ell + w - 1 by omega)
    dsimp only [B_aux, M, ptrB, pgB, ell] at *
    omega

/-- Whenever `N ≤ 4 * n_t`, the metadata word count `epochMetaWordsWhp c w N` is at most
`(960000 * n_t * Dynamic.logLogFactor n_t + w - 1) / w + 120`. -/
theorem epochMetaWordsWhp_le_of_le_four_mul {c w N n_t : ℕ} (hN4 : N ≤ 4 * n_t) :
    epochMetaWordsWhp c w N ≤
      (960000 * n_t * Dynamic.logLogFactor n_t + w - 1) / w + 120 := by
  have hmeta := epochMetaWordsWhp_le_bits c w N
  have hN_ll := Dynamic.mul_logLogFactor_le_sixteen_mul hN4
  have hbits : 60000 * N * Dynamic.logLogFactor N ≤ 960000 * n_t * Dynamic.logLogFactor n_t := by
    nlinarith
  have hdiv := Nat.div_le_div_right (c := w)
    (show 60000 * N * Dynamic.logLogFactor N + w - 1 ≤
      960000 * n_t * Dynamic.logLogFactor n_t + w - 1 by omega)
  omega

/-- Under `EpochCapSafe (whpThreshold c) U N n_t`, `n_t` dense item slots of width
`epochItemBitsWhp c U V N` use at most
`Dynamic.optBits U V n_t + (bMinWhp c + 48) * n_t * Dynamic.logLogFactor n_t` bits. -/
theorem epochSafe_itemBits_le_optBits {c U V N n_t : ℕ}
    (hsafe : EpochCapSafe (whpThreshold c) U N n_t) :
    n_t * epochItemBitsWhp c U V N ≤
      Dynamic.optBits U V n_t + (bMinWhp c + 48) * n_t * Dynamic.logLogFactor n_t := by
  by_cases hN0 : N = 0
  · subst hN0
    simp only [EpochCapSafe, ↓reduceIte] at hsafe
    obtain ⟨hlt2, hnU⟩ := hsafe
    simp only [epochItemBitsWhp, whpThreshold_pos c, ↓reduceIte, Nat.mul_add]
    have hpow : n_t ≤ 2 ^ (bMinWhp c + 1) := by
      rw [Nat.pow_succ', ← whpThreshold_eq]
      exact hlt2.le
    exact (key_val_bits_le_optBits_of_le_two_pow hnU hpow).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) _)
  · simp only [EpochCapSafe, hN0, ↓reduceIte] at hsafe
    obtain ⟨hth, hev, _⟩ := hsafe
    obtain ⟨hnN, hN4_le, hNU⟩ := ResizableSuccinct.epochValid_iff_capacity_bounds.mp hev
    simp only [epochItemBitsWhp, Nat.not_lt.mpr hth, ↓reduceIte, Nat.mul_add]
    have hqv := quotient_val_whp_bits_le_optBits (V := V) hnN hNU
    have hell_N :=
      (Dynamic.logLogFactor_mono hN4_le).trans (Dynamic.logLogFactor_four_mul_le_add_two n_t)
    have hne := Nat.le_mul_of_pos_right n_t (Dynamic.one_le_logLogFactor n_t)
    have hfac : 48 * n_t * Dynamic.logLogFactor n_t ≤
        (bMinWhp c + 48) * n_t * Dynamic.logLogFactor n_t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left 48 _))
    have h12 : 12 * n_t * Dynamic.logLogFactor N ≤
        12 * n_t * (Dynamic.logLogFactor n_t + 2) := Nat.mul_le_mul_left _ hell_N
    nlinarith

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
