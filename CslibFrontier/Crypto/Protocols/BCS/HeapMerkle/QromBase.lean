/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.HeapMerkle.ROM
public import CslibFrontier.Crypto.Quantum.QROM.BcsTrace
import CslibFrontier.Crypto.Quantum.QROM.MerkleQrom
import CslibFrontier.Foundations.Data.BitString.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# QROM position binding and compressed-database stability for unpadded heap-BCS

First half of the QROM lift for unpadded `2 * n` binary-heap Merkle trees and heap-BCS (imported by
`CslibFrontier.Crypto.Protocols.BCS.HeapMerkle.Qrom`). These bounds are original adaptations of the
fixed-depth `2 ^ d` compressed-oracle bounds of [CMS2019] and [Zhandry2019] (locators not verified)
to arbitrary leaf counts (no power-of-two requirement):

1. **QROM position binding (`qrom_heapMerkle_binding_bound`)**: splits any accepted opening of an
   unpadded `2 * n` heap across the two possible leaf depths `{Nat.log 2 n, Nat.clog 2 n}` and
   applies `Cslib.Crypto.QROM.qrom_merkle_binding_bound` for sub-normalized initial states
   (`‖A.init‖ ≤ 1`).
2. **Compressed-database bad event (`heapBcsBadDB`)**: defines the unordered bad event for
   per-round unpadded heap extraction, derives the global two-channel stability bound
   `norm_projTwoDB_heapBcsBadDB_le` (scaled by `‖A.init‖`) via `norm_projTwoDB_bcsBadDBWith_le`, and
   establishes full-transcript `doomed` persistence off `heapBcsBadDB` via
   `doomed_of_validFSChain`.

An inline private example checks non-vacuity (`0 < LHS ≤ RHS < 1`) of
`qrom_heapMerkle_binding_bound` at odd `n = 3` (mixed leaf depths `1` and `2`), `lam = 12`, and
`q = 2`.

## Scope

* **Union bound on leaf depth:** `qrom_heapMerkle_binding_bound` sums the `Nat.log 2 n` and
  `Nat.clog 2 n` bounds from `qrom_merkle_binding_bound`. When `n = 2 ^ d` is a power of two, both
  depths equal `d`, so callers should apply `qrom_merkle_binding_bound` directly (via
  `heapMerkleVerify_two_pow_eq`) to avoid the extra factor of `2`.
* **Original adaptation:** [CMS2019] and [Zhandry2019] treat fixed-depth `2 ^ d` Merkle trees; the
  unpadded `2 * n` heap-Merkle QROM bounds here are original adaptations with explicit constants
  (exact theorem-number and constant correspondence is not verified).

## Main definitions

* `heapBcsBadFSAt`, `heapBcsBadFS`, `heapBcsBadDB`: unordered compressed-database bad events for
  per-round unpadded heap extraction.

## Main results

* `qrom_heapMerkle_binding_bound`: QROM position binding for `heapMerkleVerify` at arbitrary `n`.
* `norm_projTwoDB_heapBcsBadDB_le`: two-channel compressed-oracle stability bound for
  `heapBcsBadDB`.
* `heapBcs_doomed_of_not_badDB`: round-by-round `doomed` persistence when `¬ heapBcsBadDB`.

## References

* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (fixed-depth `2 ^ d` comparator; locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.BCS.HeapMerkle

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.BCS
open Cslib.Crypto.QROM Turing.MultiTapeTM
open scoped BigOperators

/-! ### QROM position binding for unpadded `2 * n` heap Merkle trees -/

section HeapMerkleBindingQrom

/-- QROM position binding for `heapMerkleVerify` at arbitrary leaf count `n` (original adaptation of
`qrom_merkle_binding_bound`, after [Zhandry2019], locator not verified): union-bounds over the two
possible leaf depths `Nat.log 2 n` and `Nat.clog 2 n` for any sub-normalized adversary
(`‖A.init‖ ≤ 1`). When `n = 2 ^ d`, prefer `qrom_merkle_binding_bound` directly to avoid the
factor-of-2 union bound. -/
theorem qrom_heapMerkle_binding_bound
    {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (lam n : ℕ) (A : QuantumOracleAlg ι (BitString lam) W) (hinit : ‖A.init‖ ≤ 1)
    (toBits : ι → List Bool) (mtEnc : List Bool → ι)
    (outRoot : ι × BitString lam × W → List Bool) (outIdx : ι × BitString lam × W → ℕ)
    (outLeaf₁ outLeaf₂ : ι × BitString lam × W → List Bool)
    (outPath₁ outPath₂ : ι × BitString lam × W → List (List Bool))
    (hmt_leaf₁ : ∀ a, toBits (mtEnc (outLeaf₁ a)) = outLeaf₁ a)
    (hmt_leaf₂ : ∀ a, toBits (mtEnc (outLeaf₂ a)) = outLeaf₂ a)
    (hmt_node : 1 < n → ∀ l₁ l₂ : List Bool, l₁.length = lam → l₂.length = lam →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (q : ℕ) :
    let dLo := Nat.log 2 n
    let dHi := Nat.clog 2 n
    (𝔼 H : ι → BitString lam,
      measureProb (A.runAt addStep H q)
        (univ.filter fun a =>
          heapMerkleVerify (fun _ b => List.ofFn (H (mtEnc b))) [] n (outRoot a) (outIdx a)
              (outLeaf₁ a) (outPath₁ a) = true ∧
            heapMerkleVerify (fun _ b => List.ofFn (H (mtEnc b))) [] n (outRoot a) (outIdx a)
              (outLeaf₂ a) (outPath₂ a) = true ∧
            outLeaf₁ a ≠ outLeaf₂ a)) ≤
      6 * (((q + 2 * dLo : ℕ) : ℝ) * Real.sqrt ((q + 2 * dLo : ℕ) : ℝ) + 2) ^ 2 / (2 : ℝ) ^ lam +
      6 * (((q + 2 * dHi : ℕ) : ℝ) * Real.sqrt ((q + 2 * dHi : ℕ) : ℝ) + 2) ^ 2 /
        (2 : ℝ) ^ lam := by
  dsimp only
  let outPos : ι × BitString lam × W → ℕ := fun a => heapPos n (outIdx a)
  have hnodeLo : Nat.log 2 n ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = lam → l₂.length = lam →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂) :=
    fun hne => hmt_node (by
      by_contra hle
      exact hne (Nat.log_eq_zero_iff.mpr (Or.inl (by omega))))
  have hnodeHi : Nat.clog 2 n ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = lam → l₂.length = lam →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂) :=
    fun hne => hmt_node (by
      by_contra hle
      exact hne (Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by omega))))
  have hLo := qrom_merkle_binding_bound lam (Nat.log 2 n) A hinit toBits mtEnc outRoot outPos
    outLeaf₁ outLeaf₂ outPath₁ outPath₂ hmt_leaf₁ hmt_leaf₂ hnodeLo q
  have hHi := qrom_merkle_binding_bound lam (Nat.clog 2 n) A hinit toBits mtEnc outRoot outPos
    outLeaf₁ outLeaf₂ outPath₁ outPath₂ hmt_leaf₁ hmt_leaf₂ hnodeHi q
  refine le_trans (expect_le_expect fun H _ => ?_) (by
    rw [expect_add_distrib]
    exact add_le_add hLo hHi)
  simp only [measureProb, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have hnn : ∀ (p : Prop) [Decidable p],
      0 ≤ if p then ‖(A.runAt addStep H q).ofLp a‖ ^ 2 else 0 := fun _ _ => by
    split_ifs <;> positivity
  by_cases h : heapMerkleVerify (fun _ b => List.ofFn (H (mtEnc b))) [] n (outRoot a) (outIdx a)
        (outLeaf₁ a) (outPath₁ a) = true ∧
      heapMerkleVerify (fun _ b => List.ofFn (H (mtEnc b))) [] n (outRoot a) (outIdx a)
        (outLeaf₂ a) (outPath₂ a) = true ∧ outLeaf₁ a ≠ outLeaf₂ a
  · rw [ite_eq_left h]
    obtain ⟨hv₁, hv₂, hne⟩ := h
    obtain ⟨hidx, hm₁⟩ := heapMerkleVerify_eq_true_iff.mp hv₁
    obtain ⟨-, hm₂⟩ := heapMerkleVerify_eq_true_iff.mp hv₂
    rcases heapDepth_eq_log_or_clog hidx with hd | hd
    · rw [hd] at hm₁ hm₂
      exact (le_of_eq (ite_eq_left ⟨hm₁, hm₂, hne⟩).symm).trans (le_add_of_nonneg_right (hnn _))
    · rw [hd] at hm₁ hm₂
      exact (le_of_eq (ite_eq_left ⟨hm₁, hm₂, hne⟩).symm).trans (le_add_of_nonneg_left (hnn _))
  · rw [ite_eq_right h]
    exact add_nonneg (hnn _) (hnn _)

end HeapMerkleBindingQrom

/-! ### Unordered compressed-database bad event `heapBcsBadDB` and stability -/

section HeapBadDB

variable {r d σ : ℕ} {Stmt Sym Chal : Type}
variable {ι_MT ι_FS : Type*} [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]

private theorem heapBcsExtractTable_update_eq_of_avoid (decSym : List Bool → Sym)
    (defaultSym : Sym) (toBits : ι_MT → List Bool) (D_MT : OracleDB ι_MT (BitString σ))
    (q₀ : ι_MT) (y₀ : BitString σ) (d n : ℕ) (rt : List Bool) (hrt : List.ofFn y₀ ≠ rt)
    (hch : ∀ p ∈ dbToTrace toBits (Function.update D_MT q₀ none),
      List.ofFn y₀ ≠ undelimit p.1 ∧ List.ofFn y₀ ≠ dropDelimited p.1) :
    heapBcsExtractTable decSym defaultSym
        (dbToTrace toBits (Function.update D_MT q₀ (some y₀))) d n rt =
      heapBcsExtractTable decSym defaultSym
        (dbToTrace toBits (Function.update D_MT q₀ none)) d n rt := by
  funext idx
  unfold heapBcsExtractTable
  by_cases hlt : idx.val < n
  · simp only [hlt, ↓reduceIte]
    exact congrFun (bcsExtractTable_update_eq_of_avoid (d := heapDepth n idx.val) decSym defaultSym
      toBits D_MT q₀ y₀ rt hrt hch) ⟨heapPos n idx.val, heapPos_lt_two_pow n idx.val⟩
  · simp only [hlt, ↓reduceIte]

/-- Single Fiat–Shamir slot round-by-round escape predicate for per-round unpadded heap sizes
`sizes`. -/
@[expose] def heapBcsBadFSAt (sizes : Fin r → ℕ) (decSym : List Bool → Sym)
    (defaultSym : Sym) (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (D_MT : OracleDB ι_MT (BitString σ)) (z : ι_FS) (c : Chal) : Prop :=
  let (x, rts, prev) := fsDecode z
  ∃ (h1 : 0 < rts.length) (h2 : rts.length ≤ r), prev.length + 1 = rts.length ∧
    let tr := dbToTrace toBits D_MT
    let pref := heapBcsExtractTranscript sizes decSym defaultSym d tr rts.dropLast prev
    let π := heapBcsExtractTable decSym defaultSym tr d (sizes ⟨rts.length - 1, by omega⟩)
      (rts.getLast (List.ne_nil_of_length_pos h1))
    doomed x pref ∧ ¬ goodStep x pref π c

/-- Unordered Fiat–Shamir round-by-round escape bad event on `(D_MT, D_FS)` for per-round unpadded
heap sizes `sizes`. -/
@[expose] def heapBcsBadFS (sizes : Fin r → ℕ) (decSym : List Bool → Sym)
    (defaultSym : Sym) (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (Ds : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) : Prop :=
  ∃ z : ι_FS, ∃ c : Chal, Ds.2 z = some c ∧
    heapBcsBadFSAt sizes decSym defaultSym toBits fsDecode doomed goodStep Ds.1 z c

/-- Combined unordered compressed-database bad event `bcsBadColl ∨ heapBcsBadFS`. -/
@[expose] def heapBcsBadDB (sizes : Fin r → ℕ) (decSym : List Bool → Sym)
    (defaultSym : Sym) (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (Ds : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) : Prop :=
  bcsBadColl toBits Ds.1 ∨ heapBcsBadFS sizes decSym defaultSym toBits fsDecode doomed goodStep Ds

/-- Global two-channel compressed-oracle stability bound for `heapBcsBadDB` (original adaptation of
`norm_projTwoDB_bcsBadDB_le` to unpadded per-round heap sizes, after [CMS2019] and [Zhandry2019],
locators not verified): after `k` interleaved queries, `‖projTwoDB heapBcsBadDB (compTwoRun A k)‖`
is at most `(Q_MT * √(6 * (3 * Q_MT + r * Q_FS) / 2^σ) + Q_FS * √(6 * ε)) * ‖A.init‖`. -/
theorem norm_projTwoDB_heapBcsBadDB_le [Fintype Chal] [DecidableEq Chal] [AddCommGroup Chal]
    {W : Type*} [Fintype W] (R_FS : QromRange Chal) (sizes : Fin r → ℕ)
    (decSym : List Bool → Sym) (defaultSym : Sym) (toBits : ι_MT → List Bool)
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal)
    (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    [∀ x pref π, DecidablePred (goodStep x pref π)]
    [DecidablePred (heapBcsBadDB (σ := σ) sizes decSym defaultSym toBits fsDecode doomed goodStep)]
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x pref π, doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (k : ℕ) :
    ‖projTwoDB (heapBcsBadDB sizes decSym defaultSym toBits fsDecode doomed goodStep)
        (compTwoRun A k)‖ ≤
      ((schedCountChan1 A.sched k : ℝ) *
          Real.sqrt (6 * (3 * (schedCountChan1 A.sched k : ℝ) +
            (r : ℝ) * (schedCountChan2 A.sched k : ℝ)) / (2 : ℝ) ^ σ) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * ε)) * ‖A.init‖ :=
  norm_projTwoDB_bcsBadDBWith_le (r := r)
    (Bad := heapBcsBadDB sizes decSym defaultSym toBits fsDecode doomed goodStep) R_FS
    (fun i tr rt => heapBcsExtractTable decSym defaultSym tr d
      (if hi : i < r then sizes ⟨i, hi⟩ else 0) rt)
    toBits fsDecode doomed goodStep
    (fun _ D_MT q₀ y₀ rt hrt hch =>
      heapBcsExtractTable_update_eq_of_avoid decSym defaultSym toBits D_MT q₀ y₀ d _ rt hrt hch)
    (fun _ => or_congr_right (exists_congr fun z => exists_congr fun _ =>
      and_congr_right fun _ => by
        unfold heapBcsBadFSAt bcsBadFSAtWith heapBcsExtractTranscript
        rcases fsDecode z with ⟨x, rts, prev⟩
        dsimp only
        have hlast (h1 : 0 < rts.length) :
            rts.getLastD [] = rts.getLast (List.ne_nil_of_length_pos h1) := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast, Option.getD_some]
        constructor
        · rintro ⟨h1, h2, hpl, hdm, hng⟩
          refine ⟨h1, h2, hpl, hdm, ?_⟩
          simpa only [show rts.length - 1 < r by omega, ↓reduceDIte, hlast h1] using hng
        · rintro ⟨h1, h2, hpl, hdm, hng⟩
          refine ⟨h1, h2, hpl, hdm, ?_⟩
          simpa only [show rts.length - 1 < r by omega, ↓reduceDIte, hlast h1] using hng))
    hε0 hε A k

omit [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS] in
/-- If `¬ heapBcsBadDB` and all `r` Fiat–Shamir slots are recorded in `D_FS`, then the full
heap-extracted transcript remains `doomed`. -/
theorem heapBcs_doomed_of_not_badDB {sizes : Fin r → ℕ} {decSym : List Bool → Sym}
    {defaultSym : Sym} {toBits : ι_MT → List Bool} {fsDecode : ι_FS → BCSFSQuery Stmt Chal}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {D_MT : OracleDB ι_MT (BitString σ)} {D_FS : OracleDB ι_FS Chal}
    (hno : ¬ heapBcsBadDB sizes decSym defaultSym toBits fsDecode doomed goodStep (D_MT, D_FS))
    {x : Stmt} (roots : Fin r → List Bool) (chals : Fin r → Chal) (fsSlot : Fin r → ι_FS)
    (hfs : ∀ j, D_FS (fsSlot j) = some (chals j))
    (hdec : ∀ j, fsDecode (fsSlot j) =
      (x, rootPrefix roots j, List.ofFn (prefixChallenges chals j)))
    (hinit : doomed x [])
    (hstep : ∀ x' pref π c, doomed x' pref → goodStep x' pref π c → doomed x' (pref ++ [(π, c)])) :
    doomed x (List.ofFn fun j : Fin r =>
      (heapBcsExtractOracles sizes decSym defaultSym (dbToTrace toBits D_MT) d roots j,
        chals j)) := by
  refine doomed_of_validFSChain (guard := fun _ => True) hstep
    (trFS := List.ofFn fun j : Fin r => (fsDecode (fsSlot j), chals j))
    (fun e he => ?_) trivial hinit ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    rcases hdz : fsDecode (fsSlot j) with ⟨x', rts, prev⟩
    dsimp only [heapFSEntryGood]
    intro h1 h2 hpl _ hdm
    by_contra hng
    refine hno (Or.inr ⟨fsSlot j, chals j, hfs j, ?_⟩)
    unfold heapBcsBadFSAt
    rw [hdz]
    exact ⟨h1, h2, hpl, hdm, hng⟩
  · refine ⟨by simp only [List.length_ofFn], fun i hi => ?_⟩
    have hir : i < r := by simpa only [List.length_ofFn] using hi
    refine List.mem_ofFn.mpr ⟨⟨i, hir⟩, ?_⟩
    rw [hdec ⟨i, hir⟩, rootPrefix_eq_take_ofFn, List.getElem_ofFn]
    refine congrArg (fun l => ((x, (List.ofFn roots).take (i + 1), l), chals ⟨i, hir⟩)) ?_
    refine List.ext_getElem (by simp only [List.length_ofFn, List.length_take,
      Nat.min_eq_left hir.le]) fun k _ _ => ?_
    simp only [List.getElem_ofFn, List.getElem_take, prefixChallenges]

end HeapBadDB

/-! ### Inline odd-`n = 3` non-vacuity witness for `qrom_heapMerkle_binding_bound` -/

section BindingWitness

private abbrev HeapBindDom : Type := Bool ⊕ (BitString 12 × BitString 12)

private def heapBindToBits : HeapBindDom → List Bool
  | .inl b => [b]
  | .inr (x, y) => encProd encBits encBits (List.ofFn x, List.ofFn y)

private noncomputable def heapBindEnc : List Bool → HeapBindDom :=
  Function.invFun heapBindToBits

private noncomputable def heapBindAlg : QuantumOracleAlg HeapBindDom (BitString 12) Unit where
  queries := 2
  init := ket (Sum.inl false, 0, ())
  unitary _ := LinearIsometry.id

-- Non-vacuity witness for `qrom_heapMerkle_binding_bound` at odd `n = 3` (not a power of two;
-- mixed leaf depths `heapDepth 3 0 = 1` and `heapDepth 3 1 = 2`), `lam = 12`, `q = 2`:
-- `0 < LHS ≤ RHS < 1`.
private example :
    let d0 : List Bool := List.ofFn (0 : BitString 12)
    let lhs : ℝ := 𝔼 H : HeapBindDom → BitString 12,
      measureProb (heapBindAlg.runAt addStep H 2)
        (univ.filter fun _ =>
          heapMerkleVerify (fun _ b => List.ofFn (H (heapBindEnc b))) [] 3 d0 0 [false] [d0] =
              true ∧
            heapMerkleVerify (fun _ b => List.ofFn (H (heapBindEnc b))) [] 3 d0 0 [true] [d0] =
              true ∧
            ([false] : List Bool) ≠ [true])
    let dLo := Nat.log 2 3
    let dHi := Nat.clog 2 3
    let rhs : ℝ :=
      6 * (((2 + 2 * dLo : ℕ) : ℝ) * Real.sqrt ((2 + 2 * dLo : ℕ) : ℝ) + 2) ^ 2 / (2 : ℝ) ^ 12 +
      6 * (((2 + 2 * dHi : ℕ) : ℝ) * Real.sqrt ((2 + 2 * dHi : ℕ) : ℝ) + 2) ^ 2 / (2 : ℝ) ^ 12
    (¬ ∃ m : ℕ, 3 = 2 ^ m) ∧ heapDepth 3 0 = 1 ∧ heapDepth 3 1 = 2 ∧
      0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  intro d0 lhs dLo dHi rhs
  have hnotpow : ¬ ∃ m : ℕ, 3 = 2 ^ m := fun ⟨m, hm⟩ => by
    match m with
    | 0 | 1 => norm_num at hm
    | m + 2 =>
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left 2 m)
      omega
  have hleaf (b : Bool) : heapBindToBits (heapBindEnc [b]) = [b] :=
    Function.invFun_eq ⟨.inl b, rfl⟩
  have hnode : 1 < 3 → ∀ l₁ l₂ : List Bool, l₁.length = 12 → l₂.length = 12 →
      heapBindToBits (heapBindEnc (encProd encBits encBits (l₁, l₂))) =
        encProd encBits encBits (l₁, l₂) := fun _ l₁ l₂ h1 h2 =>
    Function.invFun_eq ⟨.inr (BitString.ofList 12 l₁, BitString.ofList 12 l₂), by
      simp only [heapBindToBits, BitString.ofFn_ofList h1, BitString.ofFn_ofList h2]⟩
  have hver (leaf : List Bool) :
      heapMerkleVerify (fun _ _ => d0) [] 3 d0 0 leaf [d0] = true := by
    rw [heapMerkleVerify_eq_true_iff, merkleVerify_eq_true_iff,
      show heapDepth 3 0 = 1 from by decide, show heapPos 3 0 = 1 from by decide]
    exact ⟨by decide, rfl, by decide, fun _ hs => by rw [List.mem_singleton.mp hs], rfl⟩
  have hle := qrom_heapMerkle_binding_bound 12 3 heapBindAlg (norm_ket _).le
    heapBindToBits heapBindEnc (fun _ => d0) (fun _ => 0) (fun _ => [false]) (fun _ => [true])
    (fun _ => [d0]) (fun _ => [d0]) (fun _ => hleaf false) (fun _ => hleaf true) hnode 2
  refine ⟨hnotpow, by decide, by decide, ?_, hle, ?_⟩
  · dsimp only [lhs]
    refine Finset.expect_pos' (fun _ _ => measureProb_nonneg _ _)
      ⟨fun _ => 0, @Finset.mem_univ _ _ _, ?_⟩
    have hrun : heapBindAlg.runAt addStep (fun _ => 0) 2 = ket (Sum.inl false, 0, ()) := by
      simp only [QuantumOracleAlg.runAt, runValue, heapBindAlg, LinearIsometry.id_apply,
        valueOracle_addStep_ket, add_zero]
    dsimp only
    rw [Finset.filter_true_of_mem (fun _ _ => ⟨hver [false], hver [true], by decide⟩),
      measureProb_univ, hrun, norm_ket, one_pow]
    exact zero_lt_one
  · have hlo : dLo = 1 := by decide
    have hhi : dHi = 2 := by decide
    have hs4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hs6 : Real.sqrt (6 : ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hs6_nn : 0 ≤ Real.sqrt (6 : ℝ) := Real.sqrt_nonneg _
    dsimp only [rhs]
    rw [hlo, hhi]
    norm_num [hs4]
    nlinarith

end BindingWitness

end Cslib.Crypto.Protocols.BCS.HeapMerkle
