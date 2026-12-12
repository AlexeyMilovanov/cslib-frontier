/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Crypto.Computational.Lattice.MR07Shorten
public import CslibFrontier.Crypto.Computational.SIS.MR07Core
public import CslibFrontier.Foundations.Data.List.DotProduct
public import CslibFrontier.Foundations.Data.Matrix.RowTable

import Mathlib.Data.List.GetD

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Basis Shortening Helpers for the Micciancio–Regev Reduction

Executable polynomial-time implementations on row-major `IntTable`s of the deterministic basis
shortening primitives in `CslibFrontier.Crypto.Computational.Lattice.MR07Shorten` (supporting
the finite-parameter reduction step toward `[MicciancioRegev2007]` Lemma 5.10, p. 24):

* Row-major `IntTable` column helpers (`intTableCol`, `intTableColSqNorm`, `intTableMaxColSqNorm`,
  `intTableMaxSqNormIdx`) matching `MR07Shorten.maxSqNormIndex`.
* Strict-PPT rational orthogonal target `ratOrthoTargetIntTable` matching
  `MR07Shorten.ratOrthoTarget`, reusing `RationalElimination.{rowDenomProd_computableInPolyTime,
  clearRow_computableInPolyTime}`.
* Strict-PPT guarded column update `guardedUpdateIntTable` (using Bird's staged determinant
  `detRows_polytime`) preserving unconditional well-formedness and column-norm bounds and
  matching `MR07Shorten.shortenGuardedStep` column-by-column.
* Cubic `IntTable.enc` encoding-length bound `length_intTableEnc_le_of_colSqNorm_le` for
  `IsPPTOn.iterateWith_spec`.
-/

public section

namespace Cslib.Crypto.SIS.MR07

open Cslib Cslib.LinearAlgebra Cslib.Crypto Cslib.Crypto.MR07Shorten Mathlib.Tactic.Matrix
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Cslib.LinearAlgebra.IntTable Cslib.LinearAlgebra.RatTable
open scoped BigOperators _root_.Matrix RealInnerProductSpace

attribute [local irreducible] encRat encIntBin encNat encUnary IntTable.enc RatTable.enc

private theorem foldl_max_le_nat (l : List ℕ) (f : ℕ → ℕ) (a B : ℕ) (ha : a ≤ B)
    (hf : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc j => max acc (f j)) a ≤ B :=
  List.foldlRecOn (motive := fun acc => acc ≤ B) l (fun acc j => max acc (f j)) ha
    fun _ hacc x hx => max_le hacc (hf x hx)

/-! ### 1. Row-major `IntTable` column helpers and `RowTable.ofMatrix` bridge -/

/-- A well-formed `n × n` `IntTable` equals `RowTable.ofMatrix` of its entry matrix. -/
theorem intTable_eq_ofMatrix_of_wellFormed {n : ℕ} (T : IntTable)
    (hr : T.numRows = n) (hc : T.numCols = n) (hwf : T.WellFormed) :
    T = RowTable.ofMatrix (Matrix.of fun i j : Fin n => T.entry i.val j.val) :=
  RowTable.eq_of_wellFormed_of_entry_eq hwf (RowTable.wellFormed_ofMatrix _) hr hc
    fun i hi j hj => by
      rw [RowTable.entry_ofMatrix_of_lt _ (hr ▸ hi) (hc ▸ hj), Matrix.of_apply]

/-- Column `j` of a row-major `IntTable`, matching `MR07.intCol T.toMatrix`. -/
def intTableCol (T : IntTable) (j : ℕ) : List ℤ :=
  (List.range T.numRows).map fun i => T.entry i j

/-- Exact squared Euclidean norm of column `j` of `T` (as `ℕ`). -/
def intTableColSqNorm (T : IntTable) (j : ℕ) : ℕ :=
  let c := intTableCol T j
  (ListMatrix.dotProduct T.numRows c c).natAbs

/-- Maximum squared column norm across all columns `j < T.numCols` (as `ℕ`). -/
def intTableMaxColSqNorm (T : IntTable) : ℕ :=
  (List.range T.numCols).foldl (fun acc j => max acc (intTableColSqNorm T j)) 0

/-- Column index `iStar < T.numCols` maximizing squared Euclidean column norm. -/
def intTableMaxSqNormIdx (T : IntTable) : ℕ :=
  (List.range T.numCols).foldl
    (fun best j => if intTableColSqNorm T best < intTableColSqNorm T j then j else best) 0

/-- `intTableColSqNorm T j` equals the sum of squared `natAbs` entries in column `j`. -/
theorem intTableColSqNorm_eq_sum_sq (T : IntTable) (j : ℕ) :
    intTableColSqNorm T j = ((List.range T.numRows).map fun i => (T.entry i j).natAbs ^ 2).sum := by
  dsimp only [intTableColSqNorm]
  rw [ListMatrix.dotProduct_eq_sum_map_range]
  have hget : ∀ i < T.numRows, (intTableCol T j).getD i 0 = T.entry i j := fun i hi => by
    have hlen : i < (intTableCol T j).length := by simp [intTableCol, hi]
    rw [List.getD_eq_getElem _ _ hlen]
    simp [intTableCol]
  have hmap_eq :
      ((List.range T.numRows).map fun i =>
        (intTableCol T j).getD i 0 * (intTableCol T j).getD i 0) =
      ((List.range T.numRows).map fun i => (((T.entry i j).natAbs ^ 2 : ℕ) : ℤ)) := by
    refine List.map_congr_left fun i hi => ?_
    rw [hget i (List.mem_range.mp hi), Nat.cast_pow, sq, Int.natAbs_mul_self']
  rw [hmap_eq]
  have hsum_cast :
      (((List.range T.numRows).map fun i => (((T.entry i j).natAbs ^ 2 : ℕ) : ℤ)).sum) =
      ((((List.range T.numRows).map fun i => (T.entry i j).natAbs ^ 2).sum : ℕ) : ℤ) := by
    rw [List.sum_map_range, List.sum_map_range, Nat.cast_sum]
  rw [hsum_cast, Int.natAbs_natCast]

/-- Every column squared norm `j < T.numCols` is at most `intTableMaxColSqNorm T`. -/
theorem intTableColSqNorm_le_max (T : IntTable) {j : ℕ} (hj : j < T.numCols) :
    intTableColSqNorm T j ≤ intTableMaxColSqNorm T := by
  have hfold : ∀ (l : List ℕ) (a : ℕ),
      a ≤ l.foldl (fun acc k => max acc (intTableColSqNorm T k)) a ∧
      ∀ x ∈ l,
        intTableColSqNorm T x ≤ l.foldl (fun acc k => max acc (intTableColSqNorm T k)) a := by
    intro l
    induction l with
    | nil =>
      intro a
      simp
    | cons y ys ih =>
      intro a
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max a (intTableColSqNorm T y))
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact (le_max_right _ _).trans h1
      · exact h2 x hmem
  exact (hfold (List.range T.numCols) 0).2 j (List.mem_range.mpr hj)

/-- `intTableMaxColSqNorm T` is at most `B` whenever every column squared norm is at most `B`. -/
theorem intTableMaxColSqNorm_le (T : IntTable) {B : ℕ}
    (h : ∀ j < T.numCols, intTableColSqNorm T j ≤ B) :
    intTableMaxColSqNorm T ≤ B :=
  foldl_max_le_nat (List.range T.numCols) (intTableColSqNorm T) 0 B (Nat.zero_le B)
    fun j hj => h j (List.mem_range.mp hj)

/-- For any nonempty-column table `T`, `intTableMaxSqNormIdx T < T.numCols`. -/
theorem intTableMaxSqNormIdx_lt (T : IntTable) (hpos : 0 < T.numCols) :
    intTableMaxSqNormIdx T < T.numCols := by
  refine List.foldlRecOn (motive := fun best => best < T.numCols) _ _ hpos
    fun best hbest j hj => ?_
  split_ifs
  · exact List.mem_range.mp hj
  · exact hbest

@[local fun_prop]
private theorem computableInPolyTime_intTableEntry :
    ComputableInPolyTime (fun p : (IntTable × ℕ) × ℕ => p.1.1.entry p.1.2 p.2)
      (encProd (encProd IntTable.enc encUnary) encUnary) encIntBin := by
  change ComputableInPolyTime (fun p : (IntTable × ℕ) × ℕ => Cslib.rowEntry p.1.1.rows p.1.2 p.2)
    (encProd (encProd IntTable.enc encUnary) encUnary) encIntBin
  exact computableInPolyTime_rowEntry (by fun_prop) (by fun_prop) (by fun_prop)

/-- Polynomial-time certificate for extracting column `j` of a row-major `IntTable`. -/
private theorem computableInPolyTime_intTableCol :
    ComputableInPolyTime (fun p : IntTable × ℕ => intTableCol p.fst p.snd)
      (encProd IntTable.enc encUnary) (encList encIntBin) := by
  realize_ppt [intTableCol]

/-- Polynomial-time certificate for `intTableColSqNorm`. -/
@[local fun_prop]
theorem computableInPolyTime_intTableColSqNorm :
    ComputableInPolyTime (fun p : IntTable × ℕ => intTableColSqNorm p.1 p.2)
      (encProd IntTable.enc encUnary) encNat := by
  have _ := computableInPolyTime_intTableCol
  realize_ppt [intTableColSqNorm]

private theorem length_intTableEnc_eq (T : IntTable) :
    (IntTable.enc T).length =
      2 * T.numRows + 1 + (2 * T.numCols + 1 + (encList (encList encIntBin) T.rows).length) := by
  rw [IntTable.enc_apply, length_encProd, length_encProd, encUnary_apply, List.length_replicate,
    encUnary_apply, List.length_replicate]

private theorem natAbs_entry_lt_two_pow_enc (T : IntTable) (i j : ℕ) :
    (T.entry i j).natAbs < 2 ^ (IntTable.enc T).length := by
  set L := (IntTable.enc T).length
  have hL_eq : L =
      2 * T.numRows + 1 + (2 * T.numCols + 1 + (encList (encList encIntBin) T.rows).length) :=
    length_intTableEnc_eq T
  have hrows_le : (encList (encList encIntBin) T.rows).length ≤ L := by omega
  unfold RowTable.entry
  by_cases hi : i < T.rows.length
  · rw [List.getD_eq_getElem _ _ hi]
    by_cases hj : j < T.rows[i].length
    · rw [List.getD_eq_getElem _ _ hj]
      have hmem_row : T.rows[i] ∈ T.rows := List.getElem_mem hi
      have hmem_z : T.rows[i][j] ∈ T.rows[i] := List.getElem_mem hj
      have hlen_z : (encIntBin T.rows[i][j]).length ≤ (encList encIntBin T.rows[i]).length :=
        SizedListEncoding.length_elem_le T.rows[i] _ hmem_z
      have hlen_r :
          (encList encIntBin T.rows[i]).length ≤ (encList (encList encIntBin) T.rows).length :=
        SizedListEncoding.length_elem_le T.rows _ hmem_row
      rw [length_encIntBin] at hlen_z
      have hsize : T.rows[i][j].natAbs.size ≤ L := by omega
      exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hsize)
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
  · rw [List.getD_eq_default T.rows [] (by omega), List.getD_nil]
    simp

private theorem intTableColSqNorm_le_numRows_mul_two_pow (T : IntTable) (j : ℕ) :
    intTableColSqNorm T j ≤ T.numRows * 2 ^ (2 * (IntTable.enc T).length) := by
  set L := (IntTable.enc T).length
  rw [intTableColSqNorm_eq_sum_sq]
  refine (List.sum_le_length_nsmul _ (2 ^ (2 * L)) fun x hx => ?_).trans (by simp)
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  have habs := natAbs_entry_lt_two_pow_enc T i j
  have hsq : (T.entry i j).natAbs ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left habs.le 2
  simpa only [← pow_mul, mul_comm L 2] using hsq

private theorem intTableColSqNorm_lt_two_pow (T : IntTable) (j : ℕ) :
    intTableColSqNorm T j < 2 ^ (3 * (IntTable.enc T).length + 1) := by
  set L := (IntTable.enc T).length
  have hL_eq : L =
      2 * T.numRows + 1 + (2 * T.numCols + 1 + (encList (encList encIntBin) T.rows).length) :=
    length_intTableEnc_eq T
  have hnr_le : T.numRows ≤ L := by omega
  have h1 := intTableColSqNorm_le_numRows_mul_two_pow T j
  have hnr_lt : T.numRows < 2 ^ (L + 1) :=
    hnr_le.trans_lt (Nat.lt_two_pow_self.trans
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self L)))
  have hmul : T.numRows * 2 ^ (2 * L) < 2 ^ (L + 1) * 2 ^ (2 * L) :=
    Nat.mul_lt_mul_of_pos_right hnr_lt (Nat.two_pow_pos _)
  have hpow : 2 ^ (L + 1) * 2 ^ (2 * L) = 2 ^ (3 * L + 1) := by
    rw [← pow_add]
    congr 1
    omega
  exact h1.trans_lt (hpow ▸ hmul)

private theorem computableInPolyTime_intTableColsFoldl {β : Type} {encB : β ↪ List Bool}
    (init : β) (step : IntTable → β → ℕ → β) (B : IntTable → ℕ)
    (hstep : ComputableInPolyTime (fun q : (IntTable × β) × ℕ => step q.1.1 q.1.2 q.2)
      (encProd (encProd IntTable.enc encB) encUnary) encB)
    (hB : PolyBounded (fun T : IntTable => (IntTable.enc T).length) B)
    (hbound : ∀ T i, i ≤ (List.range T.numCols).length →
      (encB (((List.range T.numCols).take i).foldl (step T) init)).length ≤ B T) :
    ComputableInPolyTime (fun T : IntTable => (List.range T.numCols).foldl (step T) init)
      IntTable.enc encB :=
  ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encB) (encL := encList encUnary)
    (encP := IntTable.enc) (par := id) (list := fun T => List.range T.numCols)
    (init := fun _ => init) (step := step) (by fun_prop) (by fun_prop) (.const init)
    hstep hB hbound

/-- Polynomial-time certificate for `intTableMaxColSqNorm`. -/
theorem computableInPolyTime_intTableMaxColSqNorm :
    ComputableInPolyTime intTableMaxColSqNorm IntTable.enc encNat := by
  have hstep : ComputableInPolyTime
      (fun q : (IntTable × ℕ) × ℕ => max q.1.2 (intTableColSqNorm q.1.1 q.2))
      (encProd (encProd IntTable.enc encNat) encUnary) encNat := by
    refine (by realize_ppt : ComputableInPolyTime
      (fun q : (IntTable × ℕ) × ℕ =>
        if q.1.2 < intTableColSqNorm q.1.1 q.2 then intTableColSqNorm q.1.1 q.2 else q.1.2)
      (encProd (encProd IntTable.enc encNat) encUnary) encNat).of_enc_eq fun q =>
      congrArg encNat ?_
    by_cases h : q.1.2 < intTableColSqNorm q.1.1 q.2
    · simp [h, max_eq_right h.le]
    · simp [h, max_eq_left (Nat.le_of_not_lt h)]
  refine computableInPolyTime_intTableColsFoldl (encB := encNat) 0
    (fun T acc j => max acc (intTableColSqNorm T j))
    (fun T => 3 * (IntTable.enc T).length + 1) hstep
    (PolyBounded.of_forall_le 3 1 fun T => by simp) fun T i _ => ?_
  refine length_encNat_le_of_lt_two_pow <|
    List.foldlRecOn (motive := fun acc => acc < 2 ^ (3 * (IntTable.enc T).length + 1)) _ _
      (Nat.pow_pos (by decide : 0 < 2)) fun _ hacc x _ =>
      max_lt hacc (intTableColSqNorm_lt_two_pow T x)

/-- Polynomial-time certificate for `intTableMaxSqNormIdx`. -/
@[local fun_prop]
theorem computableInPolyTime_intTableMaxSqNormIdx :
    ComputableInPolyTime intTableMaxSqNormIdx IntTable.enc encUnary := by
  have hstep : ComputableInPolyTime
      (fun q : (IntTable × ℕ) × ℕ =>
        if intTableColSqNorm q.1.1 q.1.2 < intTableColSqNorm q.1.1 q.2 then q.2 else q.1.2)
      (encProd (encProd IntTable.enc encUnary) encUnary) encUnary := by
    realize_ppt
  refine computableInPolyTime_intTableColsFoldl (encB := encUnary) 0
    (fun T best j => if intTableColSqNorm T best < intTableColSqNorm T j then j else best)
    (fun T => (IntTable.enc T).length) hstep
    (PolyBounded.of_forall_le 1 1 fun T => by simp) fun T i _ => ?_
  have hres_le : ((List.range T.numCols).take i).foldl
      (fun best j => if intTableColSqNorm T best < intTableColSqNorm T j then j else best) 0 ≤
      T.numCols := by
    refine List.foldlRecOn (motive := fun best => best ≤ T.numCols) _ _
      (Nat.zero_le _) fun _ hbest x hx => ?_
    split_ifs
    · exact (List.mem_range.mp (List.mem_of_mem_take hx)).le
    · exact hbest
  have hnc_le : T.numCols ≤ (IntTable.enc T).length := by
    have hL := length_intTableEnc_eq T
    omega
  simpa [encUnary_apply] using hres_le.trans hnc_le

/-- Exact cast equality between `intTableColSqNorm T j` and `MR07Shorten.sqNormRat`. -/
private theorem intTableColSqNorm_cast_eq_sqNormRat {m : ℕ} (T : IntTable)
    (hr : T.numRows = m + 1) (j : Fin (m + 1)) :
    ((intTableColSqNorm T j.val : ℕ) : ℚ) =
      MR07Shorten.sqNormRat (fun k : Fin (m + 1) => (T.entry k.val j.val : ℚ)) := by
  rw [intTableColSqNorm_eq_sum_sq, hr, List.sum_map_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]

/-- Exact real cast equality between `intTableColSqNorm T j` and `‖intCol TMat j‖²`. -/
theorem intTableColSqNorm_cast_eq_norm_sq {n : ℕ} (T : IntTable)
    (hr : T.numRows = n) (j : Fin n) :
    ((intTableColSqNorm T j.val : ℕ) : ℝ) =
      ‖intCol (Matrix.of fun i k : Fin n => T.entry i.val k.val) j‖ ^ 2 := by
  rw [intTableColSqNorm_eq_sum_sq, hr, List.sum_map_range, Nat.cast_sum,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [intCol, Real.norm_eq_abs, sq]

/-- Exact equality between executable `intTableMaxSqNormIdx T` and `MR07Shorten.maxSqNormIndex`. -/
theorem intTableMaxSqNormIdx_eq_maxSqNormIndex {m : ℕ} (T : IntTable)
    (hr : T.numRows = m + 1) (hc : T.numCols = m + 1) :
    intTableMaxSqNormIdx T =
      (MR07Shorten.maxSqNormIndex
        (fun j k : Fin (m + 1) => (T.entry k.val j.val : ℚ))).val := by
  let S : Fin (m + 1) → Fin (m + 1) → ℚ := fun j k => (T.entry k.val j.val : ℚ)
  have hfold_eq : ∀ (l : List (Fin (m + 1))) (init : Fin (m + 1)),
      (l.map Fin.val).foldl
        (fun best j => if intTableColSqNorm T best < intTableColSqNorm T j then j else best)
        init.val =
      (l.foldl
        (fun best j =>
          if MR07Shorten.sqNormRat (S best) < MR07Shorten.sqNormRat (S j) then j else best)
        init).val := by
    intro l
    induction l with
    | nil =>
      intro init
      rfl
    | cons j rest ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons]
      have hcmp : (intTableColSqNorm T init.val < intTableColSqNorm T j.val) ↔
          (MR07Shorten.sqNormRat (S init) < MR07Shorten.sqNormRat (S j)) := by
        rw [← Nat.cast_lt (α := ℚ), intTableColSqNorm_cast_eq_sqNormRat T hr init,
          intTableColSqNorm_cast_eq_sqNormRat T hr j]
      by_cases h : intTableColSqNorm T init.val < intTableColSqNorm T j.val
      · have h' : MR07Shorten.sqNormRat (S init) < MR07Shorten.sqNormRat (S j) := hcmp.mp h
        simp only [h, h', ↓reduceIte]
        exact ih j
      · have h' : ¬ MR07Shorten.sqNormRat (S init) < MR07Shorten.sqNormRat (S j) :=
          fun hc' => h (hcmp.mpr hc')
        simp only [h, h', ↓reduceIte]
        exact ih init
  have hmap_finRange : (List.finRange (m + 1)).map Fin.val = List.range (m + 1) := by
    apply List.ext_getElem <;> simp
  dsimp only [intTableMaxSqNormIdx, MR07Shorten.maxSqNormIndex]
  rw [hc, ← hmap_finRange]
  exact hfold_eq (List.finRange (m + 1)) 0

/-! ### 2. Strict-PPT `ratOrthoTargetIntTable` matching `MR07Shorten.ratOrthoTarget` -/

/-- Direct `ComputableInPolyTime` certificate for `MR07Shorten.ratOrthoScale`. -/
private theorem computableInPolyTime_ratOrthoScale :
    ComputableInPolyTime (fun p : ℚ × ℚ => MR07Shorten.ratOrthoScale p.fst p.snd)
      (encProd encRat encRat) encRat := by
  have _ : ComputableInPolyTime (fun z : ℤ => z.toNat) encIntBin encNat :=
    (by realize_ppt : ComputableInPolyTime
      (fun z : ℤ => if z < 0 then 0 else z.natAbs) encIntBin encNat).of_enc_eq fun z =>
      congrArg encNat (by
        by_cases h : z < 0
        · simp [h, Int.toNat_of_nonpos h.le]
        · simp only [h, ↓reduceIte]
          omega)
  have _ : ComputableInPolyTime (fun n : ℕ => (n : ℚ)) encNat encRat :=
    (rat_intCast.comp intBin_natCast).of_enc_eq fun _ => by simp
  realize_ppt [MR07Shorten.ratOrthoScale]

/-- Denominator-clearing exact rational squared norm of `v : List ℚ` (first `n` coordinates),
reusing `BareissElimination.{rowDenomProd, clearRow}` and a single integer dot product. -/
private def sqNormRatList (n : ℕ) (v : List ℚ) : ℚ :=
  let D := rowDenomProd v
  let vNum := clearRow v
  Rat.divInt (ListMatrix.dotProduct n vNum vNum) ((D * D : ℕ) : ℤ)

/-- `sqNormRatList n v` equals `MR07Shorten.sqNormRat` on the zero-padded coordinates of `v`. -/
private theorem sqNormRatList_eq_sqNormRat (n : ℕ) (v : List ℚ) :
    sqNormRatList n v = MR07Shorten.sqNormRat (fun k : Fin n => v.getD k.val 0) := by
  set D := rowDenomProd v
  have hDpos : 0 < D := rowDenomProd_pos v
  have hDQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  dsimp only [sqNormRatList, MR07Shorten.sqNormRat, clearRow]
  rw [Rat.divInt_eq_div, ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range,
    Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.val < v.length
  · have hlen : k.val < (v.map fun q => q.num * Int.ofNat (D / q.den)).length := by simp [hk]
    rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hk]
    simp only [List.getElem_map, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    have hcast : ((v[k.val].num * Int.ofNat (D / v[k.val].den) : ℤ) : ℚ) = (D : ℚ) * v[k.val] :=
      cast_clearRow_mem (List.getElem_mem hk)
    rw [show (v[k.val].num : ℚ) * ((Int.ofNat (D / v[k.val].den) : ℤ) : ℚ) =
        ((v[k.val].num * Int.ofNat (D / v[k.val].den) : ℤ) : ℚ) by
      push_cast
      rfl, hcast]
    change ((D : ℚ) * v[k.val] * ((D : ℚ) * v[k.val])) / ((D : ℚ) * (D : ℚ)) = v[k.val] ^ 2
    field_simp [hDQ]
  · have hlen : (v.map fun q => q.num * Int.ofNat (D / q.den)).length ≤ k.val := by
      simp only [List.length_map]
      omega
    rw [List.getD_eq_default _ _ hlen, List.getD_eq_default _ _ (by omega)]
    simp

/-- Polynomial-time certificate for `sqNormRatList`. -/
private theorem computableInPolyTime_sqNormRatList :
    ComputableInPolyTime (fun p : ℕ × List ℚ => sqNormRatList p.fst p.snd)
      (encProd encUnary (encList encRat)) encRat := by
  have _ := rowDenomProd_computableInPolyTime
  have _ := clearRow_computableInPolyTime
  have _ := intBin_natCast
  realize_ppt [sqNormRatList]

/-- Build the `(T.numCols - 1) × T.numRows` `RatTable` whose rows are the columns `j ≠ iStar`
of row-major `IntTable` `T` (matching `MR07Shorten.omitRowTable`). -/
private def omitColAsRatRows (T : IntTable) (iStar : ℕ) : RatTable :=
  let m := T.numCols - 1
  ⟨m, T.numRows,
    (List.range m).map fun a =>
      let j := if a < iStar then a else a + 1
      (List.range T.numRows).map fun k => (T.entry k j : ℚ)⟩

private theorem computableInPolyTime_omitColAsRatRows :
    ComputableInPolyTime (fun p : IntTable × ℕ => omitColAsRatRows p.1 p.2)
      (encProd IntTable.enc encUnary) RatTable.enc := by
  have _ := rat_intCast
  realize_ppt [omitColAsRatRows]

private theorem omitColAsRatRows_eq_omitRowTable {m : ℕ} (T : IntTable)
    (hr : T.numRows = m + 1) (hc : T.numCols = m + 1) (iStar : Fin (m + 1)) :
    omitColAsRatRows T iStar.val =
      MR07Shorten.omitRowTable (fun j k : Fin (m + 1) => (T.entry k.val j.val : ℚ)) iStar := by
  cases T with
  | mk numRows numCols rows =>
    dsimp only at hr hc
    subst hr
    subst hc
    dsimp only [omitColAsRatRows, MR07Shorten.omitRowTable]
    have hm : m + 1 - 1 = m := by omega
    rw [hm]
    congr 1
    apply List.ext_getElem
    · simp
    · intro a ha1 ha2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        have hsucc : (iStar.succAbove ⟨a, by simpa using ha2⟩).val =
            if a < iStar.val then a else a + 1 := by
          by_cases hlt : a < iStar.val
          · rw [ite_eq_left hlt,
              Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hlt)]
            rfl
          · rw [ite_eq_right hlt,
              Fin.succAbove_of_le_castSucc iStar ⟨a, by simpa using ha2⟩
                (Fin.le_def.mpr (Nat.le_of_not_lt hlt))]
            rfl
        exact congrArg (fun j => ((RowTable.mk (m + 1) (m + 1) rows).entry k j : ℚ)) hsucc.symm

private def scaleRatList (ρ : ℚ) (v : List ℚ) (n : ℕ) : List ℚ :=
  (List.range n).map fun k => ρ * v.getD k 0

private theorem computableInPolyTime_scaleRatList :
    ComputableInPolyTime (fun p : (ℚ × List ℚ) × ℕ => scaleRatList p.1.1 p.1.2 p.2)
      (encProd (encProd encRat (encList encRat)) encUnary) (encList encRat) := by
  realize_ppt [scaleRatList]

private def ratOrthoKernelVec (T : IntTable) : List ℚ :=
  (ratKernelBasis (omitColAsRatRows T (intTableMaxSqNormIdx T))).headD []

private theorem computableInPolyTime_ratOrthoKernelVec :
    ComputableInPolyTime ratOrthoKernelVec IntTable.enc (encList encRat) := by
  have _ := computableInPolyTime_omitColAsRatRows
  have _ := ratKernelBasis_computableInPolyTime
  realize_ppt [ratOrthoKernelVec]

/-- Executable strict-PPT rational orthogonal target `t : List ℚ` for row-major `IntTable` `T`,
matching `MR07Shorten.ratOrthoTarget` entry-by-entry. -/
def ratOrthoTargetIntTable (T : IntTable) : List ℚ :=
  scaleRatList
    (MR07Shorten.ratOrthoScale
      (intTableColSqNorm T (intTableMaxSqNormIdx T) : ℚ)
      (sqNormRatList T.numRows (ratOrthoKernelVec T)))
    (ratOrthoKernelVec T)
    T.numRows

/-- Polynomial-time certificate for `ratOrthoTargetIntTable`. -/
theorem computableInPolyTime_ratOrthoTargetIntTable :
    ComputableInPolyTime ratOrthoTargetIntTable IntTable.enc (encList encRat) := by
  have _ := computableInPolyTime_ratOrthoKernelVec
  have _ := computableInPolyTime_sqNormRatList
  have _ := computableInPolyTime_ratOrthoScale
  have _ := computableInPolyTime_scaleRatList
  have _ : ComputableInPolyTime (fun n : ℕ => (n : ℚ)) encNat encRat :=
    (rat_intCast.comp intBin_natCast).of_enc_eq fun _ => by simp
  realize_ppt [ratOrthoTargetIntTable]

/-- Entry-by-entry equality between `ratOrthoTargetIntTable T` and `MR07Shorten.ratOrthoTarget`. -/
private theorem ratOrthoTargetIntTable_getD_eq {m : ℕ} (T : IntTable)
    (hr : T.numRows = m + 1) (hc : T.numCols = m + 1) (k : Fin (m + 1)) :
    (ratOrthoTargetIntTable T).getD k.val 0 =
      MR07Shorten.ratOrthoTarget
        (fun j i : Fin (m + 1) => (T.entry i.val j.val : ℚ)) k := by
  cases T with
  | mk nr nc rows =>
    dsimp only at hr hc
    subst hr
    subst hc
    let T' : IntTable := ⟨m + 1, m + 1, rows⟩
    let S : Fin (m + 1) → Fin (m + 1) → ℚ := fun j i => (T'.entry i.val j.val : ℚ)
    have hiStar : intTableMaxSqNormIdx T' = (MR07Shorten.maxSqNormIndex S).val :=
      intTableMaxSqNormIdx_eq_maxSqNormIndex T' rfl rfl
    have hM : omitColAsRatRows T' (intTableMaxSqNormIdx T') =
        MR07Shorten.omitRowTable S (MR07Shorten.maxSqNormIndex S) := by
      rw [hiStar]
      exact omitColAsRatRows_eq_omitRowTable T' rfl rfl (MR07Shorten.maxSqNormIndex S)
    have hsqS : (intTableColSqNorm T' (intTableMaxSqNormIdx T') : ℚ) =
        MR07Shorten.sqNormRat (S (MR07Shorten.maxSqNormIndex S)) := by
      rw [hiStar]
      exact intTableColSqNorm_cast_eq_sqNormRat T' rfl (MR07Shorten.maxSqNormIndex S)
    dsimp only [ratOrthoTargetIntTable, ratOrthoKernelVec, scaleRatList, MR07Shorten.ratOrthoTarget]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.isLt]
    simp only [Option.map_some, Option.getD_some]
    rw [hM, hsqS, sqNormRatList_eq_sqNormRat]

/-- Geometric specification of `ratOrthoTargetIntTable`: orthogonality to all columns `j ≠ iStar`
and norm window `(1 / 2) * ‖intCol TMat‖ < ‖tE‖ ≤ (9 / 16) * ‖intCol TMat‖`. -/
theorem ratOrthoTargetIntTable_spec {m : ℕ} (T : IntTable)
    (hr : T.numRows = m + 1) (hc : T.numCols = m + 1)
    (hli : LinearIndependent ℝ
      (intCol (Matrix.of fun i j : Fin (m + 1) => T.entry i.val j.val))) :
    let TMat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i j => T.entry i.val j.val
    let S : Fin (m + 1) → Fin (m + 1) → ℚ := fun j i => (T.entry i.val j.val : ℚ)
    let iStar := MR07Shorten.maxSqNormIndex S
    let tE := MR07Shorten.toEuclidean
      (fun k : Fin (m + 1) => (ratOrthoTargetIntTable T).getD k.val 0)
    intTableMaxSqNormIdx T = iStar.val ∧
    ‖intCol TMat iStar‖ = ‖intCol TMat‖ ∧
    (∀ j, j ≠ iStar → ⟪tE, intCol TMat j⟫ = 0) ∧
    (1 / 2 : ℝ) * ‖intCol TMat‖ < ‖tE‖ ∧
    ‖tE‖ ≤ (9 / 16 : ℝ) * ‖intCol TMat‖ := by
  let TMat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i j => T.entry i.val j.val
  let S : Fin (m + 1) → Fin (m + 1) → ℚ := fun j i => (T.entry i.val j.val : ℚ)
  have hcol_eq : (fun j => MR07Shorten.toEuclidean (S j)) = intCol TMat := by
    funext j
    ext i
    simp [MR07Shorten.toEuclidean, intCol, TMat, S]
  have hcol_pt : ∀ j, MR07Shorten.toEuclidean (S j) = intCol TMat j :=
    fun j => congrFun hcol_eq j
  have ht_eq :
      MR07Shorten.toEuclidean (fun k : Fin (m + 1) => (ratOrthoTargetIntTable T).getD k.val 0) =
      MR07Shorten.toEuclidean (MR07Shorten.ratOrthoTarget S) := by
    congr 1
    funext k
    exact ratOrthoTargetIntTable_getD_eq T hr hc k
  have hspec := MR07Shorten.ratOrthoTarget_spec S (hcol_eq.symm ▸ hli)
  have hmax := MR07Shorten.norm_maxSqNormIndex_eq_pi_norm S
  refine ⟨intTableMaxSqNormIdx_eq_maxSqNormIndex T hr hc, ?_, ?_, ?_, ?_⟩
  · simpa only [hcol_eq, hcol_pt] using hmax
  · intro j hj
    rw [ht_eq]
    have h1 := hspec.1 j hj
    simpa only [hcol_pt] using h1
  · rw [ht_eq]
    simpa only [hcol_eq] using hspec.2.1
  · rw [ht_eq]
    simpa only [hcol_eq] using hspec.2.2

/-! ### 3. Strict-PPT `guardedUpdateIntTable` matching `MR07Shorten.shortenGuardedStep` -/

/-- Replace column `iStar` of row-major `IntTable` `T` with `u : List ℤ`. -/
private def replaceColIntTable (T : IntTable) (iStar : ℕ) (u : List ℤ) : IntTable :=
  ⟨T.numRows, T.numCols,
    tabulateTable T.numRows T.numCols fun i j =>
      if j = iStar then u.getD i 0 else T.entry i j⟩

/-- Computable Boolean check for `T.numRows = n ∧ T.numCols = n ∧ T.WellFormed`. -/
private def intTableIsSquareWF (n : ℕ) (T : IntTable) : Bool :=
  decide (T.numRows = n) && decide (T.numCols = n) && decide (T.rows.length = n) &&
    T.rows.all fun row => decide (row.length = n)

/-- Equivalence between `intTableIsSquareWF n T = true` and well-formed `n × n` shape. -/
private theorem intTableIsSquareWF_eq_true_iff (n : ℕ) (T : IntTable) :
    intTableIsSquareWF n T = true ↔ (T.numRows = n ∧ T.numCols = n ∧ T.WellFormed) := by
  unfold intTableIsSquareWF RowTable.WellFormed
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h1.symm ▸ h3, fun row hrow => h2.symm ▸ h4 row hrow⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h1 ▸ h3⟩, fun row hrow => h2 ▸ h4 row hrow⟩

/-- Pure-integer squared Euclidean norm of `u : List ℤ` (first `n` entries). -/
private def vecSqNormNat (n : ℕ) (u : List ℤ) : ℕ :=
  (ListMatrix.dotProduct n u u).natAbs

/-- Executable guarded column update for the shortening loop (`IsPPTOn.iterateWith_spec`). -/
def guardedUpdateIntTable (n : ℕ) (T : IntTable) (iStar : ℕ) (u : List ℤ) : IntTable :=
  if intTableIsSquareWF n T && decide (iStar < n) && decide (u.length = n) then
    let cand := replaceColIntTable T iStar u
    if decide (vecSqNormNat n u < intTableColSqNorm T iStar) &&
        !decide (Cslib.Circuits.Rational.detRows cand.rows = 0) then
      cand
    else
      T
  else
    T

private theorem computableInPolyTime_replaceColIntTable :
    ComputableInPolyTime (fun p : (IntTable × ℕ) × List ℤ => replaceColIntTable p.1.1 p.1.2 p.2)
      (encProd (encProd IntTable.enc encUnary) (encList encIntBin)) IntTable.enc := by
  unfold replaceColIntTable
  exact IntTable.enc_mk_polyTime (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_tabulateTable (by realize_ppt) (by realize_ppt) (by realize_ppt))

/-- Unconditional polynomial-time certificate for `guardedUpdateIntTable`. -/
theorem computableInPolyTime_guardedUpdateIntTable :
    ComputableInPolyTime
      (fun p : (ℕ × IntTable) × (ℕ × List ℤ) => guardedUpdateIntTable p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary IntTable.enc) (encProd encUnary (encList encIntBin)))
      IntTable.enc := by
  have _ := computableInPolyTime_replaceColIntTable
  have _ := Cslib.Circuits.Rational.detRows_polytime
  realize_ppt [guardedUpdateIntTable, intTableIsSquareWF, vecSqNormNat]

private theorem replaceColIntTable_entry {T : IntTable} {iStar i j : ℕ} {u : List ℤ}
    (hi : i < T.numRows) (hj : j < T.numCols) :
    (replaceColIntTable T iStar u).entry i j = if j = iStar then u.getD i 0 else T.entry i j :=
  rowEntry_tabulateTable_of_lt _ hi hj

/-- Unconditional invariants of `guardedUpdateIntTable`: malformed inputs are returned unchanged,
and well-formed `n × n` inputs stay well-formed `n × n` with every column squared norm bounded by
`intTableMaxColSqNorm T`. -/
theorem guardedUpdateIntTable_invariants (n : ℕ) (T : IntTable) (iStar : ℕ) (u : List ℤ) :
    let T' := guardedUpdateIntTable n T iStar u
    (¬ (T.numRows = n ∧ T.numCols = n ∧ T.WellFormed) → T' = T) ∧
    ((T.numRows = n ∧ T.numCols = n ∧ T.WellFormed) →
      T'.numRows = n ∧ T'.numCols = n ∧ T'.WellFormed ∧
      ∀ j < n, intTableColSqNorm T' j ≤ intTableMaxColSqNorm T) := by
  constructor
  · intro hmal
    have hwf : intTableIsSquareWF n T = false := by
      cases h : intTableIsSquareWF n T
      · rfl
      · exact absurd ((intTableIsSquareWF_eq_true_iff n T).mp h) hmal
    simp [guardedUpdateIntTable, hwf]
  · intro hwf
    dsimp only [guardedUpdateIntTable]
    split_ifs with h1 h2
    · obtain ⟨hr, hc, _⟩ := hwf
      have hcand_wf : (replaceColIntTable T iStar u).WellFormed :=
        isTableShape_tabulateTable T.numRows T.numCols _
      have hlt_sq : vecSqNormNat n u < intTableColSqNorm T iStar := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact h2.1
      have hi_lt : iStar < n := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h1.1.2
      refine ⟨hr, hc, hcand_wf, fun j hj => ?_⟩
      by_cases hji : j = iStar
      · subst hji
        have hcol_eq :
            intTableCol (replaceColIntTable T j u) j = (List.range n).map fun i => u.getD i 0 := by
          unfold intTableCol
          have hnr_eq : (replaceColIntTable T j u).numRows = n := hr
          rw [hnr_eq]
          refine List.map_congr_left fun i hi => ?_
          have hi_lt' : i < T.numRows := hr.symm ▸ List.mem_range.mp hi
          have hj_lt' : j < T.numCols := hc.symm ▸ hj
          simpa using replaceColIntTable_entry (T := T) (iStar := j) (u := u) hi_lt' hj_lt'
        have hsq_eq : intTableColSqNorm (replaceColIntTable T j u) j = vecSqNormNat n u := by
          dsimp only [intTableColSqNorm, vecSqNormNat]
          rw [hcol_eq]
          have hnr_eq : (replaceColIntTable T j u).numRows = n := hr
          rw [hnr_eq, ListMatrix.dotProduct_eq_sum_map_range,
            ListMatrix.dotProduct_eq_sum_map_range]
          congr 2
          refine List.map_congr_left fun i hi => ?_
          have hi_lt' : i < n := List.mem_range.mp hi
          have hlen : i < ((List.range n).map fun k => u.getD k 0).length := by simp [hi_lt']
          rw [List.getD_eq_getElem _ _ hlen]
          simp
        rw [hsq_eq]
        exact hlt_sq.le.trans (intTableColSqNorm_le_max T (hc.symm ▸ hi_lt))
      · have hcol_eq : intTableCol (replaceColIntTable T iStar u) j = intTableCol T j := by
          unfold intTableCol
          change (List.range T.numRows).map (fun i => (replaceColIntTable T iStar u).entry i j) = _
          refine List.map_congr_left fun i hi => ?_
          have hi_lt' : i < T.numRows := List.mem_range.mp hi
          have hj_lt' : j < T.numCols := hc.symm ▸ hj
          simpa [hji] using
            replaceColIntTable_entry (T := T) (iStar := iStar) (u := u) hi_lt' hj_lt'
        have hsq_eq :
            intTableColSqNorm (replaceColIntTable T iStar u) j = intTableColSqNorm T j := by
          dsimp only [intTableColSqNorm]
          rw [hcol_eq]
          rfl
        rw [hsq_eq]
        exact intTableColSqNorm_le_max T (hc.symm ▸ hj)
    · exact ⟨hwf.1, hwf.2.1, hwf.2.2, fun j hj => intTableColSqNorm_le_max T (hwf.2.1.symm ▸ hj)⟩
    · exact ⟨hwf.1, hwf.2.1, hwf.2.2, fun j hj => intTableColSqNorm_le_max T (hwf.2.1.symm ▸ hj)⟩

/-- Real linear independence of the columns `intCol M` is equivalent to `M.det ≠ 0`. -/
theorem linearIndependent_intCol_iff_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    LinearIndependent ℝ (intCol M) ↔ M.det ≠ 0 := by
  let MR : Matrix (Fin n) (Fin n) ℝ := M.map Int.cast
  have hdetR : MR.det = (M.det : ℝ) := by
    simpa [MR] using ((Int.castRingHom ℝ).map_det M).symm
  have hcoord_sum : ∀ (c : Fin n → ℝ) (i : Fin n),
      (∑ j : Fin n, c j • intCol M j).ofLp i = (MR *ᵥ c) i := by
    intro c i
    have hlin : (WithLp.linearEquiv 2 ℝ (Fin n → ℝ) (∑ j : Fin n, c j • intCol M j)) i =
        ∑ j : Fin n, c j * (M i j : ℝ) := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    simpa [MR, Matrix.mulVec, dotProduct, mul_comm] using hlin
  have hsum_eq : ∀ c : Fin n → ℝ,
      (∑ j : Fin n, c j • intCol M j = 0) ↔ MR *ᵥ c = 0 := by
    intro c
    constructor
    · intro h
      ext i
      rw [← hcoord_sum c i, h]
      rfl
    · intro h
      ext i
      change (∑ j : Fin n, c j • intCol M j).ofLp i = 0
      rw [hcoord_sum c i, h]
      rfl
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli hdet0
    have hR0 : MR.det = 0 := by
      rw [hdetR, hdet0, Int.cast_zero]
    obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hR0
    exact hc_ne (funext (hli c ((hsum_eq c).mpr hmul)))
  · intro hdet c hc
    have hmul : MR *ᵥ c = 0 := (hsum_eq c).mp hc
    have hunit : IsUnit MR.det := isUnit_iff_ne_zero.mpr <| by
      rw [hdetR]
      exact Int.cast_ne_zero.mpr hdet
    have hc0 : c = 0 := by
      calc c = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
        _ = (MR⁻¹ * MR) *ᵥ c := by rw [Matrix.nonsing_inv_mul MR hunit]
        _ = MR⁻¹ *ᵥ (MR *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact fun j => congrFun hc0 j

private theorem vecSqNormNat_cast_eq_norm_sq (n : ℕ) (u : List ℤ) :
    ((vecSqNormNat n u : ℕ) : ℝ) =
      ‖(WithLp.toLp 2 fun i : Fin n => (u.getD i.val 0 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  dsimp only [vecSqNormNat]
  rw [ListMatrix.dotProduct_eq_sum_map_range, EuclideanSpace.norm_sq_eq]
  have hsum_nn : 0 ≤ ((List.range n).map fun i => u.getD i 0 * u.getD i 0).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact mul_self_nonneg _
  have hcast : ((((List.range n).map fun i => u.getD i 0 * u.getD i 0).sum).natAbs : ℝ) =
      ((((List.range n).map fun i => u.getD i 0 * u.getD i 0).sum : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hsum_nn]
  rw [hcast, List.sum_map_range, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq]

/-- Exact column-by-column bridge from executable `guardedUpdateIntTable` to
`MR07Shorten.shortenGuardedStep` via `MR07.intColCast`. -/
theorem guardedUpdateIntTable_eq_shortenGuardedStep {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (T : IntTable) (hr : T.numRows = n) (hc : T.numCols = n) (hwf : T.WellFormed)
    (iStar : Fin n) (u : List ℤ) (hu_len : u.length = n)
    (hu_mem : (WithLp.toLp 2 fun i : Fin n => (u.getD i.val 0 : ℝ) : EuclideanSpace ℝ (Fin n)) ∈
      intLattice B) :
    let TMat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => T.entry i.val j.val
    let T' := guardedUpdateIntTable n T iStar.val u
    let T'Mat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => T'.entry i.val j.val
    let uE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (u.getD i.val 0 : ℝ)
    intColCast B T'Mat hB =
      MR07Shorten.shortenGuardedStep (intLattice B) (intColCast B TMat hB)
        (Fin.cast (finrank_intLattice hB).symm iStar) uE := by
  let TMat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => T.entry i.val j.val
  let cand := replaceColIntTable T iStar.val u
  let candMat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => cand.entry i.val j.val
  let uE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (u.getD i.val 0 : ℝ)
  let iCast : Fin (Module.finrank ℤ (intLattice B)) := Fin.cast (finrank_intLattice hB).symm iStar
  have hcand_col : intCol candMat = Function.update (intCol TMat) iStar uE := by
    funext j
    ext i
    have hi : i.val < T.numRows := hr.symm ▸ i.isLt
    have hj : j.val < T.numCols := hc.symm ▸ j.isLt
    have hent : candMat i j = if j = iStar then u.getD i.val 0 else TMat i j := by
      have h1 := replaceColIntTable_entry (T := T) (iStar := iStar.val) (u := u) hi hj
      simpa [candMat, TMat, cand, Fin.ext_iff] using h1
    by_cases hji : j = iStar
    · subst hji
      simp [intCol, uE, hent]
    · simp [intCol, hent, hji]
  have hcand_cast : intColCast B candMat hB = Function.update (intColCast B TMat hB) iCast uE := by
    funext k
    simp only [intColCast, Function.comp_apply, hcand_col]
    by_cases hk : k = iCast
    · subst hk
      simp [iCast]
    · have hk' : Fin.cast (finrank_intLattice hB) k ≠ iStar := fun h => hk <| by
        ext
        simpa [iCast, Fin.ext_iff] using h
      simp [Function.update_of_ne hk, Function.update_of_ne hk']
  have hdet_eq : Cslib.Circuits.Rational.detRows cand.rows = candMat.det :=
    Cslib.Circuits.Rational.detRows_eq_det_of_rowEntry candMat
      (by simp [cand, replaceColIntTable, hr]) (fun _ _ => rfl)
  have hli_iff : LinearIndependent ℝ (Function.update (intColCast B TMat hB) iCast uE) ↔
      Cslib.Circuits.Rational.detRows cand.rows ≠ 0 := by
    rw [← hcand_cast, hdet_eq, ← linearIndependent_intCol_iff_det_ne_zero candMat]
    let e : Fin (Module.finrank ℤ (intLattice B)) ≃ Fin n := finCongr (finrank_intLattice hB)
    have hcomp : intColCast B candMat hB = intCol candMat ∘ e := rfl
    rw [hcomp]
    exact linearIndependent_equiv e
  have hnorm_iff : vecSqNormNat n u < intTableColSqNorm T iStar.val ↔
      ‖uE‖ < ‖intColCast B TMat hB iCast‖ := by
    have h1 : ‖intColCast B TMat hB iCast‖ = ‖intCol TMat iStar‖ := by
      simp [intColCast, iCast]
    rw [h1, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← vecSqNormNat_cast_eq_norm_sq n u, ← intTableColSqNorm_cast_eq_norm_sq T hr iStar,
      Nat.cast_lt]
  have houter :
      (intTableIsSquareWF n T && decide (iStar.val < n) && decide (u.length = n)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, intTableIsSquareWF_eq_true_iff]
    exact ⟨⟨⟨hr, hc, hwf⟩, iStar.isLt⟩, hu_len⟩
  dsimp only [guardedUpdateIntTable, MR07Shorten.shortenGuardedStep]
  rw [houter]
  simp only [↓reduceIte]
  have hcond_iff :
      (decide (vecSqNormNat n u < intTableColSqNorm T iStar.val) &&
        !decide (Cslib.Circuits.Rational.detRows cand.rows = 0)) = true ↔
      uE ∈ intLattice B ∧ ‖uE‖ < ‖intColCast B TMat hB iCast‖ ∧
        LinearIndependent ℝ (Function.update (intColCast B TMat hB) iCast uE) := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨fun h => ⟨hu_mem, hnorm_iff.mp h.1, hli_iff.mpr h.2⟩,
      fun ⟨_, h1, h2⟩ => ⟨hnorm_iff.mpr h1, hli_iff.mp h2⟩⟩
  dsimp only [TMat, uE, iCast] at hcond_iff
  by_cases hcond : (decide (vecSqNormNat n u < intTableColSqNorm T iStar.val) &&
      !decide (Cslib.Circuits.Rational.detRows cand.rows = 0)) = true
  · simp only [cand, hcond, ↓reduceIte, ite_eq_left (hcond_iff.mp hcond)]
    exact hcand_cast
  · simp only [cand, hcond, Bool.false_eq_true, ↓reduceIte,
      ite_eq_right (fun h => hcond (hcond_iff.mpr h))]

/-! ### 4. Cubic `IntTable.enc` encoding-length bound for `IsPPTOn.iterateWith_spec` -/

/-- Direct cubic `IntTable.enc` encoding-length bound: any well-formed `n × n` `IntTable` `T`
whose column squared norms are at most `intTableMaxColSqNorm B₀` satisfies
`(IntTable.enc T).length ≤ 14 * ((IntTable.enc B₀).length + 1) ^ 3`. -/
theorem length_intTableEnc_le_of_colSqNorm_le {n : ℕ} {B₀ T : IntTable}
    (hBr : B₀.numRows = n) (hBc : B₀.numCols = n)
    (hTr : T.numRows = n) (hTc : T.numCols = n) (hTwf : T.WellFormed)
    (hnorm : ∀ j < n, intTableColSqNorm T j ≤ intTableMaxColSqNorm B₀) :
    (IntTable.enc T).length ≤ 14 * ((IntTable.enc B₀).length + 1) ^ 3 := by
  set L := (IntTable.enc B₀).length
  have hBenc : L =
      2 * n + 1 + (2 * n + 1 + (encList (encList encIntBin) B₀.rows).length) := by
    simpa only [L, hBr, hBc] using length_intTableEnc_eq B₀
  have hn_le : n ≤ L := by omega
  have hmaxB : intTableMaxColSqNorm B₀ ≤ n * 2 ^ (2 * L) :=
    intTableMaxColSqNorm_le B₀ fun j _ =>
      hBr ▸ intTableColSqNorm_le_numRows_mul_two_pow B₀ j
  have hentry_enc : ∀ row ∈ T.rows, ∀ x ∈ row, (encIntBin x).length ≤ 2 * L + 2 := by
    intro row hrow x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < T.numRows := hTwf.1.symm ▸ hi
    have hj' : j < T.numCols := (hTwf.2 _ hrow).symm ▸ hj
    have heq : T.entry i j = (T.rows[i])[j] := by
      unfold RowTable.entry
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    have hsq_le : ((T.rows[i])[j]).natAbs ^ 2 ≤ intTableColSqNorm T j := by
      rw [← heq, intTableColSqNorm_eq_sum_sq]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩)
    have hsq_bound : ((T.rows[i])[j]).natAbs ^ 2 < 2 ^ (4 * L) := by
      have h1 : ((T.rows[i])[j]).natAbs ^ 2 ≤ n * 2 ^ (2 * L) :=
        hsq_le.trans ((hnorm j (hTc ▸ hj')).trans hmaxB)
      have h2 : n * 2 ^ (2 * L) < 2 ^ L * 2 ^ (2 * L) :=
        Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hn_le Nat.lt_two_pow_self) (Nat.two_pow_pos _)
      have h3 : 2 ^ L * 2 ^ (2 * L) ≤ 2 ^ (4 * L) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    have habs_lt : ((T.rows[i])[j]).natAbs < 2 ^ (2 * L) :=
      (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp <| by
        simpa only [← pow_mul, mul_comm (2 * L) 2, show 2 * (2 * L) = 4 * L by omega] using
          hsq_bound
    rw [length_encIntBin]
    have hsize : ((T.rows[i])[j]).natAbs.size ≤ 2 * L := Nat.size_le.mpr habs_lt
    omega
  have hrow_enc : ∀ row ∈ T.rows, (encList encIntBin row).length ≤ n * (4 * L + 5) := by
    intro row hrow
    have h := length_encList_le encIntBin row (b := 2 * L + 2) (hentry_enc row hrow)
    rw [(hTwf.2 row hrow).trans hTc] at h
    exact h.trans_eq (by ring)
  have hrows_T : (encList (encList encIntBin) T.rows).length ≤ n * (2 * (n * (4 * L + 5)) + 1) := by
    have h := length_encList_le (encList encIntBin) T.rows (b := n * (4 * L + 5)) hrow_enc
    rw [hTwf.1, hTr] at h
    exact h
  have hTenc : (IntTable.enc T).length =
      2 * n + 1 + (2 * n + 1 + (encList (encList encIntBin) T.rows).length) := by
    simpa only [hTr, hTc] using length_intTableEnc_eq T
  have hcubic : n * (2 * (n * (4 * L + 5)) + 1) ≤ L * (2 * (L * (4 * L + 5)) + 1) :=
    Nat.mul_le_mul hn_le
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hn_le)) 1)
  have hexp1 : L * (2 * (L * (4 * L + 5)) + 1) = 8 * L ^ 3 + 10 * L ^ 2 + L := by ring
  have hexp2 : 14 * (L + 1) ^ 3 = 14 * L ^ 3 + 42 * L ^ 2 + 42 * L + 14 := by ring
  rw [hTenc]
  omega

/-- Direct `ComputableInPolyTime` certificate for `MR07Shorten.shortenRoundBound`
(via `ComputableInPolyTime.binary_log_two`). -/
theorem computableInPolyTime_shortenRoundBound :
    ComputableInPolyTime (fun p : ℕ × ℕ => MR07Shorten.shortenRoundBound p.fst p.snd)
      (encProd encUnary encNat) encUnary := by
  have _ := ComputableInPolyTime.binary_log_two
  realize_ppt [MR07Shorten.shortenRoundBound]

end Cslib.Crypto.SIS.MR07
