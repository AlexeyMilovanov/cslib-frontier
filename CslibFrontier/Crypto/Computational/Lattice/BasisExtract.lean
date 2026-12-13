/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import Mathlib.Tactic.Matrix.OfLists

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Polynomial-Time Linearly Independent Basis Extraction

This module provides strict polynomial-time extraction of `n` linearly independent integer vectors
from a spanning candidate list in `ℤⁿ`, supporting the `SIVP` / `GIVP` extraction stage from
discrete Gaussian samples in Regev's worst-case to average-case LWE reduction ([Regev2009],
Section 3.1).

Given a candidate list `vecs`, `extractBasisCols n vecs` filters to the length-`n` vectors `valid`,
runs one fraction-free Bareiss–Jordan elimination pass `Cslib.LinearAlgebra.rationalElim` on the
rational row table `rowsToRatTable n valid`, and retains the original rows selected by `pivotRows`
in sublist order. Because `rationalElim` is already certified `ComputableInPolyTime`, both
`extractBasisCols` and `extractBasisTable` inherit direct multi-tape Turing machine
polynomial-time certificates (`computableInPolyTime_extractBasisCols`,
`computableInPolyTime_extractBasisTable`).

## Main definitions

* `Cslib.Crypto.Lattice.extractBasisCols`: one-pass extraction of a linearly independent spanning
  sublist of length-`n` integer vectors via `Cslib.LinearAlgebra.rationalElim`.
* `Cslib.Crypto.Lattice.extractBasisTable`: transpose `n` chosen column vectors into a well-formed
  `n × n` row-major `IntTable` (or the `n × n` zero table when fewer than `n` independent vectors
  are found).

## Main results

* `Cslib.Crypto.Lattice.extractBasisTable_wellFormed`: unconditional `n × n` well-formedness.
* `Cslib.Crypto.Lattice.extractBasisCols_spec`: exact sublist, length, rational/real linear
  independence, and rational/real span preservation for all length-`n` candidates.
* `Cslib.Crypto.Lattice.extractBasisTable_spec`: full specification on spanning inputs —
  well-formedness, `RowTable.ofMatrix` round-trip, nonzero determinant, real column linear
  independence, and column membership in `vecs`.
* `Cslib.Crypto.Lattice.extractBasisTable_isSolution_givp`,
  `Cslib.Crypto.Lattice.extractBasisTable_isSolution_sivp`: direct `GIVP` and `SIVP` solution
  transfers via `Cslib.Crypto.SIS.MR07.intColCast`.
* `Cslib.Crypto.Lattice.computableInPolyTime_extractBasisCols`,
  `Cslib.Crypto.Lattice.computableInPolyTime_extractBasisTable`: unconditional strict
  polynomial-time certificates on multi-tape Turing machines.

## References

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*][Regev2009],
  Section 3.1.
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], Section 2.
-/

public section

namespace Cslib.Crypto.Lattice

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Module ZLattice
open Mathlib.Tactic.Matrix (ofList)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Cslib.LinearAlgebra.IntTable Cslib.LinearAlgebra.RatTable
  Cslib.LinearAlgebra.RationalElimResult BigOperators _root_.Matrix

/-! ### 1. Executable Basis Extraction Definitions -/

/-- Pack a list of integer vectors as rows of a `rows.length × n` `RatTable`. -/
private def rowsToRatTable (n : ℕ) (rows : List (List ℤ)) : RatTable :=
  ⟨rows.length, n, rows.map (List.map Int.cast)⟩

/-- Extract a linearly independent spanning sublist of length-`n` integer vectors from `vecs` in
one pass via exact rational Bareiss–Jordan elimination (`Cslib.LinearAlgebra.rationalElim`). -/
def extractBasisCols (n : ℕ) (vecs : List (List ℤ)) : List (List ℤ) :=
  let valid := vecs.filter fun v => decide (v.length = n)
  let piv := (rationalElim (rowsToRatTable n valid)).pivotRows
  ((List.range valid.length).filter fun r => piv.contains r).map fun r => valid.getD r []

/-- Extract an `n × n` row-major `IntTable` whose columns are `n` linearly independent vectors
chosen from `vecs` (or the `n × n` zero table when fewer than `n` independent vectors exist). -/
@[expose] def extractBasisTable (n : ℕ) (vecs : List (List ℤ)) : IntTable :=
  let cols := extractBasisCols n vecs
  ⟨n, n,
    if cols.length = n then
      (RowTable.tabulate n n fun i j => (cols.getD j []).getD i 0).rows
    else
      (RowTable.tabulate n n fun _ _ => (0 : ℤ)).rows⟩

/-- `extractBasisTable n vecs` is unconditionally a well-formed `n × n` `IntTable`. -/
theorem extractBasisTable_wellFormed (n : ℕ) (vecs : List (List ℤ)) :
    (extractBasisTable n vecs).WellFormed := by
  dsimp only [extractBasisTable]
  split_ifs
  · exact RowTable.wellFormed_tabulate n n _
  · exact RowTable.wellFormed_tabulate n n _

/-! ### 2. Linear-Algebra Helper Lemmas -/

private theorem rowsToRatTable_toMatrix_apply (n : ℕ) (rows : List (List ℤ))
    (i : Fin rows.length) (j : Fin n) :
    (rowsToRatTable n rows).toMatrix i j = ((ofList n rows[i.val] j : ℤ) : ℚ) := by
  simp only [RowTable.toMatrix_apply, RowTable.entry, rowsToRatTable,
    Mathlib.Tactic.Matrix.ofList_apply]
  have hi : i.val < (rows.map (List.map (Int.cast : ℤ → ℚ))).length := by simp [i.isLt]
  rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
  by_cases hj : j.val < rows[i.val].length
  · have hj' : j.val < (rows[i.val].map (Int.cast : ℤ → ℚ)).length := by simp [hj]
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj, List.getElem_map]
  · have hj' : (rows[i.val].map (Int.cast : ℤ → ℚ)).length ≤ j.val := by
      simp only [List.length_map]
      omega
    rw [List.getD_eq_default _ _ hj', List.getD_eq_default _ _ (Nat.le_of_not_lt hj), Int.cast_zero]

private theorem linearIndependent_real_of_rat {k n : ℕ} {f : Fin k → (Fin n → ℤ)}
    (hf : LinearIndependent ℚ (fun i : Fin k => fun j : Fin n => (f i j : ℚ))) :
    LinearIndependent ℝ (fun i : Fin k => toVecℤ (f i)) := by
  have hR : LinearIndependent ℝ
      (fun i : Fin k => algebraMap ℚ ℝ ∘ fun j : Fin n => (f i j : ℚ)) :=
    linearIndependent_algebraMap_comp_iff.mpr hf
  have hfun : (fun i : Fin k => toVecℤ (f i)) =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ∘
        fun i : Fin k => algebraMap ℚ ℝ ∘ fun j : Fin n => (f i j : ℚ) := by
    funext i
    ext j
    simp
  rw [hfun]
  exact hR.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (LinearEquiv.ker _)

private theorem mem_span_real_of_mem_span_rat {k n : ℕ} {f : Fin k → (Fin n → ℤ)}
    {v : Fin n → ℤ}
    (hv : (fun j : Fin n => (v j : ℚ)) ∈
      Submodule.span ℚ (Set.range fun i : Fin k => fun j : Fin n => (f i j : ℚ))) :
    toVecℤ v ∈ Submodule.span ℝ (Set.range fun i : Fin k => toVecℤ (f i)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hv ⊢
  obtain ⟨c, hc⟩ := hv
  refine ⟨fun i => (c i : ℝ), ?_⟩
  ext j
  have hcast := congrArg (Rat.cast : ℚ → ℝ) (congrFun hc j)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hcast

/-! ### 3. Exact Mathematical Specification -/

/-- Exact specification of `extractBasisCols n vecs` for arbitrary input lists `vecs`:
the extracted vectors form a sublist of length `≤ n`, each of length `n`, linearly independent
over both `ℚ` and `ℝ`, whose `ℚ`-span and `ℝ`-span contain every length-`n` vector of `vecs`. -/
theorem extractBasisCols_spec (n : ℕ) (vecs : List (List ℤ)) :
    let cols := extractBasisCols n vecs
    cols.Sublist vecs ∧
    cols.length ≤ n ∧
    (∀ v ∈ cols, v.length = n) ∧
    LinearIndependent ℚ (fun i : Fin cols.length => fun j : Fin n =>
      ((ofList n cols[i.val] j : ℤ) : ℚ)) ∧
    LinearIndependent ℝ (fun i : Fin cols.length => toVecℤ (ofList n cols[i.val])) ∧
    (∀ v ∈ vecs, v.length = n →
      (fun j : Fin n => ((ofList n v j : ℤ) : ℚ)) ∈
        Submodule.span ℚ (Set.range fun i : Fin cols.length => fun j : Fin n =>
          ((ofList n cols[i.val] j : ℤ) : ℚ))) ∧
    (∀ v ∈ vecs, v.length = n →
      toVecℤ (ofList n v) ∈
        Submodule.span ℝ (Set.range fun i : Fin cols.length =>
          toVecℤ (ofList n cols[i.val]))) := by
  dsimp only [extractBasisCols]
  let valid := vecs.filter fun v => decide (v.length = n)
  let M := rowsToRatTable n valid
  let res := rationalElim M
  let idxs := (List.range valid.length).filter fun r => res.pivotRows.contains r
  let cols := idxs.map fun r => valid.getD r []
  have hinv := bareissElim_inv (clearDenoms_wellFormed M)
  obtain ⟨_, _, _, _, hrank, hpivlen, _, _, hpiv_li, hpiv_span, _⟩ := rationalElim_spec M
  have hmem_idxs : ∀ r, r ∈ idxs ↔ r ∈ res.pivotRows := fun r =>
    ⟨fun h => List.contains_iff_mem.mp (List.mem_filter.mp h).2,
     fun h => List.mem_filter.mpr
       ⟨List.mem_range.mpr (hinv.row_lt r h), List.contains_iff_mem.mpr h⟩⟩
  have hperm : idxs.Perm res.pivotRows :=
    (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hinv.row_nodup).mpr hmem_idxs
  have hsub_valid : cols.Sublist valid := by
    have hmap : (List.range valid.length).map (fun r => valid.getD r []) = valid :=
      List.ext_getElem (by simp) fun i hi _ => by
        simpa using List.getD_eq_getElem valid [] (by simpa using hi)
    exact hmap ▸ (List.filter_sublist (l := List.range valid.length)).map _
  have hcol_lt : ∀ i : Fin cols.length, i.val < idxs.length := fun i => by simpa [cols] using i.isLt
  let φ : Fin cols.length → Fin res.pivotRows.length := fun i =>
    ⟨res.pivotRows.idxOf (idxs[i.val]'(hcol_lt i)),
      List.idxOf_lt_length_iff.mpr ((hmem_idxs _).mp (List.getElem_mem (hcol_lt i)))⟩
  have hφ_inj : Function.Injective φ := fun i₁ i₂ h =>
    Fin.ext <| (List.nodup_range.filter _).getElem_inj_iff.mp <| by
      rw [← List.getElem_idxOf (φ i₁).isLt, ← List.getElem_idxOf (φ i₂).isLt]
      exact congrArg (fun a : Fin res.pivotRows.length => res.pivotRows[a.val]) h
  let e : Fin cols.length ≃ Fin res.pivotRows.length := Equiv.ofBijective φ <|
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [cols, hperm.length_eq]⟩
  have hcomp : (fun i : Fin cols.length => fun j : Fin n => ((ofList n cols[i.val] j : ℤ) : ℚ)) =
      (fun a : Fin res.pivotRows.length =>
        M.toMatrix ⟨res.pivotRows[a.val], hinv.row_lt _ (List.getElem_mem _)⟩) ∘ e := by
    funext i j
    have hlt : idxs[i.val]'(hcol_lt i) < valid.length :=
      hinv.row_lt _ ((hmem_idxs _).mp (List.getElem_mem _))
    exact (congrArg (fun l => ((ofList n l j : ℤ) : ℚ))
      (by simpa [cols] using List.getD_eq_getElem valid [] hlt)).trans <|
      (rowsToRatTable_toMatrix_apply n valid ⟨_, hlt⟩ j).symm.trans <|
        congrArg (fun r : Fin M.numRows => M.toMatrix r j)
          (Fin.ext (List.getElem_idxOf (φ i).isLt).symm)
  have hliQ : LinearIndependent ℚ (fun i : Fin cols.length => fun j : Fin n =>
      ((ofList n cols[i.val] j : ℤ) : ℚ)) := hcomp ▸ hpiv_li.comp e e.injective
  have hspanQ : ∀ v ∈ vecs, v.length = n → (fun j : Fin n => ((ofList n v j : ℤ) : ℚ)) ∈
      Submodule.span ℚ (Set.range fun i : Fin cols.length => fun j : Fin n =>
        ((ofList n cols[i.val] j : ℤ) : ℚ)) := fun v hv hvl => by
    have hv_valid : v ∈ valid := List.mem_filter.mpr ⟨hv, decide_eq_true hvl⟩
    obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hv_valid
    have hspan_eq : Submodule.span ℚ (Set.range fun i : Fin cols.length => fun j : Fin n =>
          ((ofList n cols[i.val] j : ℤ) : ℚ)) = Submodule.span ℚ (Set.range M.toMatrix) :=
      (congrArg (Submodule.span ℚ) (hcomp ▸ e.surjective.range_comp _)).trans hpiv_span
    exact hspan_eq.symm ▸ Submodule.subset_span (R := ℚ) (s := Set.range M.toMatrix)
      ⟨⟨k, hk⟩, funext fun j => hvk ▸ rowsToRatTable_toMatrix_apply n valid ⟨k, hk⟩ j⟩
  exact ⟨hsub_valid.trans List.filter_sublist,
    ((List.length_map _).trans (hperm.length_eq.trans (hpivlen.trans hrank))).trans_le
      (Matrix.rank_le_width M.toMatrix),
    fun v hv => of_decide_eq_true (List.mem_filter.mp (hsub_valid.subset hv)).2,
    hliQ, linearIndependent_real_of_rat hliQ, hspanQ,
    fun v hv hvl => mem_span_real_of_mem_span_rat (hspanQ v hv hvl)⟩

private theorem extractBasisCols_length_eq_of_span_top {n : ℕ} {vecs : List (List ℤ)}
    (hlen : ∀ v ∈ vecs, v.length = n)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin vecs.length =>
      toVecℤ (ofList n vecs[i])) = ⊤) :
    (extractBasisCols n vecs).length = n := by
  obtain ⟨_, _, _, _, hliR, _, hcov⟩ := extractBasisCols_spec n vecs
  have htop : Submodule.span ℝ (Set.range fun i : Fin (extractBasisCols n vecs).length =>
      toVecℤ (ofList n (extractBasisCols n vecs)[i.val])) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hcov vecs[i] (List.getElem_mem _) (hlen _ (List.getElem_mem _))
  have hcard := finrank_span_eq_card hliR
  rw [htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Exact mathematical specification of `extractBasisTable n vecs` on spanning inputs:
returns a well-formed `n × n` `IntTable` whose matrix `S = (extractBasisTable n vecs).toMatrix`
round-trips under `RowTable.ofMatrix`, has nonzero determinant and `ℝ`-linearly independent
columns, and has every column drawn from `vecs`. -/
theorem extractBasisTable_spec {n : ℕ} {vecs : List (List ℤ)}
    (hlen : ∀ v ∈ vecs, v.length = n)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin vecs.length =>
      toVecℤ (ofList n vecs[i])) = ⊤) :
    let T := extractBasisTable n vecs
    let S : Matrix (Fin n) (Fin n) ℤ := T.toMatrix
    T.WellFormed ∧
    RowTable.ofMatrix S = T ∧
    S.det ≠ 0 ∧
    LinearIndependent ℝ (intCol S) ∧
    ∀ j : Fin n, ∃ v ∈ vecs, intCol S j = toVecℤ (ofList n v) := by
  let cols := extractBasisCols n vecs
  have hwf := extractBasisTable_wellFormed n vecs
  have hclen : cols.length = n := extractBasisCols_length_eq_of_span_top hlen hspan
  obtain ⟨hsub, _, _, _, hliR, _, _⟩ := extractBasisCols_spec n vecs
  let T := extractBasisTable n vecs
  let S : Matrix (Fin n) (Fin n) ℤ := T.toMatrix
  have hS_entry : ∀ (i j : Fin n),
      S i j = ofList n (cols[j.val]'(hclen.symm ▸ j.isLt)) i := fun i j => by
    change (extractBasisTable n vecs).entry i.val j.val =
      ofList n (cols[j.val]'(hclen.symm ▸ j.isLt)) i
    simp only [extractBasisTable, show extractBasisCols n vecs = cols from rfl, hclen, ↓reduceIte,
      Mathlib.Tactic.Matrix.ofList_apply]
    have htab := RowTable.entry_tabulate_of_lt
      (fun r c => (cols.getD c []).getD r 0) i.isLt j.isLt
    change (RowTable.tabulate n n fun r c => (cols.getD c []).getD r 0).entry i.val j.val = _
    rw [htab]
    exact congrArg (fun l => l.getD i.val 0)
      (List.getD_eq_getElem cols [] (by omega : j.val < cols.length))
  have hcol_eq : ∀ j : Fin n,
      intCol S j = toVecℤ (ofList n (cols[j.val]'(hclen.symm ▸ j.isLt))) := fun j => by
    ext i
    simp [intCol, hS_entry i j]
  have hli_intCol : LinearIndependent ℝ (intCol S) := by
    have hfun : intCol S =
        (fun j : Fin cols.length => toVecℤ (ofList n cols[j.val])) ∘ Fin.cast hclen.symm := by
      funext j
      exact hcol_eq j
    rw [hfun]
    exact hliR.comp (Fin.cast hclen.symm) (Fin.cast_injective _)
  have hS_det : S.det ≠ 0 := by
    let SR : Matrix (Fin n) (Fin n) ℝ := S.map (Int.castRingHom ℝ)
    have hli_col : LinearIndependent ℝ SR.col := by
      have hfun : SR.col = (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) ∘ intCol S := by
        funext j i
        simp [SR, intCol]
      rw [hfun]
      exact hli_intCol.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap (LinearEquiv.ker _)
    have hunit : IsUnit SR.det :=
      (Matrix.isUnit_iff_isUnit_det SR).mp (Matrix.linearIndependent_col_iff_isUnit.mp hli_col)
    have hdet : SR.det = (S.det : ℝ) := ((Int.castRingHom ℝ).map_det S).symm
    exact Int.cast_ne_zero.mp (hdet ▸ hunit.ne_zero)
  refine ⟨hwf, RowTable.ofMatrix_toMatrix hwf, hS_det, hli_intCol, fun j => ?_⟩
  exact ⟨cols[j.val]'(hclen.symm ▸ j.isLt), hsub.subset (List.getElem_mem _), hcol_eq j⟩

/-! ### 4. Direct `GIVP` and `SIVP` Solution Transfers -/

/-- Radius-parameterized `GIVP` transfer: if every vector in a spanning length-`n` list `vecs`
lies in `intLattice B` with norm `≤ R` and `φ (intLattice B) ≠ 0`, then
`intColCast B (extractBasisTable n vecs).toMatrix hB` solves
`GIVP^φ_{R / φ (intLattice B)} (intLattice B)`. -/
theorem extractBasisTable_isSolution_givp {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) {vecs : List (List ℤ)}
    (hlen : ∀ v ∈ vecs, v.length = n)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin vecs.length =>
      toVecℤ (ofList n vecs[i])) = ⊤)
    (φ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hφ : φ (intLattice B) ≠ 0) {R : ℝ}
    (hmem : ∀ v ∈ vecs, toVecℤ (ofList n v) ∈ intLattice B)
    (hnorm : ∀ v ∈ vecs, ‖toVecℤ (ofList n v)‖ ≤ R) :
    GIVP.IsSolution φ (R / φ (intLattice B)) (intLattice B)
      (intColCast B (extractBasisTable n vecs).toMatrix hB) := by
  obtain ⟨_, _, _, hli, hcols⟩ := extractBasisTable_spec hlen hspan
  refine ⟨hli.comp (Fin.cast (finrank_intLattice hB)) (Fin.cast_injective _), fun i => ?_,
    fun i => ?_⟩
  · obtain ⟨v, hv, hveq⟩ := hcols (Fin.cast (finrank_intLattice hB) i)
    simpa only [intColCast, Function.comp_apply, hveq] using hmem v hv
  · obtain ⟨v, hv, hveq⟩ := hcols (Fin.cast (finrank_intLattice hB) i)
    rw [div_mul_cancel₀ R hφ]
    simpa only [intColCast, Function.comp_apply, hveq] using hnorm v hv

/-- Radius-parameterized `SIVP` transfer in positive dimension `0 < n`: every spanning length-`n`
list of vectors in `intLattice B` of norm `≤ R` yields a solution to
`SIVP_{R / λ_n(intLattice B)} (intLattice B)`. -/
theorem extractBasisTable_isSolution_sivp {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) {vecs : List (List ℤ)}
    (hlen : ∀ v ∈ vecs, v.length = n)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin vecs.length =>
      toVecℤ (ofList n vecs[i])) = ⊤)
    {R : ℝ}
    (hmem : ∀ v ∈ vecs, toVecℤ (ofList n v) ∈ intLattice B)
    (hnorm : ∀ v ∈ vecs, ‖toVecℤ (ofList n v)‖ ≤ R) :
    SIVP.IsSolution (R / successiveMinimum (intLattice B) n) (intLattice B)
      (intColCast B (extractBasisTable n vecs).toMatrix hB) := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have hrank : finrank ℤ (intLattice B) = n := finrank_intLattice hB
  have hLne : intLattice B ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    refine ⟨intCol B ⟨0, hn⟩, Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩, ?_⟩
    intro h0
    have hB0 : ∀ i : Fin n, B i ⟨0, hn⟩ = 0 := fun i => by
      have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h0
      exact Int.cast_eq_zero.mp hi
    exact hB (Matrix.det_eq_zero_of_column_eq_zero ⟨0, hn⟩ hB0)
  have hmin_pos : 0 < successiveMinimum (intLattice B) (finrank ℤ (intLattice B)) :=
    (minimum_pos hLne).trans_le
      (minimum_le_successiveMinimum (intLattice B) hLne (by omega)
        (ZLattice.rank ℝ (intLattice B)).le)
  have hsm_ne : successiveMinimum (intLattice B) (finrank ℤ (intLattice B)) ≠ 0 := hmin_pos.ne'
  simpa only [hrank] using
    extractBasisTable_isSolution_givp hB hlen hspan
      (fun L => successiveMinimum L (finrank ℤ L)) hsm_ne hmem hnorm

/-! ### 5. Strict Polynomial-Time Certificates -/

section PolyTime

attribute [local irreducible] encRat encIntBin encNat encUnary IntTable.enc RatTable.enc
  RationalElimResult.enc

@[local fun_prop]
private theorem computableInPolyTime_rowsToRatTable :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) => rowsToRatTable p.1 p.2)
      (encProd encUnary (encList (encList encIntBin))) RatTable.enc := by
  have _ := rat_intCast
  polytime [rowsToRatTable]

/-- `extractBasisCols` is computable in strict polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_extractBasisCols :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) => extractBasisCols p.1 p.2)
      (encProd encUnary (encList (encList encIntBin))) (encList (encList encIntBin)) := by
  polytime [extractBasisCols]

/-- `extractBasisTable` is computable in strict polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_extractBasisTable :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) => extractBasisTable p.1 p.2)
      (encProd encUnary (encList (encList encIntBin))) IntTable.enc := by
  have h1 : ComputableInPolyTime
      (fun p : ℕ × List (List ℤ) =>
        (RowTable.tabulate p.1 p.1 fun i j =>
          ((extractBasisCols p.1 p.2).getD j []).getD i 0).rows)
      (encProd encUnary (encList (encList encIntBin))) (encList (encList encIntBin)) := by
    change ComputableInPolyTime
      (fun p : ℕ × List (List ℤ) =>
        Cslib.tabulateTable p.1 p.1 fun i j => Cslib.rowEntry (extractBasisCols p.1 p.2) j i)
      (encProd encUnary (encList (encList encIntBin))) encIntTable
    exact computableInPolyTime_tabulateTable (by fun_prop) (by fun_prop) (by polytime)
  have h0 : ComputableInPolyTime
      (fun p : ℕ × List (List ℤ) => (RowTable.tabulate p.1 p.1 fun _ _ => (0 : ℤ)).rows)
      (encProd encUnary (encList (encList encIntBin))) (encList (encList encIntBin)) := by
    change ComputableInPolyTime
      (fun p : ℕ × List (List ℤ) => Cslib.tabulateTable p.1 p.1 fun _ _ => (0 : ℤ))
      (encProd encUnary (encList (encList encIntBin))) encIntTable
    exact computableInPolyTime_tabulateTable (by fun_prop) (by fun_prop) (.const 0)
  unfold extractBasisTable
  exact IntTable.enc_mk_polyTime (by fun_prop) (by fun_prop)
    (ComputableInPolyTime.ite_decide (by polytime) h1 h0)

end PolyTime

/-! ### 6. Checked Examples -/

private example :
    let vecs : List (List ℤ) := [[0, 0], [9], [2, 0], [4, 0], [1, 3], [5, 6]]
    let S : Matrix (Fin 2) (Fin 2) ℤ := (extractBasisTable 2 vecs).toMatrix
    extractBasisCols 2 vecs = [[2, 0], [1, 3]] ∧
    extractBasisTable 2 vecs = ⟨2, 2, [[2, 1], [0, 3]]⟩ ∧
    S.det = 6 :=
  ⟨by decide, RowTable.ext rfl rfl (by decide), (Matrix.det_fin_two _).trans (by decide)⟩

private example :
    let vecs : List (List ℤ) := [[2, 4], [-1, -2], [0, 0]]
    let S : Matrix (Fin 2) (Fin 2) ℤ := (extractBasisTable 2 vecs).toMatrix
    extractBasisCols 2 vecs = [[2, 4]] ∧
    extractBasisTable 2 vecs = ⟨2, 2, [[0, 0], [0, 0]]⟩ ∧
    S.det = 0 :=
  ⟨by decide, RowTable.ext rfl rfl (by decide), (Matrix.det_fin_two _).trans (by decide)⟩

end Cslib.Crypto.Lattice
