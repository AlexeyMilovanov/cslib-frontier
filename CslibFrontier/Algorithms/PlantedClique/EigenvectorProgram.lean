/-
Copyright (c) 2026 Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PlantedClique.Selection
public import CslibFrontier.Computability.PolyTime.Int.MatrixPower
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# A native integer filter for the second adjacency eigenvector

The filter `16 (n + k + 1)² I - (2 A - k I)²` is an integer polynomial in the ordinary
adjacency matrix. `eigenvectorPowerColumn` computes its power on every standard basis vector,
stores the columns, and returns one of maximum squared norm. It uses only exact arithmetic
on signed binary integers. The unary iteration count is an explicit input.

The column specification theorem identifies this implementation with the finite matrix
power. The native polynomial-time certificate holds on every dense input, independently of
any planted-clique or spectral hypothesis. Approximation to the second eigenvector is proved
separately from these computational and representation facts.
-/

public section

namespace Cslib.Algorithms.PlantedClique

open Turing.MultiTapeTM Matrix
open Mathlib.Tactic.Matrix

/-- Integer spectral filter centered at the public target eigenvalue `k / 2` of the raw
adjacency matrix. The scalar shift keeps the intended spectral interval nonnegative. -/
@[expose] def secondEigenvectorFilter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  ((16 * (n + k + 1) ^ 2 : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) -
    ((2 : ℤ) • G.adjMatrix ℤ - (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) ^ 2

namespace RecoveryInput

private def eigenvectorShiftEntry (x : RecoveryInput) (i j : ℕ) : ℤ :=
  (if x.adjacent i j then 2 else 0) - if i = j then (x.cliqueSize : ℤ) else 0

/-- The spectral filter stored as a square row table of signed binary integers. -/
def eigenvectorFilterRows (x : RecoveryInput) : List (List ℤ) :=
  tabulateTable x.vertexCount x.vertexCount fun i j =>
    (if i = j then ((16 * (x.vertexCount + x.cliqueSize + 1) ^ 2 : ℕ) : ℤ) else 0) -
      ((List.range x.vertexCount).map fun l =>
        x.eigenvectorShiftEntry i l * x.eigenvectorShiftEntry l j).sum

private theorem eigenvectorShiftEntry_eq (x : RecoveryInput) (i j : Fin x.vertexCount) :
    x.eigenvectorShiftEntry i j =
      ((2 : ℤ) • x.graph.adjMatrix ℤ - (x.cliqueSize : ℤ) •
        (1 : Matrix (Fin x.vertexCount) (Fin x.vertexCount) ℤ)) i j := by
  have hadj : x.graph.adjMatrix ℤ i j = if x.adjacent i j then 1 else 0 := rfl
  simp only [eigenvectorShiftEntry, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, hadj, Fin.ext_iff]
  split_ifs <;> ring

private theorem eigenvectorFilterRows_eq_ofFn (x : RecoveryInput) :
    x.eigenvectorFilterRows =
      List.ofFn (fun i => List.ofFn (fun j =>
        secondEigenvectorFilter x.graph x.cliqueSize i j)) := by
  simp only [eigenvectorFilterRows, tabulateTable, List.map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  simp only [List.sum_ofFn, eigenvectorShiftEntry_eq, secondEigenvectorFilter,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, pow_two,
    Matrix.mul_apply]
  by_cases hij : i = j
  · simp [hij]
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hval]

@[local fun_prop]
private theorem computableInPolyTime_eigenvectorShiftEntry {α : Type}
    {encIn : α ↪ List Bool} {input : α → RecoveryInput} {i j : α → ℕ}
    (hx : ComputableInPolyTime input encIn encRecoveryInput)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => (input a).eigenvectorShiftEntry (i a) (j a))
      encIn encIntBin := by
  polytime [eigenvectorShiftEntry]

private theorem computableInPolyTime_eigenvectorFilterRows :
    ComputableInPolyTime eigenvectorFilterRows encRecoveryInput encIntTable := by
  unfold eigenvectorFilterRows
  exact computableInPolyTime_tabulateTable (by polytime) (by polytime) (by polytime)

end RecoveryInput

/-- Compute every power column of the integer raw-adjacency filter and select a column of
maximum squared norm. The empty-dimensional fallback is the empty vector. -/
@[expose] def eigenvectorPowerColumn (x : RecoveryInput) (steps : ℕ) : List ℤ :=
  (((List.range x.vertexCount).map fun i =>
    IntTable.powerColumn x.eigenvectorFilterRows steps i).mergeSort fun v w =>
      decide (ListMatrix.dotProduct w.length w w ≤ ListMatrix.dotProduct v.length v v)).headD
        (List.replicate x.vertexCount 0)

private theorem sorted_headD_max {α : Type} (score : α → ℤ) (l : List α) (d : α)
    (hl : l ≠ []) :
    let best := (l.mergeSort fun a b => decide (score b ≤ score a)).headD d
    best ∈ l ∧ ∀ a ∈ l, score a ≤ score best := by
  let r := fun a b => decide (score b ≤ score a)
  have hp := List.pairwise_mergeSort (le := r)
    (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc)
      (of_decide_eq_true hab)))
    (fun a b => by simp only [r, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) l
  have hperm := List.mergeSort_perm l r
  change (l.mergeSort r).headD d ∈ l ∧ ∀ a ∈ l, score a ≤ score ((l.mergeSort r).headD d)
  cases hs : l.mergeSort r with
  | nil =>
    have hlen : l.length = 0 := by simpa only [hs, List.length_nil] using hperm.length_eq.symm
    exact (hl (List.eq_nil_of_length_eq_zero hlen)).elim
  | cons a as =>
    simp only [List.headD_cons]
    have ha : a ∈ l := hperm.mem_iff.mp (by simp [hs])
    refine ⟨ha, ?_⟩
    intro b hb
    have hb' : b ∈ a :: as := by simpa only [hs] using hperm.mem_iff.mpr hb
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact le_rfl
    · have hrel := List.rel_of_pairwise_cons (hs ▸ hp) hb'
      exact of_decide_eq_true hrel

/-- The selected stored vector is one filter-power column and its squared norm dominates
every other column. The selection itself uses only exact binary-integer comparisons. -/
theorem eigenvectorPowerColumn_spec (x : RecoveryInput) (steps : ℕ)
    (hn : 0 < x.vertexCount) :
    ∃ i : Fin x.vertexCount,
      eigenvectorPowerColumn x steps =
        List.ofFn (fun j => (secondEigenvectorFilter x.graph x.cliqueSize ^ steps) j i) ∧
      ∀ l : Fin x.vertexCount,
        (∑ j, (secondEigenvectorFilter x.graph x.cliqueSize ^ steps) j l ^ 2) ≤
          ∑ j, (secondEigenvectorFilter x.graph x.cliqueSize ^ steps) j i ^ 2 := by
  let columns := (List.range x.vertexCount).map fun i =>
    IntTable.powerColumn x.eigenvectorFilterRows steps i
  have hcolumns : columns ≠ [] := by
    simp only [columns, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  have hspec := sorted_headD_max (fun v : List ℤ => ListMatrix.dotProduct v.length v v)
    columns (List.replicate x.vertexCount 0) hcolumns
  obtain ⟨i, hi, hcol⟩ := List.mem_map.mp hspec.1
  let v : Fin x.vertexCount := ⟨i, List.mem_range.mp hi⟩
  have hstored (j : Fin x.vertexCount) :
      IntTable.powerColumn x.eigenvectorFilterRows steps j =
        List.ofFn (fun l => (secondEigenvectorFilter x.graph x.cliqueSize ^ steps) l j) := by
    rw [x.eigenvectorFilterRows_eq_ofFn]
    exact IntTable.powerColumn_ofFn _ _ _
  have houtput : eigenvectorPowerColumn x steps =
      List.ofFn (fun j => (secondEigenvectorFilter x.graph x.cliqueSize ^ steps) j v) := by
    exact hcol.symm.trans (hstored v)
  refine ⟨v, houtput, ?_⟩
  intro l
  have hle := hspec.2 (IntTable.powerColumn x.eigenvectorFilterRows steps l)
    (List.mem_map.mpr ⟨l.val, List.mem_range.mpr l.isLt, rfl⟩)
  change ListMatrix.dotProduct _ _ _ ≤ ListMatrix.dotProduct
    (eigenvectorPowerColumn x steps).length (eigenvectorPowerColumn x steps)
      (eigenvectorPowerColumn x steps) at hle
  rw [hstored l, houtput] at hle
  simpa only [List.length_ofFn, ListMatrix.dotProduct_ofFn, pow_two] using hle

/-- Uniform native polynomial-time computation of the stored maximizing column. The step
count is unary and all filter entries, coordinates and comparison scores are signed binary. -/
@[fun_prop] theorem computableInPolyTime_eigenvectorPowerColumn {α : Type}
    {encIn : α ↪ List Bool} {input : α → RecoveryInput} {steps : α → ℕ}
    (hx : ComputableInPolyTime input encIn encRecoveryInput)
    (hs : ComputableInPolyTime steps encIn encUnary) :
    ComputableInPolyTime (fun a => eigenvectorPowerColumn (input a) (steps a))
      encIn (encList encIntBin) := by
  have _ := RecoveryInput.computableInPolyTime_eigenvectorFilterRows
  have _ := ComputableInPolyTime.listDotProduct
  have _ : ComputableInPolyTime
      (fun a => ((List.range (input a).vertexCount).map fun i =>
          IntTable.powerColumn (input a).eigenvectorFilterRows (steps a) i).mergeSort
        fun v w => decide (ListMatrix.dotProduct w.length w w ≤
          ListMatrix.dotProduct v.length v v))
      encIn encIntTable :=
    ComputableInPolyTime.mergeSortWithInput
      (r := fun _ v w => ListMatrix.dotProduct w.length w w ≤ ListMatrix.dotProduct v.length v v)
      (by polytime) (by polytime) (fun _ _ _ _ h₁ h₂ => h₂.trans h₁) (fun _ _ _ => le_total _ _)
  polytime [eigenvectorPowerColumn]

/-- Apply stable largest-coordinate selection and degree cleanup to the computed filter column. -/
@[expose] def recoverEigenvectorPowerInput (x : RecoveryInput) (steps : ℕ) : List ℕ :=
  x.cleanup (largestIndices x.cliqueSize (eigenvectorPowerColumn x steps))

/-- The complete filter-power recovery program has an unconditional uniform native
polynomial-time certificate for arbitrary dense inputs and unary iteration counts. -/
@[fun_prop] theorem computableInPolyTime_recoverEigenvectorPowerInput {α : Type}
    {encIn : α ↪ List Bool} {input : α → RecoveryInput} {steps : α → ℕ}
    (hx : ComputableInPolyTime input encIn encRecoveryInput)
    (hs : ComputableInPolyTime steps encIn encUnary) :
    ComputableInPolyTime (fun a => recoverEigenvectorPowerInput (input a) (steps a))
      encIn (encList encUnary) := by
  unfold recoverEigenvectorPowerInput
  exact RecoveryInput.computableInPolyTime_cleanup hx
    (computableInPolyTime_largestIndices (by fun_prop)
      (computableInPolyTime_eigenvectorPowerColumn hx hs))

end Cslib.Algorithms.PlantedClique
