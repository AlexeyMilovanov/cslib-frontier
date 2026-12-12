/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import CslibFrontier.Foundations.Data.Nat.Bitwise.Sparse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential pivoting traps for P-matrix linear complementarity problems

This module formalizes Murty's unit upper-triangular P-matrix Linear Complementarity Problem
(P-LCP) family (Murty, 1978) over an arbitrary linearly ordered field `K`, establishing exact
exponential lower bounds for principal pivoting (`2 ^ n - 1` pivots) and Lemke's complementary
pivot algorithm (`2 ^ n` pivots) alongside an exact `n`-step block-pivoting contrast.

## The instance family

For any parameter `α > 0` in a linearly ordered field `K` and dimension `n : ℕ`, define

* `murtyUpperMatrix α n := (Simplex.avisChvatalMatrix α n)ᵀ`, the unit upper-triangular matrix
  with diagonal `1`, strict upper entries `2 * α ^ (j - i)`, and `0` below the diagonal;
* `murtyScaledRhs α n := -Simplex.avisChvatalObj α n`, i.e. `q_α(i) = -(α ^ (n - 1 - i))`.

Up to the positive diagonal rescaling `D = diag(α ^ (n - 1 - i))` (`M_α = D M₁ D⁻¹`,
`q_α = D q₁`), this is Murty's (1978) unit upper-triangular P-matrix instance (`α = 1` has all
strict upper entries equal to `2` and right-hand side `-1`). Every principal submatrix is unit
upper-triangular, hence has determinant `1 > 0` (`isPMatrix_murtyUpperMatrix`), and any unit
upper-triangular LCP admits at most one solution (`lcp_unique_of_unitUpperTriangular`), recovering
the P-matrix uniqueness property of Samelson, Thrall, and Wesler (1958) directly.

## Main definitions

* `Cslib.Algorithms.Lean.LCP.LCPInstance`, `Cslib.Algorithms.Lean.LCP.LCPSolution`,
  `Cslib.Algorithms.Lean.LCP.IsPMatrix`: general linear complementarity instances, solutions, and
  P-matrices.
* `Cslib.Algorithms.Lean.LCP.murtyUpperMatrix`, `Cslib.Algorithms.Lean.LCP.murtyScaledRhs`,
  `Cslib.Algorithms.Lean.LCP.murtyLCP`, `Cslib.Algorithms.Lean.LCP.murtyUniqueSolution`: Murty's
  parametric P-matrix LCP family and its unique solution.
* `Cslib.Algorithms.Lean.LCP.compW`, `Cslib.Algorithms.Lean.LCP.compZ`,
  `Cslib.Algorithms.Lean.LCP.upperBasicVal`, `Cslib.Algorithms.Lean.LCP.upperBasicSolution`,
  `Cslib.Algorithms.Lean.LCP.grayBasis`, `Cslib.Algorithms.Lean.LCP.PrincipalOutcome`,
  `Cslib.Algorithms.Lean.LCP.upperPrincipalRun`, `Cslib.Algorithms.Lean.LCP.bardRule`,
  `Cslib.Algorithms.Lean.LCP.mostNegativeRule`, `Cslib.Algorithms.Lean.LCP.upperKostrevaBlockRun`:
  complementary basic values, unit upper-triangular solution construction, and principal pivoting
  runners.
* `Cslib.Algorithms.Lean.LCP.lemkeZVar`, `Cslib.Algorithms.Lean.LCP.lemkeWVar`,
  `Cslib.Algorithms.Lean.LCP.lemkeZ0Var`, `Cslib.Algorithms.Lean.LCP.lemkeComp`,
  `Cslib.Algorithms.Lean.LCP.lemkeInitDict`, `Cslib.Algorithms.Lean.LCP.lemkeBasis`,
  `Cslib.Algorithms.Lean.LCP.lemkeLoop`, `Cslib.Algorithms.Lean.LCP.lemkeRun`,
  `Cslib.Algorithms.Lean.LCP.LemkeOutcome`: Lemke's complementary pivot algorithm (Lemke, 1965)
  executed directly via `Cslib.Algorithms.Lean.Simplex.Dictionary.pivot` and
  `Cslib.Algorithms.Lean.Simplex.Dictionary.blandLeaving`.

## Main results

* `isPMatrix_murtyUpperMatrix`, `lcp_unique_of_unitUpperTriangular`, `murtyLCP_unique`: every
  principal minor of `murtyUpperMatrix α n` is `1 > 0` and `murtyUniqueSolution` is the unique
  solution.
* `compW_sub_mulVec_compZ_upperBasicVal`, `upperBasicSolution`, `upperPrincipalRun_sound`,
  `upperKostrevaBlockRun_sound`, `compW_compZ_murty_top`: any feasible complementary basis of a
  unit upper-triangular `M` constructs a valid `LCPSolution ⟨M, q⟩`, hence `.solved B` from
  `upperPrincipalRun` or `upperKostrevaBlockRun` yields a valid `LCPSolution`, recovering
  `murtyUniqueSolution` at `grayBasis n (2 ^ n - 1)`.
* `murtyBasicVal_gray`, `murtyBasicVal_gray_neg_iff`: exact closed form
  `-Simplex.KleeMinty.bitSign N i * α ^ (n - 1 - i)` on reflected-Gray complementary bases
  `grayBasis n N`, showing that basic coordinate `i` is negative iff bit `i` of `N` is `0`
  (background: the hypercube-digraph / unique-sink-orientation view of Stickney and Watson, 1978
  and Szabó and Welzl, 2001; no separate USO type is formalized here).
* `murtyBardRun_exact`, `murtyMostNegativeRun_exact`: both Murty's smallest-index Bard rule
  (`α > 0`) and the most-negative pivoting rule (`1 ≤ α`, including Murty's original unscaled
  `α = 1` instance) execute **exact** `2 ^ n - 1` pivots.
* `kostrevaBlockRun_exact`: Kostreva's simultaneous all-switches block principal pivoting rule
  (Kostreva, 1978) terminates in **exact** `n` steps on the same instances.
* `lemkeRun_sound`, `lemkeConeVal_eq`, `lemkeCone_nonneg_iff`, `lemkeRun_murty_exact`,
  `exists_lemkeRun_murty_eq_outOfFuel_iff`: every `.solved D` output of `lemkeRun` yields a valid
  `LCPSolution`; for `n ≥ 1` at `α = 2` with covering vector `d = 1`, the ray `q + t • 1`
  traverses all `2 ^ n` complementary cones on the exact intervals
  `[2 ^ (n - 1), ∞)` at `N = 0`, `[2 ^ (n - 1) / (N + 1), 2 ^ (n - 1) / N]` for interior
  `0 < N < 2 ^ n - 1`, and `(-∞, 2 ^ (n - 1) / (2 ^ n - 1)]` (intersecting `t ≥ 0` on
  `[0, 2 ^ (n - 1) / (2 ^ n - 1)]`) at `N = 2 ^ n - 1`, and Lemke's algorithm via
  `Dictionary.pivot` executes **exact** `2 ^ n` nondegenerate pivots with
  `z_0(k) = 2 ^ (n - 1) / k` for `1 ≤ k < 2 ^ n`.

## Limitations

The principal-pivoting runners `upperPrincipalRun` and `upperKostrevaBlockRun` evaluate
complementary basic values via backward substitution (`upperBasicVal`) and are therefore sound for
unit upper-triangular matrices `M` (`M i i = 1`, `M i j = 0` for `j < i`); general P-matrix
pivoting is executed via `Simplex.Dictionary.pivot` in `lemkeRun`. All bounds count exact algebraic
pivots over a linearly ordered field `K`; no bit-length or Turing-machine time complexity is
certified.

## References

* [K. G. Murty, *Computational complexity of complementary pivot methods*][Murty1978]
* [C. E. Lemke, *Bimatrix equilibrium points and mathematical programming*][Lemke1965]
* [H. Samelson, R. M. Thrall, and O. Wesler,
  *A partition theorem for Euclidean n-space*][SamelsonThrallWesler1958]
* [M. M. Kostreva, *Block pivot methods for solving the complementarity problem*][Kostreva1978]
* [A. Stickney and L. Watson, *Digraph models of Bard-type algorithms for the linear
  complementarity problem*][StickneyWatson1978]
* [T. Szabó and E. Welzl, *Unique sink orientations of cubes*][SzaboWelzl2001]
* [V. Klee and G. J. Minty, *How good is the simplex algorithm?*][KleeMinty1972]
* [D. Avis and V. Chvátal, *Notes on Bland's Pivoting Rule*][AvisChvatal1978]
* [V. Chvátal, *Linear Programming*][Chvatal1983]
-/

public section

namespace Cslib.Algorithms.Lean.LCP

open Finset Matrix Cslib.Algorithms.Lean.Simplex

/-! ### 1. Linear Complementarity Problems and P-Matrices -/

/-- A linear complementarity problem `LCP(M, q)` in dimension `n` over a scalar type `K`:
find `w, z : Fin n → K` with `w - M *ᵥ z = q`, `w ≥ 0`, `z ≥ 0`, and `w_i * z_i = 0`. -/
structure LCPInstance (n : ℕ) (K : Type*) where
  /-- The `n × n` complementarity matrix `M`. -/
  mat : Matrix (Fin n) (Fin n) K
  /-- The right-hand side vector `q`. -/
  rhs : Fin n → K

/-- A solution `(w, z)` to `L : LCPInstance n K`. -/
structure LCPSolution {n : ℕ} {K : Type*} [Ring K] [LinearOrder K] (L : LCPInstance n K) where
  /-- The slack vector `w`. -/
  w : Fin n → K
  /-- The decision vector `z`. -/
  z : Fin n → K
  /-- The linear complementarity equation `w - M *ᵥ z = q`. -/
  eq_rhs : w - L.mat *ᵥ z = L.rhs
  /-- Componentwise nonnegativity of `w`. -/
  nonneg_w : ∀ i, 0 ≤ w i
  /-- Componentwise nonnegativity of `z`. -/
  nonneg_z : ∀ i, 0 ≤ z i
  /-- Complementarity `w_i * z_i = 0` for every coordinate `i`. -/
  comp : ∀ i, w i * z i = 0

/-- Extensionality for LCP solutions: two solutions with the same `w` and `z` are equal. -/
@[ext]
theorem LCPSolution.ext {n : ℕ} {K : Type*} [Ring K] [LinearOrder K] {L : LCPInstance n K}
    {s₁ s₂ : LCPSolution L} (hw : s₁.w = s₂.w) (hz : s₁.z = s₂.z) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hw; cases hz; rfl

/-- A matrix `M` is a **P-matrix** if every principal minor `det(M_{S,S})` is strictly positive. -/
@[expose] def IsPMatrix {n : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ S : Finset (Fin n), 0 < (M.submatrix (Subtype.val : S → Fin n) Subtype.val).det

/-- Murty's parametric unit upper-triangular matrix `M_α = (avisChvatalMatrix α n)ᵀ`, with `1` on
the diagonal, `2 * α ^ (j - i)` for `i < j`, and `0` for `j < i`. -/
@[expose] def murtyUpperMatrix {K : Type*} [Field K] (α : K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  (Simplex.avisChvatalMatrix α n)ᵀ

/-- Murty's scaled right-hand side `q_α = -avisChvatalObj α n`, i.e.
`q_α(i) = -(α ^ (n - 1 - i))`. -/
@[expose] def murtyScaledRhs {K : Type*} [Field K] (α : K) (n : ℕ) : Fin n → K :=
  -Simplex.avisChvatalObj α n

/-- Murty's parametric P-matrix LCP instance `(murtyUpperMatrix α n, murtyScaledRhs α n)`. -/
@[expose] def murtyLCP {K : Type*} [Field K] (α : K) (n : ℕ) : LCPInstance n K :=
  ⟨murtyUpperMatrix α n, murtyScaledRhs α n⟩

private theorem murtyUpperMatrix_apply {K : Type*} [Field K] (α : K) (n : ℕ) (i j : Fin n) :
    murtyUpperMatrix α n i j =
      if (i : ℕ) < j then 2 * α ^ ((j : ℕ) - i) else if (i : ℕ) = j then 1 else 0 := rfl

private theorem murtyUpperMatrix_diag {K : Type*} [Field K] (α : K) (n : ℕ) (i : Fin n) :
    murtyUpperMatrix α n i i = 1 := by
  simp only [murtyUpperMatrix_apply, lt_self_iff_false, ↓reduceIte]

private theorem murtyUpperMatrix_of_gt {K : Type*} [Field K] (α : K) (n : ℕ) {i j : Fin n}
    (h : j < i) : murtyUpperMatrix α n i j = 0 := by
  have h1 : ¬(i : ℕ) < j := not_lt.mpr (le_of_lt h)
  have h2 : (i : ℕ) ≠ j := ne_of_gt h
  simp only [murtyUpperMatrix_apply, h1, h2, ↓reduceIte]

/-- Every principal minor of `murtyUpperMatrix α n` equals `1`, hence `murtyUpperMatrix α n` is a
P-matrix over any strictly ordered field. -/
theorem isPMatrix_murtyUpperMatrix {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α : K) (n : ℕ) : IsPMatrix (murtyUpperMatrix α n) := by
  intro S
  have htri : ((murtyUpperMatrix α n).submatrix
      (Subtype.val : S → Fin n) Subtype.val).IsUpperTriangular :=
    fun _ _ hij => murtyUpperMatrix_of_gt α n hij
  rw [Matrix.det_of_isUpperTriangular htri]
  have hprod : (∏ i : S, (murtyUpperMatrix α n).submatrix
      (Subtype.val : S → Fin n) Subtype.val i i) = 1 :=
    Finset.prod_eq_one fun i _ => murtyUpperMatrix_diag α n i.val
  rw [hprod]
  exact zero_lt_one

/-- **Uniqueness for unit upper-triangular LCPs:** any LCP whose matrix has `1` on the diagonal and
`0` strictly below the diagonal has at most one solution for every right-hand side `q`. -/
theorem lcp_unique_of_unitUpperTriangular {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    {q : Fin n → K} (s₁ s₂ : LCPSolution ⟨M, q⟩) : s₁ = s₂ := by
  have hz : s₁.z = s₂.z := by
    by_contra hne
    have hne' : ∃ i : Fin n, s₁.z i ≠ s₂.z i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    set S : Finset (Fin n) := Finset.univ.filter (fun i => s₁.z i ≠ s₂.z i)
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hne'
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    set i := S.max' hS
    have hi_ne : s₁.z i ≠ s₂.z i := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hgt : ∀ j : Fin n, i < j → s₁.z j = s₂.z j := by
      intro j hj
      by_contra hjne
      have hjmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
      exact not_lt.mpr (Finset.le_max' S j hjmem) hj
    have hMz : (M *ᵥ s₁.z) i - (M *ᵥ s₂.z) i = s₁.z i - s₂.z i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [hdiag i]; simp
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hlt | hgt'
        · rw [hupper i j hlt]; simp
        · rw [hgt j hgt']; simp
      · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs
    have heq₁ := congrFun s₁.eq_rhs i
    have heq₂ := congrFun s₂.eq_rhs i
    simp only [Pi.sub_apply] at heq₁ heq₂
    have hdiff : (s₁.w i - (M *ᵥ s₁.z) i) - (s₂.w i - (M *ᵥ s₂.z) i) = 0 := by
      rw [heq₁, heq₂, sub_self]
    have hsum : (s₁.w i - s₂.w i) - ((M *ᵥ s₁.z) i - (M *ᵥ s₂.z) i) = 0 := by
      rw [← hdiff]
      abel
    rw [hMz, sub_eq_zero] at hsum
    have hwz : s₁.w i - s₂.w i = s₁.z i - s₂.z i := hsum
    have hprod_pos : 0 < (s₁.w i - s₂.w i) * (s₁.z i - s₂.z i) := by
      rw [hwz]; exact mul_self_pos.mpr (sub_ne_zero.mpr hi_ne)
    have hprod_eq : (s₁.w i - s₂.w i) * (s₁.z i - s₂.z i) =
        -(s₁.w i * s₂.z i + s₂.w i * s₁.z i) := by
      rw [sub_mul, mul_sub, mul_sub, s₁.comp i, s₂.comp i]
      abel
    have hnonneg : 0 ≤ s₁.w i * s₂.z i + s₂.w i * s₁.z i :=
      add_nonneg (mul_nonneg (s₁.nonneg_w i) (s₂.nonneg_z i))
        (mul_nonneg (s₂.nonneg_w i) (s₁.nonneg_z i))
    rw [hprod_eq] at hprod_pos
    exact absurd (neg_pos.mp hprod_pos) (not_lt.mpr hnonneg)
  have hw : s₁.w = s₂.w := by
    funext i
    have heq₁ := congrFun s₁.eq_rhs i
    have heq₂ := congrFun s₂.eq_rhs i
    simp only [Pi.sub_apply, hz] at heq₁ heq₂
    exact sub_left_inj.mp (heq₁.trans heq₂.symm)
  exact LCPSolution.ext hw hz

/-- The explicit unique solution to `murtyLCP α n` for `0 ≤ α`: `z = e_{n-1}` and
`w_i = α ^ (n - 1 - i)` for `i < n - 1`, `w_{n-1} = 0`. -/
@[expose] def murtyUniqueSolution {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 ≤ α) (n : ℕ) : LCPSolution (murtyLCP α n) where
  w i := if i.val = n - 1 then 0 else α ^ (n - 1 - i.val)
  z i := if i.val = n - 1 then 1 else 0
  eq_rhs := by
    funext i
    simp only [Pi.sub_apply, murtyLCP, murtyScaledRhs, Pi.neg_apply, Simplex.avisChvatalObj,
      Matrix.mulVec, dotProduct]
    have hlast_lt : n - 1 < n := by have := i.isLt; omega
    set last : Fin n := ⟨n - 1, hlast_lt⟩
    have hsum : ∑ j : Fin n, murtyUpperMatrix α n i j * (if j.val = n - 1 then (1 : K) else 0) =
        murtyUpperMatrix α n i last := by
      rw [Finset.sum_eq_single last]
      · simp only [last, ↓reduceIte, mul_one]
      · intro j _ hj
        have hjne : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
        simp only [hjne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ last) h
    rw [hsum]
    by_cases hi : i.val = n - 1
    · have hil : i = last := Fin.ext hi
      subst hil
      simp only [last, ↓reduceIte, murtyUpperMatrix_diag, Nat.sub_self, pow_zero, zero_sub]
    · have hilt : i.val < last.val := by simp only [last]; have := i.isLt; omega
      simp only [hi, ↓reduceIte, murtyUpperMatrix_apply, hilt, last]
      ring
  nonneg_w i := by
    by_cases hi : i.val = n - 1
    · simp only [hi, ↓reduceIte, le_refl]
    · simp only [hi, ↓reduceIte]; exact pow_nonneg hα _
  nonneg_z i := by
    by_cases hi : i.val = n - 1
    · simp only [hi, ↓reduceIte, zero_le_one]
    · simp only [hi, ↓reduceIte, le_refl]
  comp i := by
    by_cases hi : i.val = n - 1 <;> simp only [hi, ↓reduceIte, zero_mul, mul_zero]

/-- Every solution of `murtyLCP α n` equals `murtyUniqueSolution hα n`. -/
theorem murtyLCP_unique {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 ≤ α) (n : ℕ) (s : LCPSolution (murtyLCP α n)) :
    s = murtyUniqueSolution hα n :=
  lcp_unique_of_unitUpperTriangular (murtyUpperMatrix_diag α n)
    (fun _ _ h => murtyUpperMatrix_of_gt α n h) s (murtyUniqueSolution hα n)

/-! ### 2. Complementary Bases, Reflected-Gray Closed Form, and Principal Pivoting -/

/-- The slack vector `w` determined by a complementary basis `B : Fin n → Bool` (`B i = true`
means `z_i` is basic, so `w_i = 0`; `B i = false` means `w_i` is basic, so `w_i = x_i`) and basic
values `x : Fin n → K`. -/
@[expose] def compW {n : ℕ} {K : Type*} [Zero K] (B : Fin n → Bool) (x : Fin n → K) : Fin n → K :=
  fun i => if B i then 0 else x i

/-- The decision vector `z` determined by a complementary basis `B : Fin n → Bool` (`B i = true`
means `z_i` is basic, so `z_i = x_i`; `B i = false` means `w_i` is basic, so `z_i = 0`) and basic
values `x : Fin n → K`. -/
@[expose] def compZ {n : ℕ} {K : Type*} [Zero K] (B : Fin n → Bool) (x : Fin n → K) : Fin n → K :=
  fun i => if B i then x i else 0

/-- The unique complementary basic value vector `x` solving `compW B x - M *ᵥ compZ B x = q` for a
unit upper-triangular matrix `M`, computed by backward substitution from `n - 1` down to `0`. -/
@[expose] def upperBasicVal {n : ℕ} {K : Type*} [Ring K] (M : Matrix (Fin n) (Fin n) K)
    (q : Fin n → K) (B : Fin n → Bool) : Fin n → K :=
  (List.range n).foldl
    (fun prev k i =>
      if n - 1 - i.val = k then
        let t := q i + ∑ j : Fin n,
          if i.val < j.val then M i j * (if B j then prev j else 0) else 0
        if B i then -t else t
      else prev i)
    (fun _ => 0)

private def upperBasicValPrefix {n : ℕ} {K : Type*} [Ring K] (M : Matrix (Fin n) (Fin n) K)
    (q : Fin n → K) (B : Fin n → Bool) (k : ℕ) : Fin n → K :=
  (List.range k).foldl
    (fun prev r i =>
      if n - 1 - i.val = r then
        let t := q i + ∑ j : Fin n,
          if i.val < j.val then M i j * (if B j then prev j else 0) else 0
        if B i then -t else t
      else prev i)
    (fun _ => 0)

private theorem upperBasicValPrefix_succ {n : ℕ} {K : Type*} [Ring K]
    (M : Matrix (Fin n) (Fin n) K) (q : Fin n → K) (B : Fin n → Bool) (k : ℕ) (i : Fin n) :
    upperBasicValPrefix M q B (k + 1) i =
      if n - 1 - i.val = k then
        let t := q i + ∑ j : Fin n,
          if i.val < j.val then M i j * (if B j then upperBasicValPrefix M q B k j else 0) else 0
        if B i then -t else t
      else upperBasicValPrefix M q B k i := by
  simp only [upperBasicValPrefix, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

private theorem upperBasicValPrefix_stable {n : ℕ} {K : Type*} [Ring K]
    (M : Matrix (Fin n) (Fin n) K) (q : Fin n → K) (B : Fin n → Bool) {k m : ℕ} (hkm : k ≤ m)
    {i : Fin n} (hi : n - 1 - i.val < k) :
    upperBasicValPrefix M q B m i = upperBasicValPrefix M q B k i := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hne : n - 1 - i.val ≠ m := by omega
    rw [upperBasicValPrefix_succ, ite_eq_right hne]
    exact ih

private theorem upperBasicVal_eq {n : ℕ} {K : Type*} [Ring K] (M : Matrix (Fin n) (Fin n) K)
    (q : Fin n → K) (B : Fin n → Bool) (i : Fin n) :
    upperBasicVal M q B i =
      if B i then
        -(q i + ∑ j : Fin n,
          if i.val < j.val then M i j * (if B j then upperBasicVal M q B j else 0) else 0)
      else
        q i + ∑ j : Fin n,
          if i.val < j.val then M i j * (if B j then upperBasicVal M q B j else 0) else 0 := by
  have heq : upperBasicVal M q B = upperBasicValPrefix M q B n := rfl
  rw [heq]
  set k := n - 1 - i.val
  have hk1 : k + 1 ≤ n := by have := i.isLt; omega
  rw [upperBasicValPrefix_stable M q B hk1 (Nat.lt_succ_self k), upperBasicValPrefix_succ]
  simp only [show n - 1 - i.val = k from rfl, ↓reduceIte]
  have hsum :
      (∑ j : Fin n, if i.val < j.val then
        M i j * (if B j then upperBasicValPrefix M q B k j else 0) else 0) =
      (∑ j : Fin n, if i.val < j.val then
        M i j * (if B j then upperBasicValPrefix M q B n j else 0) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij hBj
    · have hjlt : n - 1 - j.val < k := by omega
      rw [upperBasicValPrefix_stable M q B (by omega : k ≤ n) hjlt]
    · rfl
    · rfl
  rw [hsum]

private theorem upper_sum_split {n : ℕ} {K : Type*} [Ring K] {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    (B : Fin n → Bool) (x : Fin n → K) (i : Fin n) :
    (∑ j : Fin n, M i j * (if B j then x j else 0)) =
      (if B i then x i else 0) +
      ∑ j : Fin n, if i.val < j.val then M i j * (if B j then x j else 0) else 0 := by
  have h1 : ∀ j : Fin n, M i j * (if B j then x j else 0) =
      (if j = i then (if B i then x i else 0) else 0) +
      (if i.val < j.val then M i j * (if B j then x j else 0) else 0) := by
    intro j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : j ≠ i := ne_of_gt hij
      have hlt : i.val < j.val := hij
      simp only [hne, hlt, ↓reduceIte, zero_add]
    · simp only [↓reduceIte, lt_self_iff_false, add_zero, hdiag i, one_mul]
    · have hne : j ≠ i := ne_of_lt hji
      have hnot : ¬(i.val < j.val) := not_lt.mpr (le_of_lt hji)
      simp only [hne, hnot, ↓reduceIte, add_zero, hupper i j hji, zero_mul]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
  · intro j _ hji; simp only [hji, ↓reduceIte]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- For a unit upper-triangular matrix `M`, `upperBasicVal M q B` satisfies the complementary
system `compW B x - M *ᵥ compZ B x = q`. -/
theorem compW_sub_mulVec_compZ_upperBasicVal {n : ℕ} {K : Type*} [Ring K]
    {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    (q : Fin n → K) (B : Fin n → Bool) :
    compW B (upperBasicVal M q B) - M *ᵥ compZ B (upperBasicVal M q B) = q := by
  funext i
  simp only [Pi.sub_apply, compW, compZ, Matrix.mulVec, dotProduct]
  rw [upper_sum_split hdiag hupper B (upperBasicVal M q B) i]
  have hval := upperBasicVal_eq M q B i
  cases hBi : B i <;>
    simp only [hBi, Bool.false_eq_true, ↓reduceIte, zero_add, zero_sub] at hval ⊢ <;>
    rw [hval] <;> abel

private theorem eq_upperBasicVal_of_comp_eq {n : ℕ} {K : Type*} [Ring K]
    {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    {q : Fin n → K} {B : Fin n → Bool} {x : Fin n → K}
    (hx : compW B x - M *ᵥ compZ B x = q) :
    x = upperBasicVal M q B := by
  have hstep : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d → x i = upperBasicVal M q B i := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hid
      have hrow := congrFun hx i
      simp only [Pi.sub_apply, compW, compZ, Matrix.mulVec, dotProduct] at hrow
      rw [upper_sum_split hdiag hupper B x i] at hrow
      have hsum_eq :
          (∑ j : Fin n, if i.val < j.val then M i j * (if B j then x j else 0) else 0) =
          (∑ j : Fin n, if i.val < j.val then
            M i j * (if B j then upperBasicVal M q B j else 0) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij hBj
        · have hjd : n - 1 - j.val < d := by omega
          rw [ih (n - 1 - j.val) hjd j rfl]
        · rfl
        · rfl
      rw [hsum_eq] at hrow
      have hval := upperBasicVal_eq M q B i
      cases hBi : B i <;>
        simp only [hBi, Bool.false_eq_true, ↓reduceIte, zero_add, zero_sub] at hrow hval <;>
        rw [hval, ← hrow] <;> abel
  funext i
  exact hstep (n - 1 - i.val) i rfl

/-- Construct an `LCPSolution ⟨M, q⟩` from any complementary basis `B` of a unit upper-triangular
matrix `M` whose `upperBasicVal` is componentwise nonnegative. -/
@[expose] def upperBasicSolution {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    (q : Fin n → K) (B : Fin n → Bool)
    (hfeas : ∀ i : Fin n, 0 ≤ upperBasicVal M q B i) : LCPSolution ⟨M, q⟩ where
  w := compW B (upperBasicVal M q B)
  z := compZ B (upperBasicVal M q B)
  eq_rhs := compW_sub_mulVec_compZ_upperBasicVal hdiag hupper q B
  nonneg_w i := by
    simp only [compW]
    split_ifs
    · exact le_refl 0
    · exact hfeas i
  nonneg_z i := by
    simp only [compZ]
    split_ifs
    · exact hfeas i
    · exact le_refl 0
  comp i := by
    simp only [compW, compZ]
    cases B i <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero]

/-- The reflected-Gray complementary basis `B(N)` on `Fin n`: coordinate `k` is basic in `z` iff
`KleeMinty.flipped N k = true`. -/
@[expose] def grayBasis (n N : ℕ) : Fin n → Bool :=
  fun k => Simplex.KleeMinty.flipped N k.val

private theorem telescope_fin_sum {n : ℕ} {K : Type*} [AddCommGroup K] (f : ℕ → K) (i : Fin n) :
    (∑ j : Fin n, if i.val < j.val then f j.val - f (j.val + 1) else 0) =
      f (i.val + 1) - f n := by
  have h1 : (∑ j : Fin n, if i.val < j.val then f j.val - f (j.val + 1) else 0) =
      ∑ j ∈ Finset.Ico (i.val + 1) n, (f j - f (j + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if i.val < j then f j - f (j + 1) else 0) n]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h1]
  have htel : ∀ m, i.val + 1 ≤ m →
      ∑ j ∈ Finset.Ico (i.val + 1) m, (f j - f (j + 1)) = f (i.val + 1) - f m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      abel
  exact htel n i.isLt

/-- **Reflected-Gray closed-form basic value (`murtyBasicVal_gray`):** at complementary basis
`grayBasis n N` (`N < 2 ^ n`), the basic value at coordinate `i` of `murtyLCP α n` is identically
`(-Simplex.KleeMinty.bitSign N i) * α ^ (n - 1 - i)`. -/
theorem murtyBasicVal_gray {K : Type*} [Field K] (α : K) {n N : ℕ} (hN : N < 2 ^ n) (i : Fin n) :
    upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N) i =
      (-Simplex.KleeMinty.bitSign N i.val) * α ^ (n - 1 - i.val) := by
  let x : Fin n → K := fun j => (-Simplex.KleeMinty.bitSign N j.val) * α ^ (n - 1 - j.val)
  suffices hx : compW (grayBasis n N) x - murtyUpperMatrix α n *ᵥ compZ (grayBasis n N) x =
      murtyScaledRhs α n by
    exact (congrFun (eq_upperBasicVal_of_comp_eq (murtyUpperMatrix_diag α n)
      (fun _ _ h => murtyUpperMatrix_of_gt α n h) hx) i).symm
  funext r
  simp only [Pi.sub_apply, compW, compZ, Matrix.mulVec, dotProduct, murtyScaledRhs, Pi.neg_apply,
    Simplex.avisChvatalObj]
  rw [upper_sum_split (murtyUpperMatrix_diag α n) (fun _ _ h => murtyUpperMatrix_of_gt α n h)
    (grayBasis n N) x r]
  dsimp only [grayBasis]
  let b : ℕ → K := fun k => if N.testBit k then 1 else 0
  have htail :
      (∑ j : Fin n, if r.val < j.val then
        murtyUpperMatrix α n r j * (if Simplex.KleeMinty.flipped N j.val then x j else 0) else 0) =
      2 * α ^ (n - 1 - r.val) * b (r.val + 1) := by
    have hterm : ∀ j : Fin n,
        (if r.val < j.val then
          murtyUpperMatrix α n r j * (if Simplex.KleeMinty.flipped N j.val then x j else 0)
          else 0) =
        2 * α ^ (n - 1 - r.val) * (if r.val < j.val then b j.val - b (j.val + 1) else 0) := by
      intro j
      by_cases hrj : r.val < j.val
      · simp only [hrj, ↓reduceIte, murtyUpperMatrix_apply, x, Simplex.KleeMinty.flipped,
          Simplex.KleeMinty.bitSign, b]
        have hexp : j.val - r.val + (n - 1 - j.val) = n - 1 - r.val := by omega
        have hpow : α ^ (j.val - r.val) * α ^ (n - 1 - j.val) = α ^ (n - 1 - r.val) := by
          rw [← pow_add, hexp]
        rcases Bool.eq_false_or_eq_true (N.testBit j.val) with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (N.testBit (j.val + 1)) with h2 | h2 <;>
          simp only [h1, h2, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte, mul_zero, sub_self, one_mul, neg_mul, sub_zero,
            zero_sub, mul_neg, neg_neg]
        · linear_combination (2 : K) * hpow
        · linear_combination -(2 : K) * hpow
      · simp only [hrj, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, telescope_fin_sum b r]
    have hbn : b n = 0 := by
      simp only [b, Nat.testBit_lt_two_pow hN, Bool.false_eq_true, ↓reduceIte]
    rw [hbn, sub_zero]
  erw [htail]
  change (if Simplex.KleeMinty.flipped N r.val then (0 : K) else x r) -
      ((if Simplex.KleeMinty.flipped N r.val then x r else 0) +
        2 * α ^ (n - 1 - r.val) * b (r.val + 1)) = -(α ^ (n - 1 - r.val))
  have hhead : (if Simplex.KleeMinty.flipped N r.val then (0 : K) else x r) -
      (if Simplex.KleeMinty.flipped N r.val then x r else 0) =
      (-Simplex.KleeMinty.bitSign N (r.val + 1)) * α ^ (n - 1 - r.val) := by
    have hf := Simplex.KleeMinty.bitSign_succ (K := K) N r.val
    cases hfl : Simplex.KleeMinty.flipped N r.val
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte, sub_zero, x] at hf ⊢
      rw [hf]
    · simp only [hfl, ↓reduceIte, zero_sub, x] at hf ⊢
      rw [hf]; ring
  have hb_eq : (-Simplex.KleeMinty.bitSign (K := K) N (r.val + 1)) - 2 * b (r.val + 1) = -1 := by
    simp only [Simplex.KleeMinty.bitSign, b]
    rcases Bool.eq_false_or_eq_true (N.testBit (r.val + 1)) with h | h <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte] <;> ring
  linear_combination hhead + α ^ (n - 1 - r.val) * hb_eq

/-- For `α > 0` and `N < 2 ^ n`, coordinate `i` of `murtyLCP α n` is negative at `grayBasis n N`
if and only if bit `i` of `N` is `false`. -/
theorem murtyBasicVal_gray_neg_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 < α) {n N : ℕ} (hN : N < 2 ^ n) (i : Fin n) :
    upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N) i < 0 ↔
      N.testBit i.val = false := by
  rw [murtyBasicVal_gray α hN i]
  have hpow : (0 : K) < α ^ (n - 1 - i.val) := pow_pos hα _
  simp only [Simplex.KleeMinty.bitSign]
  rcases Bool.eq_false_or_eq_true (N.testBit i.val) with hbit | hbit
  · simp only [hbit, ↓reduceIte, neg_neg, one_mul, Bool.true_eq_false, iff_false, not_lt]
    exact hpow.le
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_lt_zero, iff_true]
    exact hpow

private theorem grayBasis_flip_eq_toggle (n N : ℕ) (j : Fin n) :
    Function.update (grayBasis n N) j (!grayBasis n N j) =
      grayBasis n (Simplex.AvisChvatal.toggle N j.val) := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self, grayBasis, Simplex.AvisChvatal.flipped_toggle, ↓reduceIte]
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [Function.update_of_ne hij, grayBasis, Simplex.AvisChvatal.flipped_toggle, hne,
      ↓reduceIte]

private theorem mod_two_pow_lt_of_testBit_false {N i : ℕ} (hi : N.testBit i = false) :
    N % 2 ^ (i + 1) < 2 ^ i := by
  have hbit : (N % 2 ^ (i + 1)).testBit i = false := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.lt_succ_self i), Bool.true_and, hi]
  set q := (N % 2 ^ (i + 1)) / 2 ^ i
  have hq_lt : q < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr (by
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.mod_lt N (Nat.two_pow_pos (i + 1)))
  have hq_ne1 : q % 2 ≠ 1 := by
    have h1 := hbit
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h1
    exact h1
  have hq0 : q = 0 := by
    match hq : q with
    | 0 => rfl
    | 1 => exact absurd rfl hq_ne1
    | _ + 2 => omega
  have hdiv := Nat.div_add_mod (N % 2 ^ (i + 1)) (2 ^ i)
  have hrem := Nat.mod_lt (N % 2 ^ (i + 1)) (Nat.two_pow_pos i)
  change 2 ^ i * q + N % 2 ^ (i + 1) % 2 ^ i = N % 2 ^ (i + 1) at hdiv
  rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv
  omega

/-- Outcome of a fueled principal pivoting run on a complementary basis. -/
inductive PrincipalOutcome (n : ℕ) where
  /-- The algorithm reached a feasible complementary basis (all basic values nonnegative). -/
  | solved (basis : Fin n → Bool)
  /-- The pivoting rule returned `none` at an infeasible complementary basis. -/
  | stuck (basis : Fin n → Bool)
  /-- Fuel was exhausted before reaching a feasible complementary basis. -/
  | outOfFuel (basis : Fin n → Bool)
  deriving DecidableEq

/-- Single-coordinate principal pivoting runner for a unit upper-triangular matrix `M` with fuel
`f`: evaluates basic values via backward substitution (`upperBasicVal M q B`), stops with
`.solved B` when all basic values are nonnegative, returns `.stuck B` if `rule` returns `none` at
an infeasible basis, and otherwise flips the coordinate chosen by `rule`. -/
@[expose] def upperPrincipalRun {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    (rule : (Fin n → K) → Option (Fin n)) (M : Matrix (Fin n) (Fin n) K)
    (q : Fin n → K) (B : Fin n → Bool) : ℕ → PrincipalOutcome n
  | 0 =>
    let x := upperBasicVal M q B
    if ∀ i : Fin n, 0 ≤ x i then .solved B else .outOfFuel B
  | f + 1 =>
    let x := upperBasicVal M q B
    if ∀ i : Fin n, 0 ≤ x i then .solved B
    else match rule x with
      | none => .stuck B
      | some j => upperPrincipalRun rule M q (Function.update B j (!B j)) f

private theorem upperRun_nonneg_of_solved {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    {M : Matrix (Fin n) (Fin n) K} {q : Fin n → K} {B' : Fin n → Bool}
    {run : (Fin n → Bool) → ℕ → PrincipalOutcome n}
    (hzero : ∀ B, run B 0 =
      if ∀ i : Fin n, 0 ≤ upperBasicVal M q B i then .solved B else .outOfFuel B)
    (hsucc : ∀ B f, run B (f + 1) = .solved B' →
      ((∀ i : Fin n, 0 ≤ upperBasicVal M q B i) ∧ B = B') ∨ ∃ B₁, run B₁ f = .solved B')
    {B : Fin n → Bool} {f : ℕ} (hrun : run B f = .solved B') :
    ∀ i : Fin n, 0 ≤ upperBasicVal M q B' i := by
  induction f generalizing B with
  | zero =>
    rw [hzero] at hrun
    split_ifs at hrun with hfeas
    cases hrun; exact hfeas
  | succ f ih =>
    rcases hsucc B f hrun with ⟨hfeas, rfl⟩ | ⟨B₁, h₁⟩
    · exact hfeas
    · exact ih h₁

/-- Any basis returned via `.solved B'` by `upperPrincipalRun` has nonnegative `upperBasicVal`. -/
private theorem upperBasicVal_nonneg_of_upperPrincipalRun_eq_solved {n : ℕ} {K : Type*}
    [Ring K] [LinearOrder K] {rule : (Fin n → K) → Option (Fin n)}
    {M : Matrix (Fin n) (Fin n) K} {q : Fin n → K} {B B' : Fin n → Bool} {f : ℕ}
    (hrun : upperPrincipalRun rule M q B f = .solved B') :
    ∀ i : Fin n, 0 ≤ upperBasicVal M q B' i :=
  upperRun_nonneg_of_solved (fun _ => rfl) (fun B f h => by
    rw [upperPrincipalRun] at h; dsimp only at h
    split_ifs at h with hfeas
    · cases h; exact Or.inl ⟨hfeas, rfl⟩
    · cases hsel : rule (upperBasicVal M q B) with
      | none => rw [hsel] at h; cases h
      | some j => rw [hsel] at h; exact Or.inr ⟨Function.update B j (!B j), h⟩) hrun

/-- **Soundness of `upperPrincipalRun`:** if `upperPrincipalRun` terminates with `.solved B'` on a
unit upper-triangular matrix `M`, then `(compW B' x, compZ B' x)` at `x = upperBasicVal M q B'` is
a valid `LCPSolution ⟨M, q⟩`. -/
theorem upperPrincipalRun_sound {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    {rule : (Fin n → K) → Option (Fin n)} {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    {q : Fin n → K} {B B' : Fin n → Bool} {f : ℕ}
    (hrun : upperPrincipalRun rule M q B f = .solved B') :
    ∃ s : LCPSolution ⟨M, q⟩,
      s.w = compW B' (upperBasicVal M q B') ∧ s.z = compZ B' (upperBasicVal M q B') :=
  ⟨upperBasicSolution hdiag hupper q B'
    (upperBasicVal_nonneg_of_upperPrincipalRun_eq_solved hrun), rfl, rfl⟩

/-- Murty's Bard-type smallest-index pivoting rule: selects the smallest coordinate `i` with
`x i < 0`. -/
@[expose] def bardRule {n : ℕ} {K : Type*} [LinearOrder K] [Zero K] (x : Fin n → K) :
    Option (Fin n) :=
  Simplex.minOpt (Finset.univ.filter fun i : Fin n => x i < 0)

/-- Steepest-violation (most-negative) pivoting rule: selects the smallest coordinate `i`
minimizing `x i` among all violated coordinates `x i < 0`. -/
@[expose] def mostNegativeRule {n : ℕ} {K : Type*} [LinearOrder K] [Zero K] (x : Fin n → K) :
    Option (Fin n) :=
  let negs := Finset.univ.filter fun i : Fin n => x i < 0
  Simplex.minOpt (negs.filter fun i => ∀ k ∈ negs, x i ≤ x k)

private theorem bardRule_murty {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 < α) {n N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ j : Fin n, N.testBit j.val = false ∧ (∀ l < j.val, N.testBit l = true) ∧
      bardRule (upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N)) =
        some j := by
  have hNlt : N < 2 ^ n := lt_of_lt_of_le hN (Nat.sub_le _ _)
  obtain ⟨j, hj_lt, hj0, hlow⟩ := Nat.exists_lowest_zero hN
  refine ⟨⟨j, hj_lt⟩, hj0, hlow, ?_⟩
  rw [bardRule, Simplex.minOpt_eq_some_iff]
  refine ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (murtyBasicVal_gray_neg_iff hα hNlt ⟨j, hj_lt⟩).mpr hj0⟩, ?_⟩
  intro i hi
  have hi0 := (murtyBasicVal_gray_neg_iff hα hNlt i).mp (Finset.mem_filter.mp hi).2
  by_contra hlt
  exact Bool.false_ne_true (hi0.symm.trans (hlow i.val (not_le.mp hlt)))

private theorem mostNegativeRule_murty {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : K} (hα : 1 ≤ α) {n N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ j : Fin n, N.testBit j.val = false ∧ (∀ l < j.val, N.testBit l = true) ∧
      mostNegativeRule (upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
        (grayBasis n N)) = some j := by
  have hα_pos : (0 : K) < α := zero_lt_one.trans_le hα
  have hNlt : N < 2 ^ n := lt_of_lt_of_le hN (Nat.sub_le _ _)
  obtain ⟨j, hj_lt, hj0, hlow⟩ := Nat.exists_lowest_zero hN
  set jF : Fin n := ⟨j, hj_lt⟩
  refine ⟨jF, hj0, hlow, ?_⟩
  set x := upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N)
  set negs := Finset.univ.filter fun i : Fin n => x i < 0
  have hjmem : jF ∈ negs := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (murtyBasicVal_gray_neg_iff hα_pos hNlt jF).mpr hj0⟩
  have hx_neg : ∀ i ∈ negs, x i = -(α ^ (n - 1 - i.val)) := by
    intro i hi
    have hi0 := (murtyBasicVal_gray_neg_iff hα_pos hNlt i).mp (Finset.mem_filter.mp hi).2
    rw [show x i = (-Simplex.KleeMinty.bitSign N i.val) * α ^ (n - 1 - i.val) from
      murtyBasicVal_gray α hNlt i]
    simp only [Simplex.KleeMinty.bitSign, hi0, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
  rw [mostNegativeRule, Simplex.minOpt_eq_some_iff]
  refine ⟨Finset.mem_filter.mpr ⟨hjmem, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [hx_neg jF hjmem, hx_neg i hi, neg_le_neg_iff]
    have hji : j ≤ i.val := by
      by_contra hlt
      have hi0 := (murtyBasicVal_gray_neg_iff hα_pos hNlt i).mp (Finset.mem_filter.mp hi).2
      exact Bool.false_ne_true (hi0.symm.trans (hlow i.val (not_le.mp hlt)))
    have hjv : jF.val = j := rfl
    rw [hjv]
    exact pow_le_pow_right₀ hα (by omega)
  · have hi0 := (murtyBasicVal_gray_neg_iff hα_pos hNlt i).mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    by_contra hlt
    exact Bool.false_ne_true (hi0.symm.trans (hlow i.val (not_le.mp hlt)))

private theorem murtyBasicVal_nonneg_iff_top {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : K} (hα : 0 < α) {n N : ℕ} (hN : N < 2 ^ n) :
    (∀ i : Fin n, 0 ≤ upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
      (grayBasis n N) i) ↔ N = 2 ^ n - 1 := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hk : k < n
    · simp only [hk, decide_true]
      have hnotlt := not_lt.mpr (h ⟨k, hk⟩)
      rw [murtyBasicVal_gray_neg_iff hα hN ⟨k, hk⟩] at hnotlt
      exact Bool.eq_true_of_not_eq_false hnotlt
    · simp only [hk, decide_false]
      have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right Nat.two_pos (not_lt.mp hk)
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hN hpow)
  · rintro rfl i
    by_contra hlt
    have hi0 := (murtyBasicVal_gray_neg_iff hα hN i).mp (not_le.mp hlt)
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt] at hi0
    exact Bool.false_ne_true.symm hi0

/-- For `0 ≤ α`, evaluating `(compW B x, compZ B x)` at the top reflected-Gray basis
`B = grayBasis n (2 ^ n - 1)` and `x = upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) B`
recovers `murtyUniqueSolution hα n`. -/
theorem compW_compZ_murty_top {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 ≤ α) (n : ℕ) :
    compW (grayBasis n (2 ^ n - 1))
        (upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n (2 ^ n - 1))) =
      (murtyUniqueSolution hα n).w ∧
    compZ (grayBasis n (2 ^ n - 1))
        (upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n (2 ^ n - 1))) =
      (murtyUniqueSolution hα n).z := by
  have hfeas : ∀ i : Fin n, 0 ≤ upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
      (grayBasis n (2 ^ n - 1)) i := by
    intro i
    have htop := Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
    have hbi : (2 ^ n - 1).testBit i.val = true := by
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true i.isLt
    rw [murtyBasicVal_gray α htop i, Simplex.KleeMinty.bitSign, hbi]
    simp only [↓reduceIte, neg_neg, one_mul]
    exact pow_nonneg hα _
  have hsol : upperBasicSolution (murtyUpperMatrix_diag α n)
      (fun _ _ h => murtyUpperMatrix_of_gt α n h) (murtyScaledRhs α n)
      (grayBasis n (2 ^ n - 1)) hfeas = murtyUniqueSolution hα n :=
    murtyLCP_unique hα n _
  exact ⟨congrArg LCPSolution.w hsol, congrArg LCPSolution.z hsol⟩

private theorem upperPrincipalRun_gray_step {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {α : K} (hα : 0 < α) {n : ℕ}
    {rule : (Fin n → K) → Option (Fin n)}
    (hrule : ∀ N, N < 2 ^ n - 1 → ∃ j : Fin n, N.testBit j.val = false ∧
      (∀ l < j.val, N.testBit l = true) ∧
      rule (upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N)) = some j)
    {N : ℕ} (hN : N ≤ 2 ^ n - 1) (f : ℕ) :
    upperPrincipalRun rule (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N) f =
      if N + f < 2 ^ n - 1 then .outOfFuel (grayBasis n (N + f))
      else .solved (grayBasis n (2 ^ n - 1)) := by
  induction f generalizing N with
  | zero =>
    have hNlt : N < 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
    by_cases htop : N = 2 ^ n - 1
    · subst htop
      have hall := (murtyBasicVal_nonneg_iff_top hα hNlt).mpr rfl
      rw [upperPrincipalRun]
      dsimp only
      rw [ite_eq_left hall, add_zero, ite_eq_right (lt_irrefl _)]
    · have hnot : ¬∀ i : Fin n, 0 ≤ upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
          (grayBasis n N) i := fun h => htop ((murtyBasicVal_nonneg_iff_top hα hNlt).mp h)
      have hlt : N + 0 < 2 ^ n - 1 := by omega
      rw [upperPrincipalRun]
      dsimp only
      rw [ite_eq_right hnot, ite_eq_left hlt, add_zero]
  | succ f ih =>
    have hNlt : N < 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
    by_cases htop : N = 2 ^ n - 1
    · subst htop
      have hall := (murtyBasicVal_nonneg_iff_top hα hNlt).mpr rfl
      have hnotlt : ¬(2 ^ n - 1 + (f + 1) < 2 ^ n - 1) := by omega
      rw [upperPrincipalRun]
      dsimp only
      rw [ite_eq_left hall, ite_eq_right hnotlt]
    · have hNstrict : N < 2 ^ n - 1 := by omega
      have hnot : ¬∀ i : Fin n, 0 ≤ upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
          (grayBasis n N) i := fun h => htop ((murtyBasicVal_nonneg_iff_top hα hNlt).mp h)
      obtain ⟨j, hj0, hlow, hsel⟩ := hrule N hNstrict
      rw [upperPrincipalRun]
      dsimp only
      rw [ite_eq_right hnot, hsel]
      dsimp only
      rw [grayBasis_flip_eq_toggle, Simplex.AvisChvatal.toggle_of_lowest_zero hj0 hlow,
        ih (by omega)]
      have heq : N + 1 + f = N + (f + 1) := by omega
      rw [heq]

/-- **Murty's Bard-type smallest-index exponential trap:** for any `α > 0`, starting from the
all-slack basis `grayBasis n 0`, Murty's smallest-index principal pivoting rule visits all `2 ^ n`
reflected-Gray bases `grayBasis n 0, …, grayBasis n (2 ^ n - 1)` in exact `2 ^ n - 1` pivots. -/
theorem murtyBardRun_exact {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 < α) (n f : ℕ) :
    upperPrincipalRun bardRule (murtyUpperMatrix α n) (murtyScaledRhs α n) (fun _ => false) f =
      if f < 2 ^ n - 1 then .outOfFuel (grayBasis n f)
      else .solved (grayBasis n (2 ^ n - 1)) := by
  have h0 : (fun _ : Fin n => false) = grayBasis n 0 := by
    funext i; simp only [grayBasis, Simplex.KleeMinty.flipped, Nat.zero_testBit, Bool.xor_self]
  rw [h0]
  simpa only [zero_add] using upperPrincipalRun_gray_step hα (fun N hN => bardRule_murty hα hN)
    (Nat.zero_le _) f

/-- **Most-negative (largest-violation) exponential trap:** for any `1 ≤ α` (including Murty's
original unscaled `α = 1` instance), starting from the all-slack basis, most-negative principal
pivoting takes the exact same `2 ^ n - 1` pivots as Murty's smallest-index rule. -/
theorem murtyMostNegativeRun_exact {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 1 ≤ α) (n f : ℕ) :
    upperPrincipalRun mostNegativeRule (murtyUpperMatrix α n) (murtyScaledRhs α n)
        (fun _ => false) f =
      if f < 2 ^ n - 1 then .outOfFuel (grayBasis n f)
      else .solved (grayBasis n (2 ^ n - 1)) := by
  have hα_pos : (0 : K) < α := zero_lt_one.trans_le hα
  have h0 : (fun _ : Fin n => false) = grayBasis n 0 := by
    funext i; simp only [grayBasis, Simplex.KleeMinty.flipped, Nat.zero_testBit, Bool.xor_self]
  rw [h0]
  simpa only [zero_add] using upperPrincipalRun_gray_step hα_pos
    (fun N hN => mostNegativeRule_murty hα hN) (Nat.zero_le _) f

/-! ### 3. Kostreva Block Principal Pivoting Contrast (`n` Steps) -/

/-- Kostreva's simultaneous all-switches block principal pivoting runner for a unit upper-triangular
matrix `M` (Kostreva, 1978): evaluates basic values via backward substitution (`upperBasicVal`) and
flips every coordinate `i` with `upperBasicVal M q B i < 0` simultaneously in a single block
step. -/
@[expose] def upperKostrevaBlockRun {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    (M : Matrix (Fin n) (Fin n) K) (q : Fin n → K) (B : Fin n → Bool) : ℕ → PrincipalOutcome n
  | 0 =>
    let x := upperBasicVal M q B
    if ∀ i : Fin n, 0 ≤ x i then .solved B else .outOfFuel B
  | f + 1 =>
    let x := upperBasicVal M q B
    if ∀ i : Fin n, 0 ≤ x i then .solved B
    else upperKostrevaBlockRun M q (fun i => if x i < 0 then !B i else B i) f

/-- Any basis returned via `.solved B'` by `upperKostrevaBlockRun` has nonnegative
`upperBasicVal`. -/
private theorem upperBasicVal_nonneg_of_upperKostrevaBlockRun_eq_solved {n : ℕ} {K : Type*}
    [Ring K] [LinearOrder K] {M : Matrix (Fin n) (Fin n) K} {q : Fin n → K}
    {B B' : Fin n → Bool} {f : ℕ}
    (hrun : upperKostrevaBlockRun M q B f = .solved B') :
    ∀ i : Fin n, 0 ≤ upperBasicVal M q B' i :=
  upperRun_nonneg_of_solved (fun _ => rfl) (fun B f h => by
    rw [upperKostrevaBlockRun] at h; dsimp only at h
    split_ifs at h with hfeas
    · cases h; exact Or.inl ⟨hfeas, rfl⟩
    · exact Or.inr ⟨_, h⟩) hrun

/-- **Soundness of `upperKostrevaBlockRun`:** if `upperKostrevaBlockRun` terminates with
`.solved B'` on a unit upper-triangular matrix `M`, then `(compW B' x, compZ B' x)` at
`x = upperBasicVal M q B'` is a valid `LCPSolution ⟨M, q⟩`. -/
theorem upperKostrevaBlockRun_sound {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    {q : Fin n → K} {B B' : Fin n → Bool} {f : ℕ}
    (hrun : upperKostrevaBlockRun M q B f = .solved B') :
    ∃ s : LCPSolution ⟨M, q⟩,
      s.w = compW B' (upperBasicVal M q B') ∧ s.z = compZ B' (upperBasicVal M q B') :=
  ⟨upperBasicSolution hdiag hupper q B'
    (upperBasicVal_nonneg_of_upperKostrevaBlockRun_eq_solved hrun), rfl, rfl⟩

private def grayCode (N : ℕ) : ℕ :=
  N ^^^ (N >>> 1)

private def invGray (n g : ℕ) : ℕ :=
  (fun acc => g ^^^ (acc >>> 1))^[n] 0

private theorem testBit_grayCode (N k : ℕ) :
    (grayCode N).testBit k = Simplex.KleeMinty.flipped N k := by
  simp only [grayCode, Simplex.KleeMinty.flipped, Nat.testBit_xor, Nat.testBit_shiftRight,
    Nat.add_comm 1 k]

private theorem invGray_lt_two_pow {n g : ℕ} (hg : g < 2 ^ n) (k : ℕ) :
    (fun acc => g ^^^ (acc >>> 1))^[k] 0 < 2 ^ n := by
  induction k with
  | zero => exact Nat.two_pow_pos n
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.xor_lt_two_pow hg (lt_of_le_of_lt (Nat.shiftRight_le _ 1) ih)

private theorem invGray_step_stable {n g : ℕ} (hg : g < 2 ^ n) :
    ∀ k i, n ≤ i + k →
      ((fun acc => g ^^^ (acc >>> 1))^[k + 1] 0).testBit i =
        ((fun acc => g ^^^ (acc >>> 1))^[k] 0).testBit i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [Function.iterate_succ_apply', Function.iterate_zero, id_eq, Nat.zero_shiftRight,
      Nat.xor_zero]
    have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right Nat.two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hg hpow), Nat.zero_testBit]
  | succ k ih =>
    intro i hi
    have hstep1 : ((fun acc => g ^^^ (acc >>> 1))^[k + 1 + 1] 0).testBit i =
        (g.testBit i ^^ ((fun acc => g ^^^ (acc >>> 1))^[k + 1] 0).testBit (i + 1)) := by
      rw [Function.iterate_succ_apply', Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 1 i]
    have hstep0 : ((fun acc => g ^^^ (acc >>> 1))^[k + 1] 0).testBit i =
        (g.testBit i ^^ ((fun acc => g ^^^ (acc >>> 1))^[k] 0).testBit (i + 1)) := by
      rw [Function.iterate_succ_apply', Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 1 i]
    rw [hstep1, hstep0, ih (i + 1) (by omega)]

private theorem grayCode_invGray {n g : ℕ} (hg : g < 2 ^ n) : grayCode (invGray n g) = g := by
  have hfix : g ^^^ (invGray n g >>> 1) = invGray n g := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    have hs := invGray_step_stable hg n i (Nat.le_add_left n i)
    rw [Function.iterate_succ_apply'] at hs
    exact hs
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hi := congrArg (fun m => m.testBit i) hfix
  simp only [grayCode, Nat.testBit_xor] at hi ⊢
  rcases Bool.eq_false_or_eq_true (g.testBit i) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true ((invGray n g >>> 1).testBit i) with h2 | h2 <;>
    rcases Bool.eq_false_or_eq_true ((invGray n g).testBit i) with h3 | h3 <;>
    simp only [h1, h2, h3, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false] at hi ⊢ <;>
    exact absurd hi (by decide)

private def kostrevaNext (n N : ℕ) : ℕ :=
  invGray n (Finset.sum (Finset.univ.filter fun i : Fin n => !N.testBit (i.val + 1))
    fun i => 2 ^ i.val)

private theorem testBit_sum_pow_filter {n : ℕ} (P : Fin n → Bool) (k : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => P i = true), 2 ^ i.val).testBit k =
      if hk : k < n then P ⟨k, hk⟩ else false := by
  rw [← Finset.sum_image (f := fun j => 2 ^ j) (g := Fin.val) Fin.val_injective.injOn]
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.ForMathlib.Nat.testBit_sum_two_pow]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hk
  · exact ⟨fun ⟨i, hi, hval⟩ => by rwa [show (⟨k, hk⟩ : Fin n) = i from Fin.ext hval.symm],
      fun hP => ⟨⟨k, hk⟩, hP, rfl⟩⟩
  · exact ⟨fun ⟨i, _, hval⟩ => absurd (hval ▸ i.isLt) hk, False.elim⟩

private theorem sum_pow_filter_lt {n : ℕ} (P : Fin n → Bool) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => P i = true), 2 ^ i.val) < 2 ^ n := by
  simpa only [Bool.toNat_true, one_mul] using
    Nat.sum_injective_lt_two_pow (Finset.univ.filter fun i : Fin n => P i = true) Fin.val
      Fin.val_injective.injOn (fun _ => true) (fun i _ => i.isLt)

private theorem kostrevaNext_lt (n N : ℕ) : kostrevaNext n N < 2 ^ n :=
  invGray_lt_two_pow (sum_pow_filter_lt _) n

private theorem grayBasis_kostrevaNext {n N : ℕ} :
    grayBasis n (kostrevaNext n N) =
      fun i => if N.testBit i.val = false then !grayBasis n N i else grayBasis n N i := by
  funext i
  rw [grayBasis, ← testBit_grayCode, kostrevaNext, grayCode_invGray (sum_pow_filter_lt _),
    testBit_sum_pow_filter]
  simp only [i.isLt, ↓reduceDIte, grayBasis, Simplex.KleeMinty.flipped]
  rcases Bool.eq_false_or_eq_true (N.testBit i.val) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (N.testBit (i.val + 1)) with h2 | h2 <;>
    simp only [h1, h2, ↓reduceIte, Bool.true_eq_false] <;> rfl

private theorem kostrevaNext_invariant {n k N : ℕ} (hN : N < 2 ^ n) (hk : k < n)
    (htop : ∀ i, n - k ≤ i → i < n → N.testBit i = true)
    (hnext : N.testBit (n - 1 - k) = false) :
    (∀ i, n - (k + 1) ≤ i → i < n → (kostrevaNext n N).testBit i = true) ∧
      (k + 1 < n → (kostrevaNext n N).testBit (n - 1 - (k + 1)) = false) := by
  have hflip : ∀ i : Fin n,
      ((kostrevaNext n N).testBit i.val ^^ (kostrevaNext n N).testBit (i.val + 1)) =
        !N.testBit (i.val + 1) := by
    intro i
    have h := congrFun (grayBasis_kostrevaNext (n := n) (N := N)) i
    simp only [grayBasis, Simplex.KleeMinty.flipped] at h
    rw [h]
    rcases Bool.eq_false_or_eq_true (N.testBit i.val) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (N.testBit (i.val + 1)) with h2 | h2 <;>
      simp only [h1, h2, ↓reduceIte, Bool.true_eq_false] <;> rfl
  have htop' : ∀ d ≤ k, (kostrevaNext n N).testBit (n - 1 - d) = true := by
    intro d hd
    induction d with
    | zero =>
      have hi : n - 1 - 0 < n := by omega
      have hf := hflip ⟨n - 1 - 0, hi⟩
      have hhi1 : n - 1 - 0 + 1 = n := by omega
      rw [hhi1, Nat.testBit_lt_two_pow (kostrevaNext_lt n N), Nat.testBit_lt_two_pow hN] at hf
      simpa only [Bool.xor_false, Bool.not_false] using hf
    | succ d ih =>
      have hi : n - 1 - (d + 1) < n := by omega
      have hf := hflip ⟨n - 1 - (d + 1), hi⟩
      have hsucc : n - 1 - (d + 1) + 1 = n - 1 - d := by omega
      rw [hsucc, ih (by omega), htop (n - 1 - d) (by omega) (by omega)] at hf
      simpa only [Bool.xor_true, Bool.not_true, Bool.not_eq_false'] using hf
  refine ⟨fun i hi1 hi2 => ?_, fun hk1 => ?_⟩
  · have hd : n - 1 - i ≤ k := by omega
    have heq : n - 1 - (n - 1 - i) = i := by omega
    rw [← heq]
    exact htop' (n - 1 - i) hd
  · have hi : n - 1 - (k + 1) < n := by omega
    have hf := hflip ⟨n - 1 - (k + 1), hi⟩
    have hsucc : n - 1 - (k + 1) + 1 = n - 1 - k := by omega
    rw [hsucc, htop' k (le_refl k), hnext] at hf
    simpa only [Bool.xor_true, Bool.not_false, Bool.not_eq_true'] using hf

private theorem eq_two_pow_sub_one_of_testBit_true {n N : ℕ} (hN : N < 2 ^ n)
    (hall : ∀ i < n, N.testBit i = true) : N = 2 ^ n - 1 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · simp only [hi, decide_true, hall i hi]
  · simp only [hi, decide_false]
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hN (Nat.pow_le_pow_right Nat.two_pos (not_lt.mp hi)))

private theorem ne_two_pow_sub_one_of_testBit_false {n N i : ℕ} (hi : i < n)
    (hbit : N.testBit i = false) : N ≠ 2 ^ n - 1 := by
  rintro rfl
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi] at hbit
  exact Bool.false_ne_true.symm hbit

/-- **Kostreva block principal pivoting contrast:** on `murtyLCP α n` (`α > 0`), simultaneous
all-switches block pivoting started from the all-slack basis terminates at `grayBasis n (2 ^ n - 1)`
in **exact** `n` steps (exhausting fuel iff `f < n`). -/
theorem kostrevaBlockRun_exact {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 < α) (n f : ℕ) :
    (f < n → ∃ N < 2 ^ n - 1,
      upperKostrevaBlockRun (murtyUpperMatrix α n) (murtyScaledRhs α n) (fun _ => false) f =
        .outOfFuel (grayBasis n N)) ∧
    (n ≤ f →
      upperKostrevaBlockRun (murtyUpperMatrix α n) (murtyScaledRhs α n) (fun _ => false) f =
        .solved (grayBasis n (2 ^ n - 1))) := by
  have hgen : ∀ (rem k N : ℕ), k ≤ n → N < 2 ^ n →
      (∀ i, n - k ≤ i → i < n → N.testBit i = true) →
      (k < n → N.testBit (n - 1 - k) = false) →
      (k + rem < n → ∃ M < 2 ^ n - 1,
        upperKostrevaBlockRun (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N) rem =
          .outOfFuel (grayBasis n M)) ∧
      (n ≤ k + rem →
        upperKostrevaBlockRun (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N) rem =
          .solved (grayBasis n (2 ^ n - 1))) := by
    intro rem
    induction rem with
    | zero =>
      intro k N hk hN htop hnext
      constructor
      · intro hkn
        have hNne := ne_two_pow_sub_one_of_testBit_false (n := n) (by omega) (hnext hkn)
        have hnot : ¬∀ i : Fin n, 0 ≤ upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
            (grayBasis n N) i := fun h => hNne ((murtyBasicVal_nonneg_iff_top hα hN).mp h)
        exact ⟨N, by omega, by simp only [upperKostrevaBlockRun, ite_eq_right hnot]⟩
      · intro hnk
        have hNtop := eq_two_pow_sub_one_of_testBit_true hN fun i hi => htop i (by omega) hi
        subst hNtop
        have hall := (murtyBasicVal_nonneg_iff_top hα hN).mpr rfl
        simp only [upperKostrevaBlockRun, ite_eq_left hall]
    | succ rem ih =>
      intro k N hk hN htop hnext
      by_cases hkn : k = n
      · have hNtop := eq_two_pow_sub_one_of_testBit_true hN fun i hi => htop i (by omega) hi
        subst hNtop
        have hall := (murtyBasicVal_nonneg_iff_top hα hN).mpr rfl
        exact ⟨fun h => by omega, fun _ => by simp only [upperKostrevaBlockRun, ite_eq_left hall]⟩
      · have hklt : k < n := by omega
        have hbit := hnext hklt
        have hNne := ne_two_pow_sub_one_of_testBit_false (n := n) (by omega) hbit
        have hnot : ¬∀ i : Fin n, 0 ≤ upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
            (grayBasis n N) i := fun h => hNne ((murtyBasicVal_nonneg_iff_top hα hN).mp h)
        have hstep_basis :
            (fun i : Fin n =>
              if upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N) i < 0
              then !grayBasis n N i else grayBasis n N i) =
            grayBasis n (kostrevaNext n N) := by
          rw [grayBasis_kostrevaNext]
          funext i
          by_cases hneg : upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
              (grayBasis n N) i < 0
          · simp only [hneg, (murtyBasicVal_gray_neg_iff hα hN i).mp hneg, ↓reduceIte]
          · have hb : N.testBit i.val ≠ false := fun h =>
              hneg ((murtyBasicVal_gray_neg_iff hα hN i).mpr h)
            rw [ite_eq_right hneg, ite_eq_right hb]
        obtain ⟨htop', hnext'⟩ := kostrevaNext_invariant hN hklt htop hbit
        have hrec := ih (k + 1) (kostrevaNext n N) (by omega) (kostrevaNext_lt n N) htop' hnext'
        rw [upperKostrevaBlockRun]
        dsimp only
        rw [ite_eq_right hnot, hstep_basis]
        exact ⟨fun hlt => hrec.1 (by omega), fun hge => hrec.2 (by omega)⟩
  have h0 : (fun _ : Fin n => false) = grayBasis n 0 := by
    funext i
    simp only [grayBasis, Simplex.KleeMinty.flipped, Nat.zero_testBit, Bool.xor_self]
  rw [h0]
  have hres := hgen f 0 0 (Nat.zero_le n) (Nat.two_pow_pos n) (fun _ hi1 hi2 => by omega)
    (fun _ => Nat.zero_testBit _)
  simpa only [zero_add] using hres

/-! ### 4. Exact Lemke Cone-Interval Theorem and `Dictionary.pivot` Execution -/

/-- Closed-form complementary response to the all-ones covering vector `d = 1` on
`murtyUpperMatrix 2 n` at reflected-Gray basis `grayBasis n N`. -/
private theorem murtyBasicVal_ones_gray {K : Type*} [Field K]
    {n N : ℕ} (hN : N < 2 ^ n) :
    let y : Fin n → K := fun j =>
      -((-Simplex.KleeMinty.bitSign N j.val) * ((2 * (N / 2 ^ (j.val + 1)) + 1 : ℕ) : K))
    compW (grayBasis n N) y - murtyUpperMatrix (2 : K) n *ᵥ compZ (grayBasis n N) y =
      fun _ => (1 : K) := by
  intro y
  funext r
  simp only [Pi.sub_apply, compW, compZ, Matrix.mulVec, dotProduct]
  rw [upper_sum_split (murtyUpperMatrix_diag (2 : K) n)
    (fun _ _ h => murtyUpperMatrix_of_gt (2 : K) n h) (grayBasis n N) y r]
  let U : ℕ → K := fun k =>
    (2 : K) ^ (k - r.val) *
      (if N.testBit k then -((N / 2 ^ k + 1 : ℕ) : K) else ((N / 2 ^ k : ℕ) : K))
  have hdiv_step (k : ℕ) :
      N / 2 ^ k = 2 * (N / 2 ^ (k + 1)) + if N.testBit k then 1 else 0 := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
    have hmod := Nat.div_add_mod (N / 2 ^ k) 2
    rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ k) with h | h <;> simp [h] <;> omega
  have hUstep (j : Fin n) :
      (if r.val < j.val then murtyUpperMatrix (2 : K) n r j *
          (if grayBasis n N j then y j else 0) else 0) =
      if r.val < j.val then U j.val - U (j.val + 1) else 0 := by
    by_cases hrj : r.val < j.val
    · have hpow : (2 : K) ^ (j.val + 1 - r.val) = 2 * (2 : K) ^ (j.val - r.val) := by
        rw [show j.val + 1 - r.val = (j.val - r.val) + 1 by omega, pow_succ']
      have hd := hdiv_step j.val
      simp only [hrj, ↓reduceIte, murtyUpperMatrix_apply, U, y, grayBasis,
        Simplex.KleeMinty.flipped, Simplex.KleeMinty.bitSign]
      rcases Bool.eq_false_or_eq_true (N.testBit j.val) with hbj | hbj <;>
        rcases Bool.eq_false_or_eq_true (N.testBit (j.val + 1)) with hbj1 | hbj1 <;>
        simp only [hbj, hbj1, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hd ⊢ <;>
        rw [hd, hpow] <;>
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] <;> ring
    · simp only [hrj, ↓reduceIte]
  rw [Finset.sum_congr rfl fun j _ => hUstep j, telescope_fin_sum U r]
  have hUn : U n = 0 := by
    simp only [U, Nat.testBit_lt_two_pow hN, Bool.false_eq_true, ↓reduceIte,
      Nat.div_eq_of_lt hN, Nat.cast_zero, mul_zero]
  rw [hUn, sub_zero]
  simp only [U, Nat.add_sub_cancel_left, pow_one]
  have hf := Simplex.KleeMinty.bitSign_succ (K := K) N r.val
  have hhead : (if grayBasis n N r then (0 : K) else y r) -
      (if grayBasis n N r then y r else 0) =
      Simplex.KleeMinty.bitSign N (r.val + 1) * ((2 * (N / 2 ^ (r.val + 1)) + 1 : ℕ) : K) := by
    cases hfl : grayBasis n N r
    · simp only [grayBasis] at hfl
      simp only [hfl, Bool.false_eq_true, ↓reduceIte, sub_zero, y] at hf ⊢
      rw [← hf]
      ring
    · simp only [grayBasis] at hfl
      simp only [hfl, ↓reduceIte, zero_sub, y] at hf ⊢
      rw [← hf]
      ring
  rw [show ∀ a b c : K, a - (b + c) = (a - b) - c from fun _ _ _ => by ring, hhead]
  simp only [Simplex.KleeMinty.bitSign]
  rcases Bool.eq_false_or_eq_true (N.testBit (r.val + 1)) with hb | hb <;>
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] <;> ring

/-- **Exact Lemke cone-interval formula (`lemkeConeVal_eq`):** for `α = 2` and covering vector
`d = 1`, the complementary basic value of `w - M_2 z = q_2 + t • 1` at `grayBasis n N`
(`N < 2 ^ n`) is identically
`(-Simplex.KleeMinty.bitSign N i) * (2 ^ (n - 1 - i) - (2 * (N / 2 ^ (i + 1)) + 1) * t)`. -/
theorem lemkeConeVal_eq {K : Type*} [Field K]
    {n N : ℕ} (hN : N < 2 ^ n) (t : K) (i : Fin n) :
    upperBasicVal (murtyUpperMatrix (2 : K) n) (fun j => murtyScaledRhs (2 : K) n j + t)
      (grayBasis n N) i =
      (-Simplex.KleeMinty.bitSign N i.val) *
        ((2 : K) ^ (n - 1 - i.val) - ((2 * (N / 2 ^ (i.val + 1)) + 1 : ℕ) : K) * t) := by
  let x : Fin n → K := fun j =>
    (-Simplex.KleeMinty.bitSign N j.val) *
      ((2 : K) ^ (n - 1 - j.val) - ((2 * (N / 2 ^ (j.val + 1)) + 1 : ℕ) : K) * t)
  suffices hx : compW (grayBasis n N) x - murtyUpperMatrix (2 : K) n *ᵥ compZ (grayBasis n N) x =
      fun j => murtyScaledRhs (2 : K) n j + t by
    exact (congrFun (eq_upperBasicVal_of_comp_eq (murtyUpperMatrix_diag (2 : K) n)
      (fun _ _ h => murtyUpperMatrix_of_gt (2 : K) n h) hx) i).symm
  have hq_part : compW (grayBasis n N)
        (fun j => (-Simplex.KleeMinty.bitSign N j.val) * (2 : K) ^ (n - 1 - j.val)) -
      murtyUpperMatrix (2 : K) n *ᵥ
        compZ (grayBasis n N)
          (fun j => (-Simplex.KleeMinty.bitSign N j.val) * (2 : K) ^ (n - 1 - j.val)) =
      murtyScaledRhs (2 : K) n := by
    have hfun : (fun j : Fin n =>
          (-Simplex.KleeMinty.bitSign (K := K) N j.val) * (2 : K) ^ (n - 1 - j.val)) =
        upperBasicVal (murtyUpperMatrix (2 : K) n) (murtyScaledRhs (2 : K) n) (grayBasis n N) :=
      funext fun j => (murtyBasicVal_gray (2 : K) hN j).symm
    rw [hfun]
    exact compW_sub_mulVec_compZ_upperBasicVal (murtyUpperMatrix_diag (2 : K) n)
      (fun _ _ h => murtyUpperMatrix_of_gt (2 : K) n h) _ _
  let y : Fin n → K := fun j =>
    -((-Simplex.KleeMinty.bitSign N j.val) * ((2 * (N / 2 ^ (j.val + 1)) + 1 : ℕ) : K))
  have hd_part := murtyBasicVal_ones_gray (K := K) hN
  funext r
  have h1 := congrFun hq_part r
  have h2 := congrFun hd_part r
  simp only [Pi.sub_apply, compW, compZ, Matrix.mulVec, dotProduct] at h1 h2 ⊢
  have hlin (j : Fin n) : x j =
      (-Simplex.KleeMinty.bitSign N j.val) * (2 : K) ^ (n - 1 - j.val) + t * y j := by
    simp only [x, y]; ring
  have hW : (if grayBasis n N r then (0 : K) else x r) =
      (if grayBasis n N r then 0
        else (-Simplex.KleeMinty.bitSign N r.val) * (2 : K) ^ (n - 1 - r.val)) +
      t * (if grayBasis n N r then 0 else y r) := by
    cases grayBasis n N r <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, hlin]
  have hZ : ∑ j : Fin n, murtyUpperMatrix (2 : K) n r j * (if grayBasis n N j then x j else 0) =
      (∑ j : Fin n, murtyUpperMatrix (2 : K) n r j *
        (if grayBasis n N j then
          (-Simplex.KleeMinty.bitSign N j.val) * (2 : K) ^ (n - 1 - j.val) else 0)) +
      t * (∑ j : Fin n, murtyUpperMatrix (2 : K) n r j * (if grayBasis n N j then y j else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases grayBasis n N j <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, hlin]
    ring
  rw [hW, hZ]
  linear_combination h1 + t * h2

private theorem odd_coeff_eq_add_one {N j : ℕ} (hj : N.testBit j = false)
    (hlow : ∀ l < j, N.testBit l = true) :
    2 ^ j * (2 * (N / 2 ^ (j + 1)) + 1) = N + 1 := by
  have hmod : N % 2 ^ (j + 1) = 2 ^ j - 1 := by
    refine Nat.eq_of_testBit_eq fun l => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    rcases lt_trichotomy l j with hlt | rfl | hgt
    · have h1 : l < j + 1 := by omega
      simp only [h1, hlt, decide_true, Bool.true_and, hlow l hlt]
    · simp only [Nat.lt_succ_self, decide_true, Bool.true_and, lt_self_iff_false, decide_false, hj]
    · have hnot : ¬(l < j) := by omega
      by_cases hl : l < j + 1
      · omega
      · simp only [hl, hnot, decide_false, Bool.false_and]
  have hdiv := Nat.div_add_mod N (2 ^ (j + 1))
  rw [hmod, Nat.pow_succ] at hdiv
  have hpos := Nat.one_le_two_pow (n := j)
  have hmul : 2 ^ j * (2 * (N / (2 ^ j * 2)) + 1) = 2 ^ j * 2 * (N / (2 ^ j * 2)) + 2 ^ j := by
    ring
  rw [Nat.pow_succ, hmul]
  omega

private theorem odd_coeff_gt_add_one {N j i : ℕ} (hj : N.testBit j = false)
    (hi : N.testBit i = false) (hji : j < i) :
    N + 1 < 2 ^ i * (2 * (N / 2 ^ (i + 1)) + 1) := by
  have hmod_lt := mod_two_pow_lt_of_testBit_false hi
  have hne : N % 2 ^ (i + 1) ≠ 2 ^ i - 1 := by
    intro heq
    have hb := congrArg (fun m => m.testBit j) heq
    rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, hj,
      Nat.testBit_two_pow_sub_one, decide_eq_true hji] at hb
    exact Bool.false_ne_true hb
  have hdiv := Nat.div_add_mod N (2 ^ (i + 1))
  rw [Nat.pow_succ] at hdiv hmod_lt hne ⊢
  have hpos := Nat.one_le_two_pow (n := i)
  have hmul : 2 ^ i * (2 * (N / (2 ^ i * 2)) + 1) = 2 ^ i * 2 * (N / (2 ^ i * 2)) + 2 ^ i := by
    ring
  rw [hmul]
  omega

private theorem odd_coeff_eq_self {N r : ℕ} (hr : N.testBit r = true)
    (hlow : ∀ l < r, N.testBit l = false) :
    2 ^ r * (2 * (N / 2 ^ (r + 1)) + 1) = N := by
  have hmod : N % 2 ^ (r + 1) = 2 ^ r := by
    refine Nat.eq_of_testBit_eq fun l => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy l r with hlt | rfl | hgt
    · have h1 : l < r + 1 := by omega
      have hne : r ≠ l := ne_of_gt hlt
      simp only [h1, decide_true, Bool.true_and, hne, decide_false, hlow l hlt]
    · simp only [Nat.lt_succ_self, decide_true, Bool.true_and, hr]
    · have hne : r ≠ l := ne_of_lt hgt
      by_cases hl : l < r + 1
      · omega
      · simp only [hl, hne, decide_false, Bool.false_and]
  have hdiv := Nat.div_add_mod N (2 ^ (r + 1))
  rw [hmod, Nat.pow_succ] at hdiv
  have hmul : 2 ^ r * (2 * (N / (2 ^ r * 2)) + 1) = 2 ^ r * 2 * (N / (2 ^ r * 2)) + 2 ^ r := by
    ring
  rw [Nat.pow_succ, hmul]
  exact hdiv

private theorem odd_coeff_lt_self {N r i : ℕ} (hr : N.testBit r = true)
    (hi : N.testBit i = true) (hri : r < i) :
    2 ^ i * (2 * (N / 2 ^ (i + 1)) + 1) < N := by
  have hmod_ge : 2 ^ i + 2 ^ r ≤ N % 2 ^ (i + 1) := by
    have hbit_i : (N % 2 ^ (i + 1)).testBit i = true := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.lt_succ_self i), Bool.true_and, hi]
    have hbit_r : (N % 2 ^ (i + 1)).testBit r = true := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, hr]
    have h1 : 2 ^ i ≤ N % 2 ^ (i + 1) := Nat.ge_two_pow_of_testBit hbit_i
    have h2 : (N % 2 ^ (i + 1) - 2 ^ i).testBit r = true := by
      rw [Nat.testBit_sub_two_pow hbit_i, hbit_r, decide_eq_true (ne_of_lt hri), Bool.and_true]
    have h3 : 2 ^ r ≤ N % 2 ^ (i + 1) - 2 ^ i := Nat.ge_two_pow_of_testBit h2
    omega
  have hdiv := Nat.div_add_mod N (2 ^ (i + 1))
  rw [Nat.pow_succ] at hdiv hmod_ge ⊢
  have hpos := Nat.two_pow_pos r
  have hmul : 2 ^ i * (2 * (N / (2 ^ i * 2)) + 1) = 2 ^ i * 2 * (N / (2 ^ i * 2)) + 2 ^ i := by
    ring
  rw [hmul]
  omega

private theorem exists_lowest_one {N : ℕ} (hN : 0 < N) :
    ∃ r, N.testBit r = true ∧ ∀ l < r, N.testBit l = false := by
  have hex : ∃ r, N.testBit r = true := by
    by_contra h
    push Not at h
    have h0 : N = 0 := Nat.eq_of_testBit_eq fun k => by
      rw [Nat.zero_testBit]
      exact Bool.eq_false_iff.mpr (h k)
    omega
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun l hl =>
    Bool.eq_false_iff.mpr (Nat.find_min hex hl)⟩

/-- **Exact Lemke cone interval:** for `N < 2 ^ n`, the ray `q_2 + t • 1` lies in the
nonnegative complementary cone of `grayBasis n N` iff `(N + 1) * t ≥ 2 ^ (n - 1)` (when
`N < 2 ^ n - 1`) and `N * t ≤ 2 ^ (n - 1)` (when `0 < N`). -/
theorem lemkeCone_nonneg_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n N : ℕ} (hN : N < 2 ^ n) (t : K) :
    (∀ i : Fin n, 0 ≤ upperBasicVal (murtyUpperMatrix (2 : K) n)
      (fun j => murtyScaledRhs (2 : K) n j + t) (grayBasis n N) i) ↔
      (N < 2 ^ n - 1 → (2 : K) ^ (n - 1) / ((N + 1 : ℕ) : K) ≤ t) ∧
      (0 < N → t ≤ (2 : K) ^ (n - 1) / (N : K)) := by
  have hcoord (i : Fin n) :
      0 ≤ upperBasicVal (murtyUpperMatrix (2 : K) n)
        (fun j => murtyScaledRhs (2 : K) n j + t) (grayBasis n N) i ↔
      if N.testBit i.val then
        ((2 ^ i.val * (2 * (N / 2 ^ (i.val + 1)) + 1) : ℕ) : K) * t ≤ (2 : K) ^ (n - 1)
      else
        (2 : K) ^ (n - 1) ≤ ((2 ^ i.val * (2 * (N / 2 ^ (i.val + 1)) + 1) : ℕ) : K) * t := by
    rw [lemkeConeVal_eq hN t i]
    have hpow_pos : (0 : K) < (2 : K) ^ i.val := pow_pos (by norm_num) _
    have hexp : (2 : K) ^ i.val * (2 : K) ^ (n - 1 - i.val) = (2 : K) ^ (n - 1) := by
      rw [← pow_add, show i.val + (n - 1 - i.val) = n - 1 by have := i.isLt; omega]
    simp only [Simplex.KleeMinty.bitSign]
    cases N.testBit i.val with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_nonneg, sub_nonpos]
      rw [← mul_le_mul_iff_right₀ hpow_pos]
      simp only [← mul_assoc, hexp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    | true =>
      simp only [↓reduceIte, neg_neg, one_mul, sub_nonneg]
      rw [← mul_le_mul_iff_right₀ hpow_pos]
      simp only [← mul_assoc, hexp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · intro hall
    refine ⟨fun hNlt => ?_, fun hNpos => ?_⟩
    · obtain ⟨j, hj_lt, hj0, hlow⟩ := Nat.exists_lowest_zero hNlt
      have hj := (hcoord ⟨j, hj_lt⟩).mp (hall ⟨j, hj_lt⟩)
      simp only [hj0, Bool.false_eq_true, ↓reduceIte, odd_coeff_eq_add_one hj0 hlow] at hj
      exact (div_le_iff₀' (Nat.cast_pos.mpr (Nat.succ_pos N))).mpr hj
    · obtain ⟨r, hr1, hlow⟩ := exists_lowest_one hNpos
      have hr_lt : r < n := by
        by_contra hge
        have hpow : 2 ^ n ≤ 2 ^ r := Nat.pow_le_pow_right Nat.two_pos (not_lt.mp hge)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hN hpow)] at hr1
        exact Bool.false_ne_true hr1
      have hr := (hcoord ⟨r, hr_lt⟩).mp (hall ⟨r, hr_lt⟩)
      simp only [hr1, ↓reduceIte, odd_coeff_eq_self hr1 hlow] at hr
      exact (le_div_iff₀' (Nat.cast_pos.mpr hNpos)).mpr hr
  · rintro ⟨hlo, hhi⟩ i
    rw [hcoord i]
    rcases Bool.eq_false_or_eq_true (N.testBit i.val) with hbi | hbi
    · simp only [hbi, ↓reduceIte]
      have hNpos : 0 < N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        subst hN0
        exact Bool.false_ne_true (Nat.zero_testBit i.val ▸ hbi)
      obtain ⟨r, hr1, hlow⟩ := exists_lowest_one hNpos
      have ht_le : (N : K) * t ≤ (2 : K) ^ (n - 1) :=
        (le_div_iff₀' (Nat.cast_pos.mpr hNpos)).mp (hhi hNpos)
      have hle_coeff : 2 ^ i.val * (2 * (N / 2 ^ (i.val + 1)) + 1) ≤ N := by
        rcases eq_or_lt_of_le (show r ≤ i.val by
          by_contra hlt
          exact Bool.false_ne_true.symm (hbi.symm.trans (hlow i.val (not_le.mp hlt)))) with
          rfl | hri
        · exact le_of_eq (odd_coeff_eq_self hr1 hlow)
        · exact le_of_lt (odd_coeff_lt_self hr1 hbi hri)
      by_cases ht0 : 0 ≤ t
      · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_coeff) ht0) ht_le
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (le_of_lt (not_le.mp ht0))) (pow_nonneg (by norm_num) _)
    · simp only [hbi, Bool.false_eq_true, ↓reduceIte]
      have hNlt : N < 2 ^ n - 1 := by
        have hne := ne_two_pow_sub_one_of_testBit_false i.isLt hbi
        omega
      obtain ⟨j, _, hj0, hlow⟩ := Nat.exists_lowest_zero hNlt
      have hpos : (0 : K) < ((N + 1 : ℕ) : K) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have ht_ge : (2 : K) ^ (n - 1) ≤ ((N + 1 : ℕ) : K) * t := (div_le_iff₀' hpos).mp (hlo hNlt)
      have ht_nonneg : 0 ≤ t :=
        le_of_mul_le_mul_left (by linarith [pow_nonneg (by norm_num : (0 : K) ≤ 2) (n - 1)]) hpos
      have hle_coeff : N + 1 ≤ 2 ^ i.val * (2 * (N / 2 ^ (i.val + 1)) + 1) := by
        rcases eq_or_lt_of_le (show j ≤ i.val by
          by_contra hlt
          exact Bool.false_ne_true (hbi.symm.trans (hlow i.val (not_le.mp hlt)))) with
          rfl | hji
        · exact le_of_eq (odd_coeff_eq_add_one hj0 hlow).symm
        · exact le_of_lt (odd_coeff_gt_add_one hj0 hbi hji)
      exact le_trans ht_ge (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_coeff) ht_nonneg)

/-! #### Lemke's algorithm directly on `Simplex.Dictionary` -/

/-- Variable index for `z_i` in Lemke's `2n + 1`-variable dictionary (`0 ≤ idx < n`). -/
@[expose] def lemkeZVar {n : ℕ} (i : Fin n) : Fin (n + n + 1) :=
  ⟨i.val, by omega⟩

/-- Variable index for `w_i` in Lemke's `2n + 1`-variable dictionary (`n ≤ idx < 2n`). -/
@[expose] def lemkeWVar {n : ℕ} (i : Fin n) : Fin (n + n + 1) :=
  ⟨n + i.val, by omega⟩

/-- Variable index for the artificial covering variable `z_0` (`idx = 2n`). -/
@[expose] def lemkeZ0Var (n : ℕ) : Fin (n + n + 1) :=
  ⟨n + n, by omega⟩

private def lemkePairVar {n : ℕ} (i : Fin n) (b : Bool) : Fin (n + n + 1) :=
  if b then lemkeZVar i else lemkeWVar i

/-- Complementary partner of a variable in Lemke's `2n + 1`-variable dictionary (`z_i ↔ w_i`,
fixing `z_0`). -/
@[expose] def lemkeComp {n : ℕ} (v : Fin (n + n + 1)) : Fin (n + n + 1) :=
  if h1 : v.val < n then lemkeWVar ⟨v.val, h1⟩
  else if h2 : v.val < n + n then lemkeZVar ⟨v.val - n, by omega⟩
  else lemkeZ0Var n

private theorem lemkeComp_lemkeZVar {n : ℕ} (i : Fin n) :
    lemkeComp (lemkeZVar i) = lemkeWVar i := by
  simp only [lemkeComp, lemkeZVar, i.isLt, ↓reduceDIte]

private theorem lemkeComp_lemkeWVar {n : ℕ} (i : Fin n) :
    lemkeComp (lemkeWVar i) = lemkeZVar i := by
  have h1 : ¬(n + i.val < n) := by omega
  have h2 : n + i.val < n + n := by omega
  simp only [lemkeComp, lemkeWVar, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem lemkeComp_pairVar {n : ℕ} (i : Fin n) (b : Bool) :
    lemkeComp (lemkePairVar i b) = lemkePairVar i (!b) := by
  cases b
  · simp only [lemkePairVar, Bool.false_eq_true, ↓reduceIte, Bool.not_false, lemkeComp_lemkeWVar]
  · simp only [lemkePairVar, ↓reduceIte, Bool.not_true, Bool.false_eq_true, lemkeComp_lemkeZVar]

private theorem lemkeComp_lemkeZ0Var {n : ℕ} :
    lemkeComp (lemkeZ0Var n) = lemkeZ0Var n := by
  dsimp only [lemkeComp, lemkeZ0Var]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem lemkeComp_involutive {n : ℕ} (v : Fin (n + n + 1)) :
    lemkeComp (lemkeComp v) = v := by
  by_cases h1 : v.val < n
  · have hv : v = lemkeZVar ⟨v.val, h1⟩ := Fin.ext rfl
    rw [hv, lemkeComp_lemkeZVar, lemkeComp_lemkeWVar]
  · by_cases h2 : v.val < n + n
    · have hv : v = lemkeWVar ⟨v.val - n, by omega⟩ := Fin.ext (by dsimp [lemkeWVar]; omega)
      rw [hv, lemkeComp_lemkeWVar, lemkeComp_lemkeZVar]
    · have hv : v = lemkeZ0Var n := by
        have := v.isLt
        exact Fin.ext (by dsimp [lemkeZ0Var]; omega)
      rw [hv, lemkeComp_lemkeZ0Var, lemkeComp_lemkeZ0Var]

/-- Initial Lemke dictionary for `L : LCPInstance n K` and covering vector `d : Fin n → K`:
`w_i = q_i + ∑_j M_{i,j} z_j + d_i z_0` with basis `{w_0, …, w_{n-1}}`. -/
@[expose] def lemkeInitDict {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K) (d : Fin n → K) :
    Simplex.Dictionary (Fin (n + n + 1)) K where
  basis := Finset.univ.image lemkeWVar
  rhs v := if h : n ≤ v.val ∧ v.val < n + n then L.rhs ⟨v.val - n, by omega⟩ else 0
  coeff v u :=
    if hv : n ≤ v.val ∧ v.val < n + n then
      if hu : u.val < n then L.mat ⟨v.val - n, by omega⟩ ⟨u.val, hu⟩
      else if u = lemkeZ0Var n then d ⟨v.val - n, by omega⟩
      else 0
    else 0
  objConst := 0
  objCoeff _ := 0

/-- Outcome of Lemke's complementary pivot algorithm with fuel `f`. -/
inductive LemkeOutcome (n : ℕ) (K : Type*) where
  /-- Terminated with `z_0` nonbasic, yielding a complementary solution. -/
  | solved (dict : Simplex.Dictionary (Fin (n + n + 1)) K)
  /-- Terminated on a secondary ray (no blocking basic variable), or rejected an invalid covering
  vector `d` in `lemkeRun`. -/
  | rayTermination (dict : Simplex.Dictionary (Fin (n + n + 1)) K) (entering : Fin (n + n + 1))
  /-- Fuel exhausted before termination. -/
  | outOfFuel (dict : Simplex.Dictionary (Fin (n + n + 1)) K) (entering : Fin (n + n + 1))

/-- Complementary-pivot loop of Lemke's algorithm with fuel `f`: stops with `.solved D` once
`z_0` leaves the basis, selects the leaving variable via `Simplex.Dictionary.blandLeaving`, and
enters the complementary partner `lemkeComp r` of each leaving variable `r`. -/
@[expose] def lemkeLoop {n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    (D : Simplex.Dictionary (Fin (n + n + 1)) K) (entering : Fin (n + n + 1)) :
    ℕ → LemkeOutcome n K
  | 0 => if lemkeZ0Var n ∉ D.basis then .solved D else .outOfFuel D entering
  | f + 1 =>
    if lemkeZ0Var n ∉ D.basis then .solved D
    else match D.blandLeaving entering with
      | none => .rayTermination D entering
      | some r =>
        let D' := D.pivot r entering
        if r = lemkeZ0Var n then .solved D'
        else lemkeLoop D' (lemkeComp r) f

/-- Lemke's complementary pivot algorithm (Lemke, 1965) started from `lemkeInitDict L d` with
fuel `f`: returns `.solved D0` immediately if `0 ≤ L.rhs`, rejects invalid covering vectors
`d` (unless `∀ i, 0 ≤ d i ∧ (L.rhs i < 0 → 0 < d i)`) via `.rayTermination`, first enters
`z_0` against the smallest-index row minimizing `q_i / d_i` among `d_i > 0`, and then follows
complementary pivots via `lemkeLoop` and `Dictionary.pivot`. -/
@[expose] def lemkeRun {n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    (L : LCPInstance n K) (d : Fin n → K) (f : ℕ) : LemkeOutcome n K :=
  let D0 := lemkeInitDict L d
  if ∀ i : Fin n, 0 ≤ L.rhs i then .solved D0
  else if ¬ ∀ i : Fin n, 0 ≤ d i ∧ (L.rhs i < 0 → 0 < d i) then .rayTermination D0 (lemkeZ0Var n)
  else match f with
    | 0 => .outOfFuel D0 (lemkeZ0Var n)
    | f' + 1 =>
      let posD := Finset.univ.filter fun i : Fin n => 0 < d i
      match Simplex.minOpt
          (posD.filter fun i => ∀ k ∈ posD, L.rhs i / d i ≤ L.rhs k / d k) with
      | none => .rayTermination D0 (lemkeZ0Var n)
      | some r0 => lemkeLoop (D0.pivot (lemkeWVar r0) (lemkeZ0Var n)) (lemkeZVar r0) f'

/-- The Lemke almost-complementary basis at step `k` (`1 ≤ k < 2 ^ n`): consists of the artificial
variable `lemkeZ0Var n` together with the active complementary variable (`lemkeZVar i` when
`KleeMinty.flipped k i = true`, `lemkeWVar i` otherwise) for every coordinate `i` other than the
lowest set bit of `k`. -/
@[expose] def lemkeBasis (n k : ℕ) : Finset (Fin (n + n + 1)) :=
  insert (lemkeZ0Var n)
    ((Finset.univ.filter fun i : Fin n =>
        !(k.testBit i.val && decide (∀ l < i.val, k.testBit l = false))).image
      fun i : Fin n =>
        if Simplex.KleeMinty.flipped k i.val then lemkeZVar i else lemkeWVar i)

private theorem lemkeZVar_ne_lemkeWVar {n : ℕ} (i j : Fin n) : lemkeZVar i ≠ lemkeWVar j := by
  intro h; have := congrArg Fin.val h; simp only [lemkeZVar, lemkeWVar] at this; omega

private theorem lemkeZVar_ne_lemkeZ0Var {n : ℕ} (i : Fin n) : lemkeZVar i ≠ lemkeZ0Var n := by
  intro h; have := congrArg Fin.val h; simp only [lemkeZVar, lemkeZ0Var] at this; omega

private theorem lemkeWVar_ne_lemkeZ0Var {n : ℕ} (i : Fin n) : lemkeWVar i ≠ lemkeZ0Var n := by
  intro h; have := congrArg Fin.val h; simp only [lemkeWVar, lemkeZ0Var] at this; omega

private theorem lemkePairVar_ne_lemkeZ0Var {n : ℕ} (i : Fin n) (b : Bool) :
    lemkePairVar i b ≠ lemkeZ0Var n := by
  cases b
  · exact lemkeWVar_ne_lemkeZ0Var i
  · exact lemkeZVar_ne_lemkeZ0Var i

private theorem lemkePairVar_inj {n : ℕ} {i j : Fin n} {b₁ b₂ : Bool}
    (h : lemkePairVar i b₁ = lemkePairVar j b₂) : i = j ∧ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [lemkePairVar, Bool.false_eq_true, ↓reduceIte] at h
  · have hv := congrArg Fin.val h; simp only [lemkeWVar] at hv; exact ⟨Fin.ext (by omega), rfl⟩
  · exact absurd h.symm (lemkeZVar_ne_lemkeWVar j i)
  · exact absurd h (lemkeZVar_ne_lemkeWVar i j)
  · have hv := congrArg Fin.val h; simp only [lemkeZVar] at hv; exact ⟨Fin.ext hv, rfl⟩

private theorem mem_lemkeBasis_iff {n k : ℕ} {r : Fin n}
    (hr1 : k.testBit r.val = true) (hlow : ∀ l < r.val, k.testBit l = false)
    (v : Fin (n + n + 1)) :
    v ∈ lemkeBasis n k ↔
      v = lemkeZ0Var n ∨
        ∃ i : Fin n, i ≠ r ∧ v = lemkePairVar i (Simplex.KleeMinty.flipped k i.val) := by
  have huniq : ∀ i : Fin n,
      (k.testBit i.val && decide (∀ l < i.val, k.testBit l = false)) = true ↔ i = r := by
    intro i
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hi1, hilow⟩
      rcases lt_trichotomy i.val r.val with hlt | heq | hgt
      · exact absurd (hi1.symm.trans (hlow i.val hlt)) Bool.false_ne_true.symm
      · exact Fin.ext heq
      · exact absurd (hr1.symm.trans (hilow r.val hgt)) Bool.false_ne_true.symm
    · rintro rfl; exact ⟨hr1, hlow⟩
  simp only [lemkeBasis, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨i, fun hir => ?_, rfl⟩
      have ht := (huniq i).mpr hir
      rw [ht] at hi
      exact Bool.false_ne_true hi
  · rintro (rfl | ⟨i, hir, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨i, ?_, rfl⟩
      have hf : (k.testBit i.val && decide (∀ l < i.val, k.testBit l = false)) ≠ true :=
        fun ht => hir ((huniq i).mp ht)
      rw [Bool.eq_false_iff.mpr hf]; rfl

private theorem lemkeInitDict_rhs {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K)
    (d : Fin n → K) (i : Fin n) : (lemkeInitDict L d).rhs (lemkeWVar i) = L.rhs i := by
  have h1 : n ≤ (lemkeWVar i).val ∧ (lemkeWVar i).val < n + n := by
    simp only [lemkeWVar]; exact ⟨Nat.le_add_right n i.val, by omega⟩
  change (if h : n ≤ (lemkeWVar i).val ∧ (lemkeWVar i).val < n + n then
    L.rhs ⟨(lemkeWVar i).val - n, by omega⟩ else 0) = L.rhs i
  rw [dite_eq_left h1]
  congr 1; exact Fin.ext (by simp only [lemkeWVar, Nat.add_sub_cancel_left])

private theorem lemkeInitDict_coeff_z0 {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K)
    (d : Fin n → K) (i : Fin n) :
    (lemkeInitDict L d).coeff (lemkeWVar i) (lemkeZ0Var n) = d i := by
  have h1 : n ≤ (lemkeWVar i).val ∧ (lemkeWVar i).val < n + n := by
    simp only [lemkeWVar]; exact ⟨Nat.le_add_right n i.val, by omega⟩
  have h2 : ¬((lemkeZ0Var n).val < n) := by simp only [lemkeZ0Var]; omega
  change (if hv : n ≤ (lemkeWVar i).val ∧ (lemkeWVar i).val < n + n then
    if hu : (lemkeZ0Var n).val < n then L.mat ⟨(lemkeWVar i).val - n, by omega⟩
      ⟨(lemkeZ0Var n).val, hu⟩
    else if lemkeZ0Var n = lemkeZ0Var n then d ⟨(lemkeWVar i).val - n, by omega⟩
    else 0 else 0) = d i
  rw [dite_eq_left h1, dite_eq_right h2, ite_eq_left rfl]
  congr 1; exact Fin.ext (by simp only [lemkeWVar, Nat.add_sub_cancel_left])

private theorem lemkeInitDict_coeff_lemkeZVar {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K)
    (d : Fin n → K) (i j : Fin n) :
    (lemkeInitDict L d).coeff (lemkeWVar i) (lemkeZVar j) = L.mat i j := by
  have h1 : n ≤ (lemkeWVar i).val ∧ (lemkeWVar i).val < n + n := by
    simp only [lemkeWVar]; exact ⟨Nat.le_add_right n i.val, by omega⟩
  have h2 : (lemkeZVar j).val < n := j.isLt
  change (if hv : n ≤ (lemkeWVar i).val ∧ (lemkeWVar i).val < n + n then
    if hu : (lemkeZVar j).val < n then L.mat ⟨(lemkeWVar i).val - n, by omega⟩
      ⟨(lemkeZVar j).val, hu⟩
    else if lemkeZVar j = lemkeZ0Var n then d ⟨(lemkeWVar i).val - n, by omega⟩
    else 0 else 0) = L.mat i j
  rw [dite_eq_left h1, dite_eq_left h2]
  congr 1
  exact Fin.ext (by simp only [lemkeWVar, Nat.add_sub_cancel_left])

private theorem lemkeInitDict_basis_compl {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K)
    (d : Fin n → K) :
    (lemkeInitDict L d).basisᶜ = insert (lemkeZ0Var n) (Finset.univ.image lemkeZVar) := by
  ext v
  simp only [Finset.mem_compl, lemkeInitDict, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · intro hv
    by_cases h1 : v.val < n
    · exact Or.inr ⟨⟨v.val, h1⟩, Fin.ext rfl⟩
    · by_cases h2 : v.val < n + n
      · exfalso; exact hv ⟨⟨v.val - n, by omega⟩, Fin.ext (by simp only [lemkeWVar]; omega)⟩
      · exact Or.inl (Fin.ext (by simp only [lemkeZ0Var]; omega))
  · rintro (rfl | ⟨j, rfl⟩)
    · rintro ⟨j, hj⟩; exact lemkeWVar_ne_lemkeZ0Var j hj
    · rintro ⟨k, hk⟩; exact lemkeZVar_ne_lemkeWVar j k hk.symm

private theorem mem_lemkeInitDict_basis {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K)
    (d : Fin n → K) {v : Fin (n + n + 1)} :
    v ∈ (lemkeInitDict L d).basis ↔ ∃ i : Fin n, v = lemkeWVar i := by
  simp only [lemkeInitDict, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

private theorem lemkeWVar_mem_lemkeInitDict {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K)
    (d : Fin n → K) (i : Fin n) : lemkeWVar i ∈ (lemkeInitDict L d).basis :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

private theorem lemkeZ0Var_notMem_lemkeInitDict {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K)
    (d : Fin n → K) : lemkeZ0Var n ∉ (lemkeInitDict L d).basis :=
  Finset.mem_compl.mp (lemkeInitDict_basis_compl L d ▸ Finset.mem_insert_self _ _)

private theorem lemkeZVar_notMem_lemkeInitDict {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K)
    (d : Fin n → K) (i : Fin n) : lemkeZVar i ∉ (lemkeInitDict L d).basis :=
  Finset.mem_compl.mp (lemkeInitDict_basis_compl L d ▸
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

private theorem lemkeInitDict_row_sum {n : ℕ} {K : Type*} [Field K] (L : LCPInstance n K)
    (d : Fin n → K) (x : Fin (n + n + 1) → K) (i : Fin n) :
    (lemkeInitDict L d).rhs (lemkeWVar i) +
      ∑ j ∈ (lemkeInitDict L d).basisᶜ, (lemkeInitDict L d).coeff (lemkeWVar i) j * x j =
      L.rhs i + (∑ j : Fin n, L.mat i j * x (lemkeZVar j)) + d i * x (lemkeZ0Var n) := by
  rw [lemkeInitDict_rhs, lemkeInitDict_basis_compl, Finset.sum_insert (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j; exact lemkeZVar_ne_lemkeZ0Var j), lemkeInitDict_coeff_z0]
  have hsum_z : ∑ j ∈ Finset.univ.image lemkeZVar,
        (lemkeInitDict L d).coeff (lemkeWVar i) j * x j =
      ∑ j : Fin n, L.mat i j * x (lemkeZVar j) := by
    rw [Finset.sum_image (g := lemkeZVar) (fun _ _ _ _ hab =>
      Fin.ext (by simpa only [lemkeZVar] using congrArg Fin.val hab))]
    exact Finset.sum_congr rfl fun j _ => by rw [lemkeInitDict_coeff_lemkeZVar]
  rw [hsum_z]
  ring

private theorem isSolution_lemkeInitDict_iff {n : ℕ} {K : Type*} [Field K]
    (L : LCPInstance n K) (d : Fin n → K) (x : Fin (n + n + 1) → K) :
    (lemkeInitDict L d).IsSolution x ↔
      ∀ i : Fin n, x (lemkeWVar i) = L.rhs i + (∑ j : Fin n, L.mat i j * x (lemkeZVar j)) +
        d i * x (lemkeZ0Var n) := by
  constructor
  · intro hx i
    have hi_mem : lemkeWVar i ∈ (lemkeInitDict L d).basis :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [← lemkeInitDict_row_sum]
    exact hx (lemkeWVar i) hi_mem
  · intro hx v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rw [lemkeInitDict_row_sum]
    exact hx i

private def lemkeConeVec {K : Type*} [Field K]
    (n N : ℕ) (t : K) : Fin (n + n + 1) → K := fun v =>
  if h1 : v.val < n then
    let i : Fin n := ⟨v.val, h1⟩
    if Simplex.KleeMinty.flipped N i.val then
      (-Simplex.KleeMinty.bitSign N i.val) *
        ((2 : K) ^ (n - 1 - i.val) - ((2 * (N / 2 ^ (i.val + 1)) + 1 : ℕ) : K) * t)
    else 0
  else if h2 : v.val < n + n then
    let i : Fin n := ⟨v.val - n, by omega⟩
    if Simplex.KleeMinty.flipped N i.val then 0
    else (-Simplex.KleeMinty.bitSign N i.val) *
      ((2 : K) ^ (n - 1 - i.val) - ((2 * (N / 2 ^ (i.val + 1)) + 1 : ℕ) : K) * t)
  else t

private theorem lemkeConeVec_lemkeWVar {K : Type*} [Field K]
    (n N : ℕ) (t : K) (i : Fin n) :
    lemkeConeVec n N t (lemkeWVar i) =
      if Simplex.KleeMinty.flipped N i.val then 0
      else (-Simplex.KleeMinty.bitSign N i.val) *
        ((2 : K) ^ (n - 1 - i.val) - ((2 * (N / 2 ^ (i.val + 1)) + 1 : ℕ) : K) * t) := by
  have h1 : ¬(n + i.val < n) := by omega
  have h2 : n + i.val < n + n := by omega
  simp only [lemkeConeVec, lemkeWVar, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem lemkeConeVec_lemkeZVar {K : Type*} [Field K]
    (n N : ℕ) (t : K) (i : Fin n) :
    lemkeConeVec n N t (lemkeZVar i) =
      if Simplex.KleeMinty.flipped N i.val then
        (-Simplex.KleeMinty.bitSign N i.val) *
          ((2 : K) ^ (n - 1 - i.val) - ((2 * (N / 2 ^ (i.val + 1)) + 1 : ℕ) : K) * t)
      else 0 := by
  have h1 : (lemkeZVar i).val < n := i.isLt
  unfold lemkeConeVec
  rw [dite_eq_left h1]
  rfl

private theorem lemkeConeVec_lemkeZ0Var {K : Type*} [Field K]
    (n N : ℕ) (t : K) : lemkeConeVec n N t (lemkeZ0Var n) = t := by
  have h1 : ¬(n + n < n) := by omega
  have h2 : ¬(n + n < n + n) := by omega
  simp only [lemkeConeVec, lemkeZ0Var, h1, h2, ↓reduceDIte]

private theorem lemkeConeVec_isSolution {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n N : ℕ} (hN : N < 2 ^ n) (t : K) :
    (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)).IsSolution (lemkeConeVec n N t) := by
  rw [isSolution_lemkeInitDict_iff]
  intro i
  have hbasic := compW_sub_mulVec_compZ_upperBasicVal (murtyUpperMatrix_diag (2 : K) n)
    (fun _ _ h => murtyUpperMatrix_of_gt (2 : K) n h)
    (fun j => murtyScaledRhs (2 : K) n j + t) (grayBasis n N)
  have hi := congrFun hbasic i
  simp only [Pi.sub_apply, compW, compZ, Matrix.mulVec, dotProduct] at hi
  dsimp only [grayBasis] at hi
  rw [lemkeConeVec_lemkeWVar, lemkeConeVec_lemkeZ0Var]
  have hw_eq : (if Simplex.KleeMinty.flipped N i.val then (0 : K)
      else (-Simplex.KleeMinty.bitSign N i.val) *
        ((2 : K) ^ (n - 1 - i.val) - ((2 * (N / 2 ^ (i.val + 1)) + 1 : ℕ) : K) * t)) =
      if Simplex.KleeMinty.flipped N i.val then 0
      else upperBasicVal (murtyUpperMatrix (2 : K) n)
        (fun j => murtyScaledRhs (2 : K) n j + t) (grayBasis n N) i := by
    rw [lemkeConeVal_eq hN t i]
  have hsum : ∑ j : Fin n, (murtyLCP (2 : K) n).mat i j * lemkeConeVec n N t (lemkeZVar j) =
      ∑ j : Fin n, murtyUpperMatrix (2 : K) n i j *
        (if Simplex.KleeMinty.flipped N j.val then
          upperBasicVal (murtyUpperMatrix (2 : K) n)
            (fun j => murtyScaledRhs (2 : K) n j + t) (grayBasis n N) j else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lemkeConeVec_lemkeZVar, lemkeConeVal_eq hN t j]; rfl
  rw [hw_eq, hsum]
  dsimp only [murtyLCP] at hi ⊢
  change (if Simplex.KleeMinty.flipped N i.val then (0 : K)
      else upperBasicVal (murtyUpperMatrix (2 : K) n)
        (fun j => murtyScaledRhs (2 : K) n j + t) (grayBasis n N) i) -
      (∑ j : Fin n, murtyUpperMatrix (2 : K) n i j *
        (if Simplex.KleeMinty.flipped N j.val then
          upperBasicVal (murtyUpperMatrix (2 : K) n)
            (fun j => murtyScaledRhs (2 : K) n j + t) (grayBasis n N) j else 0)) =
      murtyScaledRhs (2 : K) n i + t at hi
  rw [one_mul]
  linarith

private theorem lemkeConeVec_pairVar_self {K : Type*} [Field K]
    (n N : ℕ) (t : K) (i : Fin n) :
    lemkeConeVec n N t (lemkePairVar i (Simplex.KleeMinty.flipped N i.val)) =
      (-Simplex.KleeMinty.bitSign N i.val) *
        ((2 : K) ^ (n - 1 - i.val) - ((2 * (N / 2 ^ (i.val + 1)) + 1 : ℕ) : K) * t) := by
  cases hf : Simplex.KleeMinty.flipped N i.val
  · simp only [lemkePairVar, Bool.false_eq_true, ↓reduceIte, lemkeConeVec_lemkeWVar, hf]
  · simp only [lemkePairVar, ↓reduceIte, lemkeConeVec_lemkeZVar, hf]

private theorem lemkeConeVec_vanish_off_basis {K : Type*} [Field K] {n k : ℕ} {r : Fin n}
    (hr1 : k.testBit r.val = true) (hlow : ∀ l < r.val, k.testBit l = false)
    (t : K) {v : Fin (n + n + 1)} (hv : v ∉ lemkeBasis n k)
    (hvs : v ≠ lemkePairVar r (Simplex.KleeMinty.flipped k r.val)) :
    lemkeConeVec n k t v = 0 := by
  by_cases h1 : v.val < n
  · have hveq : v = lemkeZVar ⟨v.val, h1⟩ := Fin.ext rfl
    rw [hveq] at hv hvs ⊢
    cases hf : Simplex.KleeMinty.flipped k v.val
    · rw [lemkeConeVec_lemkeZVar, hf]; rfl
    · have hir : (⟨v.val, h1⟩ : Fin n) = r := by
        by_contra hne
        exact hv ((mem_lemkeBasis_iff hr1 hlow _).mpr (Or.inr ⟨⟨v.val, h1⟩, hne, by
          simp only [lemkePairVar, hf, ↓reduceIte]⟩))
      exact absurd (by rw [hir]; simp only [lemkePairVar, ← hir, hf, ↓reduceIte]) hvs
  · by_cases h2 : v.val < n + n
    · have hlt : v.val - n < n := by omega
      have hveq : v = lemkeWVar ⟨v.val - n, hlt⟩ := Fin.ext (by simp only [lemkeWVar]; omega)
      rw [hveq] at hv hvs ⊢
      cases hf : Simplex.KleeMinty.flipped k (v.val - n)
      · have hir : (⟨v.val - n, hlt⟩ : Fin n) = r := by
          by_contra hne
          exact hv ((mem_lemkeBasis_iff hr1 hlow _).mpr (Or.inr ⟨⟨v.val - n, hlt⟩, hne, by
            simp only [lemkePairVar, hf, Bool.false_eq_true, ↓reduceIte]⟩))
        exact absurd (by rw [hir]; simp only [lemkePairVar, ← hir, hf, Bool.false_eq_true,
          ↓reduceIte]) hvs
      · rw [lemkeConeVec_lemkeWVar, hf]; rfl
    · have hveq : v = lemkeZ0Var n := Fin.ext (by simp only [lemkeZ0Var]; omega)
      rw [hveq] at hv
      exact absurd ((mem_lemkeBasis_iff hr1 hlow _).mpr (Or.inl rfl)) hv

private theorem lemkeDict_read_rhs_and_coeff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n k : ℕ} (hkpos : 0 < k) (hklt : k < 2 ^ n)
    {r : Fin n} (hr1 : k.testBit r.val = true) (hlow : ∀ l < r.val, k.testBit l = false)
    {D : Simplex.Dictionary (Fin (n + n + 1)) K}
    (heq : D.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)))
    (hbasis : D.basis = lemkeBasis n k) :
    let s := lemkePairVar r (Simplex.KleeMinty.flipped k r.val)
    let tk : K := (2 : K) ^ (n - 1) / (k : K)
    let δ : K := (2 : K) ^ r.val / (k : K)
    s ∉ D.basis ∧
    D.rhs (lemkeZ0Var n) = tk ∧
    D.coeff (lemkeZ0Var n) s = -δ ∧
    (∀ i : Fin n, i ≠ r →
      D.rhs (lemkePairVar i (Simplex.KleeMinty.flipped k i.val)) =
        lemkeConeVec n k tk (lemkePairVar i (Simplex.KleeMinty.flipped k i.val)) ∧
      D.coeff (lemkePairVar i (Simplex.KleeMinty.flipped k i.val)) s =
        (-Simplex.KleeMinty.bitSign k i.val) * ((2 * (k / 2 ^ (i.val + 1)) + 1 : ℕ) : K) * δ) := by
  intro s tk δ
  have hs_not : s ∉ D.basis := by
    rw [hbasis, mem_lemkeBasis_iff hr1 hlow]
    rintro (h1 | ⟨i, hir, h2⟩)
    · exact lemkePairVar_ne_lemkeZ0Var r _ h1
    · exact hir (lemkePairVar_inj h2).1.symm
  have hline : ∀ t : K, ∀ v ∈ D.basis,
      lemkeConeVec n k t v = D.rhs v + D.coeff v s * lemkeConeVec n k t s := by
    intro t v hv
    have hsol : D.IsSolution (lemkeConeVec n k t) :=
      (heq.isSolution_iff _).mpr (lemkeConeVec_isSolution hklt t)
    have hrow := hsol v hv
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_compl.mpr hs_not)] at hrow
    · exact hrow
    · intro u hu hus
      have hu_not : u ∉ lemkeBasis n k := hbasis ▸ Finset.mem_compl.mp hu
      rw [lemkeConeVec_vanish_off_basis hr1 hlow t hu_not hus, mul_zero]
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hkpos)
  have hpowr_ne : (2 : K) ^ r.val ≠ 0 := pow_ne_zero r.val (by norm_num)
  have hodd_r : ((2 * (k / 2 ^ (r.val + 1)) + 1 : ℕ) : K) = (k : K) / (2 : K) ^ r.val := by
    have hnat := odd_coeff_eq_self hr1 hlow
    have hcast : ((2 ^ r.val * (2 * (k / 2 ^ (r.val + 1)) + 1) : ℕ) : K) = (k : K) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [eq_div_iff hpowr_ne, mul_comm]
    exact hcast
  have hexp : (2 : K) ^ r.val * (2 : K) ^ (n - 1 - r.val) = (2 : K) ^ (n - 1) := by
    rw [← pow_add, show r.val + (n - 1 - r.val) = n - 1 by have := r.isLt; omega]
  have hs_tk : lemkeConeVec n k tk s = 0 := by
    rw [lemkeConeVec_pairVar_self]
    simp only [Simplex.KleeMinty.bitSign, hr1, ↓reduceIte, neg_neg, one_mul, hodd_r, tk]
    field_simp
    linarith
  have hs_t1 : lemkeConeVec n k (tk - δ) s = 1 := by
    rw [lemkeConeVec_pairVar_self]
    simp only [Simplex.KleeMinty.bitSign, hr1, ↓reduceIte, neg_neg, one_mul, hodd_r, tk, δ]
    field_simp
    linarith
  have hz0_mem : lemkeZ0Var n ∈ D.basis := by
    rw [hbasis, mem_lemkeBasis_iff hr1 hlow]; exact Or.inl rfl
  have hz0_rhs : D.rhs (lemkeZ0Var n) = tk := by
    have h := hline tk (lemkeZ0Var n) hz0_mem
    rw [lemkeConeVec_lemkeZ0Var, hs_tk, mul_zero, add_zero] at h
    exact h.symm
  have hz0_coeff : D.coeff (lemkeZ0Var n) s = -δ := by
    have h := hline (tk - δ) (lemkeZ0Var n) hz0_mem
    rw [lemkeConeVec_lemkeZ0Var, hs_t1, mul_one, hz0_rhs] at h
    linarith
  refine ⟨hs_not, hz0_rhs, hz0_coeff, fun i hir => ?_⟩
  set vi := lemkePairVar i (Simplex.KleeMinty.flipped k i.val)
  have hvi_mem : vi ∈ D.basis := by
    rw [hbasis, mem_lemkeBasis_iff hr1 hlow]; exact Or.inr ⟨i, hir, rfl⟩
  have hvi_rhs : D.rhs vi = lemkeConeVec n k tk vi := by
    have h := hline tk vi hvi_mem
    rw [hs_tk, mul_zero, add_zero] at h
    exact h.symm
  have hvi_coeff : D.coeff vi s =
      (-Simplex.KleeMinty.bitSign k i.val) * ((2 * (k / 2 ^ (i.val + 1)) + 1 : ℕ) : K) * δ := by
    have h := hline (tk - δ) vi hvi_mem
    rw [hs_t1, mul_one, hvi_rhs, lemkeConeVec_pairVar_self, lemkeConeVec_pairVar_self] at h
    linarith
  exact ⟨hvi_rhs, hvi_coeff⟩

private theorem lemkeDict_coeff_neg_and_ratio {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n k : ℕ} (hkpos : 0 < k) {r i : Fin n}
    {D : Simplex.Dictionary (Fin (n + n + 1)) K}
    {s : Fin (n + n + 1)}
    (hrhs : D.rhs (lemkePairVar i (Simplex.KleeMinty.flipped k i.val)) =
      lemkeConeVec n k ((2 : K) ^ (n - 1) / (k : K))
        (lemkePairVar i (Simplex.KleeMinty.flipped k i.val)))
    (hcoeff : D.coeff (lemkePairVar i (Simplex.KleeMinty.flipped k i.val)) s =
      (-Simplex.KleeMinty.bitSign k i.val) * ((2 * (k / 2 ^ (i.val + 1)) + 1 : ℕ) : K) *
        ((2 : K) ^ r.val / (k : K))) :
    (D.coeff (lemkePairVar i (Simplex.KleeMinty.flipped k i.val)) s < 0 ↔
      k.testBit i.val = false) ∧
    (k.testBit i.val = false →
      D.ratio s (lemkePairVar i (Simplex.KleeMinty.flipped k i.val)) =
        ((2 : K) ^ (n - 1) / (k : K) - (2 : K) ^ (n - 1) /
          ((2 ^ i.val * (2 * (k / 2 ^ (i.val + 1)) + 1) : ℕ) : K)) /
          ((2 : K) ^ r.val / (k : K))) := by
  have hk_pos : (0 : K) < (k : K) := Nat.cast_pos.mpr hkpos
  have hδ_pos : (0 : K) < (2 : K) ^ r.val / (k : K) := div_pos (pow_pos (by norm_num) _) hk_pos
  have hodd_pos : (0 : K) < ((2 * (k / 2 ^ (i.val + 1)) + 1 : ℕ) : K) :=
    Nat.cast_pos.mpr (Nat.succ_pos _)
  constructor
  · rw [hcoeff]
    simp only [Simplex.KleeMinty.bitSign]
    rcases Bool.eq_false_or_eq_true (k.testBit i.val) with hbi | hbi
    · simp only [hbi, ↓reduceIte, neg_neg, one_mul, Bool.true_eq_false, iff_false, not_lt]
      exact (mul_pos hodd_pos hδ_pos).le
    · simp only [hbi, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_lt_zero, iff_true]
      exact mul_pos hodd_pos hδ_pos
  · intro hi0
    unfold Simplex.Dictionary.ratio
    rw [hrhs, hcoeff, lemkeConeVec_pairVar_self]
    simp only [Simplex.KleeMinty.bitSign, hi0, Bool.false_eq_true, ↓reduceIte, neg_mul, neg_neg]
    have hpowi_ne : (2 : K) ^ i.val ≠ 0 := pow_ne_zero i.val (by norm_num)
    have hexp : (2 : K) ^ i.val * (2 : K) ^ (n - 1 - i.val) = (2 : K) ^ (n - 1) := by
      rw [← pow_add, show i.val + (n - 1 - i.val) = n - 1 by have := i.isLt; omega]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hden_ne : (2 : K) ^ i.val * ((2 * (k / 2 ^ (i.val + 1)) + 1 : ℕ) : K) ≠ 0 :=
      mul_ne_zero hpowi_ne hodd_pos.ne'
    field_simp [hδ_pos.ne', hodd_pos.ne', hpowi_ne, hden_ne]
    rw [← hexp]
    ring

private theorem lemkeDict_feasible_and_step {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n k : ℕ} (hkpos : 0 < k) (hklt : k < 2 ^ n)
    {r : Fin n} (hr1 : k.testBit r.val = true) (hlow : ∀ l < r.val, k.testBit l = false)
    {D : Simplex.Dictionary (Fin (n + n + 1)) K}
    (heq : D.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)))
    (hbasis : D.basis = lemkeBasis n k) :
    let s := lemkePairVar r (Simplex.KleeMinty.flipped k r.val)
    D.Feasible ∧
    (k < 2 ^ n - 1 →
      ∃ j : Fin n, k.testBit j.val = false ∧ (∀ l < j.val, k.testBit l = true) ∧
        let vj := lemkePairVar j (Simplex.KleeMinty.flipped k j.val)
        vj ∈ D.basis ∧ D.coeff vj s < 0 ∧
        (∀ v ∈ D.basis, D.coeff v s < 0 → v ≠ vj → D.ratio s vj < D.ratio s v) ∧
        D.blandLeaving s = some vj) ∧
    (k = 2 ^ n - 1 →
      lemkeZ0Var n ∈ D.basis ∧ D.coeff (lemkeZ0Var n) s < 0 ∧
      (∀ v ∈ D.basis, D.coeff v s < 0 → v = lemkeZ0Var n) ∧
      D.blandLeaving s = some (lemkeZ0Var n)) := by
  intro s
  obtain ⟨_, hz0_rhs, hz0_coeff, hother⟩ :=
    lemkeDict_read_rhs_and_coeff hkpos hklt hr1 hlow heq hbasis
  set tk : K := (2 : K) ^ (n - 1) / (k : K)
  set δ : K := (2 : K) ^ r.val / (k : K)
  have hk_pos : (0 : K) < (k : K) := Nat.cast_pos.mpr hkpos
  have htk_pos : 0 < tk := div_pos (pow_pos (by norm_num) _) hk_pos
  have hδ_pos : 0 < δ := div_pos (pow_pos (by norm_num) _) hk_pos
  have hfeas : D.Feasible := by
    intro v hv
    rw [hbasis, mem_lemkeBasis_iff hr1 hlow] at hv
    rcases hv with rfl | ⟨i, hir, rfl⟩
    · rw [hz0_rhs]
      exact htk_pos.le
    · rw [(hother i hir).1, lemkeConeVec_pairVar_self, ← lemkeConeVal_eq hklt tk i]
      exact (lemkeCone_nonneg_iff hklt tk).mpr
        ⟨fun _ => div_le_div_of_nonneg_left (pow_nonneg (by norm_num) _) hk_pos
          (by norm_cast; omega), fun _ => le_refl _⟩ i
  refine ⟨hfeas, ?_, ?_⟩
  · intro hk_lt_top
    obtain ⟨j, hj_lt, hj0, hjlow⟩ := Nat.exists_lowest_zero hk_lt_top
    set jF : Fin n := ⟨j, hj_lt⟩
    set vj := lemkePairVar jF (Simplex.KleeMinty.flipped k j)
    have hjr : jF ≠ r := fun h => by
      have hb := congrArg (fun x : Fin n => k.testBit x.val) h
      rw [hj0, hr1] at hb
      exact Bool.false_ne_true hb
    have hvj_mem : vj ∈ D.basis := by
      rw [hbasis, mem_lemkeBasis_iff hr1 hlow]
      exact Or.inr ⟨jF, hjr, rfl⟩
    have hcr (i : Fin n) (hir : i ≠ r) :=
      lemkeDict_coeff_neg_and_ratio hkpos (hother i hir).1 (hother i hir).2
    have hvj_neg : D.coeff vj s < 0 := (hcr jF hjr).1.mpr hj0
    have hstrict : ∀ v ∈ D.basis, D.coeff v s < 0 → v ≠ vj → D.ratio s vj < D.ratio s v := by
      intro v hv hcv hne
      rw [hbasis, mem_lemkeBasis_iff hr1 hlow] at hv
      have hrat_vj : D.ratio s vj = (tk - (2 : K) ^ (n - 1) / ((k + 1 : ℕ) : K)) / δ := by
        rw [(hcr jF hjr).2 hj0, odd_coeff_eq_add_one hj0 hjlow]
      rcases hv with rfl | ⟨i, hir, rfl⟩
      · have hrat_z0 : D.ratio s (lemkeZ0Var n) = tk / δ := by
          unfold Simplex.Dictionary.ratio
          rw [hz0_rhs, hz0_coeff, neg_neg]
        rw [hrat_vj, hrat_z0]
        apply div_lt_div_of_pos_right _ hδ_pos
        have hpos : (0 : K) < (2 : K) ^ (n - 1) / ((k + 1 : ℕ) : K) :=
          div_pos (pow_pos (by norm_num) _) (Nat.cast_pos.mpr (Nat.succ_pos k))
        linarith
      · have hi0 := (hcr i hir).1.mp hcv
        have hij : j < i.val := by
          have hneq : i ≠ jF := fun h => hne (by subst h; rfl)
          by_contra hle
          have hilt : i.val < j := by
            have : i.val ≠ j := fun h => hneq (Fin.ext h)
            omega
          exact Bool.false_ne_true (hi0.symm.trans (hjlow i.val hilt))
        rw [hrat_vj, (hcr i hir).2 hi0]
        apply div_lt_div_of_pos_right _ hδ_pos
        have hgtK : ((k + 1 : ℕ) : K) <
            ((2 ^ i.val * (2 * (k / 2 ^ (i.val + 1)) + 1) : ℕ) : K) :=
          Nat.cast_lt.mpr (odd_coeff_gt_add_one hj0 hi0 hij)
        have hdiv := div_lt_div_of_pos_left (pow_pos (by norm_num : (0 : K) < 2) (n - 1))
          (Nat.cast_pos.mpr (Nat.succ_pos k)) hgtK
        linarith
    exact ⟨jF, hj0, hjlow, hvj_mem, hvj_neg, hstrict,
      D.blandLeaving_eq_some_iff.mpr ⟨hvj_mem, hvj_neg,
        fun v hv hcv => if h : v = vj then h ▸ le_rfl else (hstrict v hv hcv h).le,
        fun v hv hcv heq => by
          by_contra hne
          exact lt_irrefl _ (heq ▸ hstrict v hv hcv (ne_of_lt (not_le.mp hne)))⟩⟩
  · intro hk_top
    have hz0_mem : lemkeZ0Var n ∈ D.basis := by
      rw [hbasis, mem_lemkeBasis_iff hr1 hlow]
      exact Or.inl rfl
    have hz0_neg : D.coeff (lemkeZ0Var n) s < 0 := by
      rw [hz0_coeff]
      linarith
    have hunique : ∀ v ∈ D.basis, D.coeff v s < 0 → v = lemkeZ0Var n := by
      intro v hv hcv
      rw [hbasis, mem_lemkeBasis_iff hr1 hlow] at hv
      rcases hv with rfl | ⟨i, hir, rfl⟩
      · rfl
      · exfalso
        have hi0 := (lemkeDict_coeff_neg_and_ratio hkpos (hother i hir).1 (hother i hir).2).1.mp hcv
        rw [hk_top, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt] at hi0
        exact Bool.false_ne_true.symm hi0
    exact ⟨hz0_mem, hz0_neg, hunique,
      D.blandLeaving_eq_some_iff.mpr ⟨hz0_mem, hz0_neg,
        fun v hv hcv => (hunique v hv hcv) ▸ le_rfl,
        fun v hv hcv _ => (hunique v hv hcv) ▸ le_rfl⟩⟩

private theorem testBit_add_one_lowest_one {k j : ℕ} (hj0 : k.testBit j = false)
    (hjlow : ∀ l < j, k.testBit l = true) :
    (k + 1).testBit j = true ∧ ∀ l < j, (k + 1).testBit l = false := by
  refine ⟨?_, fun l hl => ?_⟩
  · rw [Nat.testBit_add_one_of_lowest hj0 hjlow, ite_eq_left (le_refl _), hj0]; rfl
  · rw [Nat.testBit_add_one_of_lowest hj0 hjlow, ite_eq_left (le_of_lt hl), hjlow l hl]; rfl

private theorem lemkeBasis_pivot {n k : ℕ} {r j : Fin n}
    (hr1 : k.testBit r.val = true) (hrlow : ∀ l < r.val, k.testBit l = false)
    (hj0 : k.testBit j.val = false) (hjlow : ∀ l < j.val, k.testBit l = true) :
    insert (lemkePairVar r (Simplex.KleeMinty.flipped k r.val))
      ((lemkeBasis n k).erase (lemkePairVar j (Simplex.KleeMinty.flipped k j.val))) =
    lemkeBasis n (k + 1) := by
  obtain ⟨hj1', hjlow'⟩ := testBit_add_one_lowest_one hj0 hjlow
  have hflip_eq : ∀ i : Fin n, i ≠ j →
      Simplex.KleeMinty.flipped (k + 1) i.val = Simplex.KleeMinty.flipped k i.val := by
    intro i hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rw [← Simplex.AvisChvatal.toggle_of_lowest_zero hj0 hjlow, Simplex.AvisChvatal.flipped_toggle,
      ite_eq_right hne]
  have hrj : r ≠ j := fun h => by
    have hb := congrArg (fun x : Fin n => k.testBit x.val) h
    rw [hr1, hj0] at hb; exact Bool.false_ne_true.symm hb
  ext v
  rw [Finset.mem_insert, Finset.mem_erase, mem_lemkeBasis_iff hr1 hrlow,
    mem_lemkeBasis_iff hj1' hjlow']
  constructor
  · rintro (rfl | ⟨hne, rfl | ⟨i, hir, rfl⟩⟩)
    · exact Or.inr ⟨r, hrj, by rw [hflip_eq r hrj]⟩
    · exact Or.inl rfl
    · have hij : i ≠ j := fun h => hne (by subst h; rfl)
      exact Or.inr ⟨i, hij, by rw [hflip_eq i hij]⟩
  · rintro (rfl | ⟨i, hij, rfl⟩)
    · exact Or.inr ⟨(lemkePairVar_ne_lemkeZ0Var j _).symm, Or.inl rfl⟩
    · rw [hflip_eq i hij]
      by_cases hir : i = r
      · subst hir; exact Or.inl rfl
      · refine Or.inr ⟨fun h => hij (lemkePairVar_inj h).1, Or.inr ⟨i, hir, rfl⟩⟩

/-- Pivoting `z_0` out of an almost-complementary basis `lemkeBasis n k` yields a complementary
feasible basic solution, which by `murtyLCP_unique` coincides with `murtyUniqueSolution`. -/
private theorem lemke_terminal_basicSolution_eq_unique {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n k : ℕ} {r : Fin n}
    (hr1 : k.testBit r.val = true) (hlow : ∀ l < r.val, k.testBit l = false)
    {D : Simplex.Dictionary (Fin (n + n + 1)) K}
    (hbasis : D.basis = lemkeBasis n k)
    (heq' : (D.pivot (lemkeZ0Var n) (lemkePairVar r (Simplex.KleeMinty.flipped k r.val))).Equivalent
      (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)))
    (hfeas' :
      (D.pivot (lemkeZ0Var n) (lemkePairVar r (Simplex.KleeMinty.flipped k r.val))).Feasible)
    (hz0_not : lemkeZ0Var n ∉
      (D.pivot (lemkeZ0Var n) (lemkePairVar r (Simplex.KleeMinty.flipped k r.val))).basis) :
    let D' := D.pivot (lemkeZ0Var n) (lemkePairVar r (Simplex.KleeMinty.flipped k r.val))
    ∀ i : Fin n, D'.basicSolution (lemkeWVar i) =
        (murtyUniqueSolution (K := K) (by norm_num : (0 : K) ≤ 2) n).w i ∧
      D'.basicSolution (lemkeZVar i) =
        (murtyUniqueSolution (K := K) (by norm_num : (0 : K) ≤ 2) n).z i := by
  intro D'
  have hsol0 := (heq'.isSolution_iff _).mp D'.isSolution_basicSolution
  have hnonneg := D'.feasible_iff_nonneg_basicSolution.mp hfeas'
  have hz0_zero : D'.basicSolution (lemkeZ0Var n) = 0 := D'.basicSolution_of_notMem hz0_not
  have hmemD' (v : Fin (n + n + 1)) (hv : v ∈ D'.basis) :
      ∃ j : Fin n, v = lemkePairVar j (Simplex.KleeMinty.flipped k j.val) := by
    rw [Simplex.Dictionary.mem_pivot_basis, hbasis, mem_lemkeBasis_iff hr1 hlow] at hv
    rcases hv with rfl | ⟨rfl | ⟨j, _, rfl⟩, hne⟩
    · exact ⟨r, rfl⟩
    · exact absurd rfl hne
    · exact ⟨j, rfl⟩
  have hcomp (i : Fin n) : D'.basicSolution (lemkeWVar i) * D'.basicSolution (lemkeZVar i) = 0 := by
    by_cases hwi : lemkeWVar i ∈ D'.basis
    · have hzi : lemkeZVar i ∉ D'.basis := fun hzi => by
        obtain ⟨j₁, hj₁⟩ := hmemD' _ hwi
        obtain ⟨j₂, hj₂⟩ := hmemD' _ hzi
        have h1 : lemkePairVar i false = lemkePairVar j₁ (Simplex.KleeMinty.flipped k j₁.val) := hj₁
        have h2 : lemkePairVar i true = lemkePairVar j₂ (Simplex.KleeMinty.flipped k j₂.val) := hj₂
        have ⟨heq1, hb1⟩ := lemkePairVar_inj h1
        have ⟨heq2, hb2⟩ := lemkePairVar_inj h2
        subst heq1
        subst heq2
        exact Bool.false_ne_true (hb1.trans hb2.symm)
      rw [D'.basicSolution_of_notMem hzi, mul_zero]
    · rw [D'.basicSolution_of_notMem hwi, zero_mul]
  let sol : LCPSolution (murtyLCP (2 : K) n) :=
    { w := fun i => D'.basicSolution (lemkeWVar i)
      z := fun i => D'.basicSolution (lemkeZVar i)
      eq_rhs := by
        funext i
        have hi := (isSolution_lemkeInitDict_iff _ _ _).mp hsol0 i
        rw [hz0_zero, mul_zero, add_zero] at hi
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
        linarith
      nonneg_w := fun i => hnonneg (lemkeWVar i)
      nonneg_z := fun i => hnonneg (lemkeZVar i)
      comp := hcomp }
  have huniq_sol := murtyLCP_unique (by norm_num : (0 : K) ≤ 2) n sol
  intro i
  exact ⟨congrFun (congrArg LCPSolution.w huniq_sol) i,
    congrFun (congrArg LCPSolution.z huniq_sol) i⟩

private theorem lemkeLoop_murty_spec {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} :
    ∀ (f k : ℕ), 0 < k → k < 2 ^ n → ∀ (r : Fin n),
      k.testBit r.val = true → (∀ l < r.val, k.testBit l = false) →
      ∀ (D : Simplex.Dictionary (Fin (n + n + 1)) K),
      D.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)) →
      D.basis = lemkeBasis n k →
      (k + f < 2 ^ n →
        ∃ D' s', lemkeLoop D (lemkePairVar r (Simplex.KleeMinty.flipped k r.val)) f =
            .outOfFuel D' s' ∧
          D'.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)) ∧
          D'.Feasible ∧
          D'.basis = lemkeBasis n (k + f) ∧
          D'.rhs (lemkeZ0Var n) = (2 : K) ^ (n - 1) / ((k + f : ℕ) : K)) ∧
      (2 ^ n ≤ k + f →
        ∃ D', lemkeLoop D (lemkePairVar r (Simplex.KleeMinty.flipped k r.val)) f = .solved D' ∧
          D'.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)) ∧
          D'.Feasible ∧
          lemkeZ0Var n ∉ D'.basis ∧
          (∀ i : Fin n, D'.basicSolution (lemkeWVar i) =
            (murtyUniqueSolution (K := K) (by norm_num : (0 : K) ≤ 2) n).w i ∧
            D'.basicSolution (lemkeZVar i) =
            (murtyUniqueSolution (K := K) (by norm_num : (0 : K) ≤ 2) n).z i)) := by
  intro f
  induction f with
  | zero =>
    intro k hkpos hklt r hr1 hlow D heq hbasis
    have hz0 : lemkeZ0Var n ∈ D.basis := by
      rw [hbasis, mem_lemkeBasis_iff hr1 hlow]
      exact Or.inl rfl
    have hread := lemkeDict_read_rhs_and_coeff hkpos hklt hr1 hlow heq hbasis
    have hstep := lemkeDict_feasible_and_step hkpos hklt hr1 hlow heq hbasis
    refine ⟨fun _ => ⟨D, lemkePairVar r (Simplex.KleeMinty.flipped k r.val), ?_, heq, hstep.1,
      by simp only [add_zero, hbasis], by simp only [add_zero, hread.2.1]⟩, fun h => by omega⟩
    simp only [lemkeLoop, hz0, not_true_eq_false, ↓reduceIte]
  | succ f ih =>
    intro k hkpos hklt r hr1 hlow D heq hbasis
    have hz0 : lemkeZ0Var n ∈ D.basis := by
      rw [hbasis, mem_lemkeBasis_iff hr1 hlow]
      exact Or.inl rfl
    have hread := lemkeDict_read_rhs_and_coeff hkpos hklt hr1 hlow heq hbasis
    have hstep := lemkeDict_feasible_and_step hkpos hklt hr1 hlow heq hbasis
    set s := lemkePairVar r (Simplex.KleeMinty.flipped k r.val)
    by_cases htop : k = 2 ^ n - 1
    · obtain ⟨hz0_mem, hz0_neg, hunique, hleave⟩ := hstep.2.2 htop
      refine ⟨fun h => by omega, fun _ => ?_⟩
      set D' := D.pivot (lemkeZ0Var n) s
      have heq' : D'.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)) :=
        (D.equivalent_pivot hz0_mem hread.1 hz0_neg.ne).symm.trans heq
      have hfeas' : D'.Feasible :=
        D.feasible_pivot hstep.1 hz0_mem hread.1 hz0_neg fun v hv hcv => by rw [hunique v hv hcv]
      have hz0_not : lemkeZ0Var n ∉ D'.basis := by
        rw [Simplex.Dictionary.mem_pivot_basis]
        rintro (h1 | ⟨_, h2⟩)
        · exact lemkePairVar_ne_lemkeZ0Var r _ h1.symm
        · exact h2 rfl
      have hloop : lemkeLoop D s (f + 1) = .solved D' := by
        rw [lemkeLoop, ite_eq_right (not_not.mpr hz0), hleave]
        simp only [↓reduceIte]
        rfl
      exact ⟨D', hloop, heq', hfeas', hz0_not,
        lemke_terminal_basicSolution_eq_unique hr1 hlow hbasis heq' hfeas' hz0_not⟩
    · have hk_lt_top : k < 2 ^ n - 1 := by omega
      obtain ⟨j, hj0, hjlow, hvj_mem, hvj_neg, _, hleave⟩ := hstep.2.1 hk_lt_top
      set vj := lemkePairVar j (Simplex.KleeMinty.flipped k j.val)
      set D' := D.pivot vj s
      have hvj_ne_z0 : vj ≠ lemkeZ0Var n := lemkePairVar_ne_lemkeZ0Var j _
      have heq' : D'.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)) :=
        (D.equivalent_pivot hvj_mem hread.1 hvj_neg.ne).symm.trans heq
      have hbasis' : D'.basis = lemkeBasis n (k + 1) := by
        rw [Simplex.Dictionary.pivot_basis, hbasis]
        exact lemkeBasis_pivot hr1 hlow hj0 hjlow
      have hcomp_vj : lemkeComp vj = lemkePairVar j (Simplex.KleeMinty.flipped (k + 1) j.val) := by
        rw [lemkeComp_pairVar]
        congr 1
        rw [← Simplex.AvisChvatal.toggle_of_lowest_zero hj0 hjlow,
          Simplex.AvisChvatal.flipped_toggle, ite_eq_left rfl]
      have hloop : lemkeLoop D s (f + 1) =
          lemkeLoop D' (lemkePairVar j (Simplex.KleeMinty.flipped (k + 1) j.val)) f := by
        rw [lemkeLoop, ite_eq_right (not_not.mpr hz0), hleave]
        simp only [hvj_ne_z0, ↓reduceIte, hcomp_vj]
        rfl
      obtain ⟨hj1', hjlow'⟩ := testBit_add_one_lowest_one hj0 hjlow
      have hrec := ih (k + 1) (Nat.succ_pos k) (by omega) j hj1' hjlow' D' heq' hbasis'
      rw [hloop, show k + (f + 1) = k + 1 + f by omega]
      exact hrec

/-- **Exact Lemke exponential trap (`lemkeRun_murty_exact`):** for every `n ≥ 1` over any linearly
ordered field `K`, Lemke's algorithm (`lemkeRun`, executing `Dictionary.pivot`) on
`(murtyLCP 2 n, 1)` runs out of fuel for every `f < 2 ^ n` (with exact `z_0 = 2 ^ (n - 1) / f` and
almost-complementary basis `lemkeBasis n f` for `1 ≤ f < 2 ^ n`), and terminates at the unique
solution in **exact** `2 ^ n` pivots. -/
theorem lemkeRun_murty_exact {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (f < 2 ^ n →
      ∃ D s, lemkeRun (murtyLCP (2 : K) n) (fun _ => 1) f = .outOfFuel D s ∧
        D.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)) ∧
        (1 ≤ f → D.Feasible ∧ D.basis = lemkeBasis n f ∧
          D.rhs (lemkeZ0Var n) = (2 : K) ^ (n - 1) / (f : K))) ∧
    (2 ^ n ≤ f →
      ∃ D, lemkeRun (murtyLCP (2 : K) n) (fun _ => 1) f = .solved D ∧
        D.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)) ∧
        D.Feasible ∧
        lemkeZ0Var n ∉ D.basis ∧
        (∀ i : Fin n, D.basicSolution (lemkeWVar i) =
          (murtyUniqueSolution (K := K) (by norm_num : (0 : K) ≤ 2) n).w i ∧
          D.basicSolution (lemkeZVar i) =
          (murtyUniqueSolution (K := K) (by norm_num : (0 : K) ≤ 2) n).z i)) := by
  set D0 := lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)
  have hneg0 : ¬∀ i : Fin n, 0 ≤ (murtyLCP (2 : K) n).rhs i := by
    intro hall
    have h0 := hall ⟨0, hn⟩
    simp only [murtyLCP, murtyScaledRhs, Pi.neg_apply, Simplex.avisChvatalObj, Nat.sub_zero,
      neg_nonneg] at h0
    have hpos : (0 : K) < (2 : K) ^ (n - 1) := pow_pos (by norm_num) _
    linarith
  have hd_ok : ∀ i : Fin n, (0 : K) ≤ 1 ∧ ((murtyLCP (2 : K) n).rhs i < 0 → (0 : K) < 1) :=
    fun _ => ⟨zero_le_one, fun _ => zero_lt_one⟩
  cases f with
  | zero =>
    refine ⟨fun _ => ?_, fun h => by have := Nat.two_pow_pos n; omega⟩
    refine ⟨D0, lemkeZ0Var n, ?_, Simplex.Dictionary.Equivalent.refl D0, fun h => by omega⟩
    rw [lemkeRun, ite_eq_right hneg0, ite_eq_right (not_not.mpr hd_ok)]
  | succ f' =>
    have hmin0 :
        Simplex.minOpt ((Finset.univ.filter fun _ : Fin n => (0 : K) < 1).filter fun i =>
          ∀ k ∈ Finset.univ.filter fun _ : Fin n => (0 : K) < 1,
            (murtyLCP (2 : K) n).rhs i / 1 ≤ (murtyLCP (2 : K) n).rhs k / 1) = some ⟨0, hn⟩ := by
      rw [Simplex.minOpt_eq_some_iff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_lt_one⟩,
        fun i _ => ?_⟩, fun i _ => Nat.zero_le i.val⟩
      simp only [div_one, murtyLCP, murtyScaledRhs, Pi.neg_apply, Simplex.avisChvatalObj,
        Nat.sub_zero, neg_le_neg_iff]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hrun_eq : lemkeRun (murtyLCP (2 : K) n) (fun _ => 1) (f' + 1) =
        lemkeLoop (D0.pivot (lemkeWVar ⟨0, hn⟩) (lemkeZ0Var n)) (lemkeZVar ⟨0, hn⟩) f' := by
      rw [lemkeRun, ite_eq_right hneg0, ite_eq_right (not_not.mpr hd_ok)]
      dsimp only
      rw [hmin0]
    set D1 := D0.pivot (lemkeWVar ⟨0, hn⟩) (lemkeZ0Var n)
    have hw0_mem : lemkeWVar ⟨0, hn⟩ ∈ D0.basis :=
      lemkeWVar_mem_lemkeInitDict _ _ ⟨0, hn⟩
    have hz0_not : lemkeZ0Var n ∉ D0.basis := lemkeZ0Var_notMem_lemkeInitDict _ _
    have heq1 : D1.Equivalent D0 :=
      (D0.equivalent_pivot hw0_mem hz0_not
        (by rw [lemkeInitDict_coeff_z0]; exact one_ne_zero)).symm
    have h1_lt : 1 < 2 ^ n := lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right Nat.two_pos hn)
    have h1_bit0 : (1 : ℕ).testBit 0 = true := rfl
    have h1_low : ∀ l < 0, (1 : ℕ).testBit l = false := fun _ hl => absurd hl (Nat.not_lt_zero _)
    have hfl_one : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → Simplex.KleeMinty.flipped 1 i.val = false := by
      intro i hi0
      have hival : 1 ≤ i.val := by
        have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        omega
      have h1a : (1 : ℕ).testBit i.val = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right Nat.two_pos hival))
      have h1b : (1 : ℕ).testBit (i.val + 1) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      simp only [Simplex.KleeMinty.flipped, h1a, h1b, Bool.xor_self]
    have hbasis1 : D1.basis = lemkeBasis n 1 := by
      ext v
      rw [Simplex.Dictionary.mem_pivot_basis, mem_lemkeBasis_iff (r := ⟨0, hn⟩) h1_bit0 h1_low,
        mem_lemkeInitDict_basis]
      constructor
      · rintro (rfl | ⟨⟨i, rfl⟩, hne0⟩)
        · exact Or.inl rfl
        · have hi0 : i ≠ ⟨0, hn⟩ := fun h => hne0 (by subst h; rfl)
          exact Or.inr ⟨i, hi0, by
            simp only [lemkePairVar, hfl_one i hi0, Bool.false_eq_true, ↓reduceIte]⟩
      · rintro (rfl | ⟨i, hi0, rfl⟩)
        · exact Or.inl rfl
        · simp only [lemkePairVar, hfl_one i hi0, Bool.false_eq_true, ↓reduceIte]
          refine Or.inr ⟨⟨i, rfl⟩, fun h => hi0 (Fin.ext (by
            have hv := congrArg Fin.val h; simp only [lemkeWVar] at hv
            exact Nat.add_left_cancel hv))⟩
    have hfl0 : Simplex.KleeMinty.flipped 1 0 = true := rfl
    have hz0_eq : lemkeZVar ⟨0, hn⟩ = lemkePairVar ⟨0, hn⟩ (Simplex.KleeMinty.flipped 1 0) := by
      simp only [lemkePairVar, hfl0, ↓reduceIte]
    rw [hrun_eq, hz0_eq]
    have hspec := lemkeLoop_murty_spec (K := K) f' 1 Nat.one_pos h1_lt ⟨0, hn⟩ h1_bit0 h1_low
      D1 heq1 hbasis1
    rw [Nat.add_comm 1 f'] at hspec
    refine ⟨fun hlt => ?_, fun hge => hspec.2 hge⟩
    obtain ⟨D', s', h1, h2, h3, h4, h5⟩ := hspec.1 hlt
    exact ⟨D', s', h1, h2, fun _ => ⟨h3, h4, h5⟩⟩

/-- Lemke's algorithm on `(murtyLCP 2 n, 1)` (`n ≥ 1`) exhausts fuel `f` if and only if
`f < 2 ^ n`. -/
theorem exists_lemkeRun_murty_eq_outOfFuel_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (∃ D s, lemkeRun (murtyLCP (2 : K) n) (fun _ => 1) f = .outOfFuel D s) ↔ f < 2 ^ n := by
  have h := lemkeRun_murty_exact (K := K) hn f
  constructor
  · rintro ⟨D, s, hrun⟩
    by_contra hge
    obtain ⟨D', hsol, _⟩ := h.2 (not_lt.mp hge)
    rw [hrun] at hsol
    cases hsol
  · intro hlt
    obtain ⟨D, s, hrun, _⟩ := h.1 hlt
    exact ⟨D, s, hrun⟩

private theorem lemkeComp_ne_z0_iff {n : ℕ} {v : Fin (n + n + 1)} :
    lemkeComp v ≠ lemkeZ0Var n ↔ v ≠ lemkeZ0Var n := by
  refine not_congr ⟨fun h => ?_, fun h => h ▸ lemkeComp_lemkeZ0Var⟩
  have hinv := congrArg lemkeComp h
  rwa [lemkeComp_involutive, lemkeComp_lemkeZ0Var] at hinv

private abbrev LemkeCompInv {n : ℕ} {K : Type*}
    (D : Simplex.Dictionary (Fin (n + n + 1)) K) : Prop :=
  ∀ v ∈ D.basis, v ≠ lemkeZ0Var n → lemkeComp v ∉ D.basis

private theorem lemkeComp_ne_self {n : ℕ} {v : Fin (n + n + 1)} (hv : v ≠ lemkeZ0Var n) :
    lemkeComp v ≠ v := by
  intro h
  have hval := congrArg Fin.val h
  dsimp only [lemkeComp, lemkeWVar, lemkeZVar, lemkeZ0Var] at hval
  split_ifs at hval <;>
    exact hv (Fin.ext (by dsimp only [lemkeZ0Var] at hval ⊢; have := v.isLt; omega))

private theorem lemkePivot_comp_inv {n : ℕ} {K : Type*} [Field K]
    {D : Simplex.Dictionary (Fin (n + n + 1)) K} (r : Fin (n + n + 1)) {s : Fin (n + n + 1)}
    (hcomp : LemkeCompInv D) (hcs_not : lemkeComp s ∉ D.basis) :
    LemkeCompInv (D.pivot r s) := by
  intro v hv hvz
  rw [D.mem_pivot_basis] at hv ⊢
  rintro (hcv_s | ⟨hcv_D, -⟩)
  · rcases hv with rfl | ⟨hv_D, -⟩
    · exact lemkeComp_ne_self hvz hcv_s
    · exact hcs_not ((lemkeComp_involutive v ▸ congrArg lemkeComp hcv_s) ▸ hv_D)
  · rcases hv with rfl | ⟨hv_D, -⟩
    · exact hcs_not hcv_D
    · exact hcomp v hv_D hvz hcv_D

private theorem lemkePivot_leaving_inv {n : ℕ} {K : Type*} [Field K]
    {D : Simplex.Dictionary (Fin (n + n + 1)) K} {r s : Fin (n + n + 1)}
    (hcomp : LemkeCompInv D) (hr : r ∈ D.basis) (hrz : r ≠ lemkeZ0Var n)
    (hs_not : s ∉ D.basis) (hcs_not : lemkeComp s ∉ D.basis) :
    lemkeComp r ∉ (D.pivot r s).basis ∧ lemkeComp (lemkeComp r) ∉ (D.pivot r s).basis := by
  refine ⟨?_, ?_⟩
  · rw [D.mem_pivot_basis]
    rintro (heqs | ⟨hmem, -⟩)
    · exact hcs_not ((lemkeComp_involutive r ▸ congrArg lemkeComp heqs) ▸ hr)
    · exact hcomp r hr hrz hmem
  · rw [lemkeComp_involutive, D.mem_pivot_basis]
    exact not_or.mpr ⟨fun h => hs_not (h ▸ hr), fun ⟨_, hne⟩ => hne rfl⟩

private theorem lemkeLoop_sound {n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    ∀ (f : ℕ) {D : Simplex.Dictionary (Fin (n + n + 1)) K} (s : Fin (n + n + 1))
      {D' : Simplex.Dictionary (Fin (n + n + 1)) K},
      D.Feasible → LemkeCompInv D → s ∉ D.basis → s ≠ lemkeZ0Var n → lemkeComp s ∉ D.basis →
      lemkeLoop D s f = .solved D' →
      D'.Equivalent D ∧ D'.Feasible ∧ lemkeZ0Var n ∉ D'.basis ∧ LemkeCompInv D'
  | 0, D, _, _, hfeas, hcomp, _, _, _, hloop => by
    simp only [lemkeLoop] at hloop
    split_ifs at hloop with hz0
    cases hloop
    exact ⟨Simplex.Dictionary.Equivalent.refl D, hfeas, hz0, hcomp⟩
  | f + 1, D, s, D', hfeas, hcomp, hs_not, hs_ne, hcs_not, hloop => by
    simp only [lemkeLoop] at hloop
    by_cases hz0 : lemkeZ0Var n ∉ D.basis
    · simp only [hz0] at hloop
      cases hloop
      exact ⟨Simplex.Dictionary.Equivalent.refl D, hfeas, hz0, hcomp⟩
    · simp only [hz0, ↓reduceIte] at hloop
      cases hbl : D.blandLeaving s with
      | none => simp [hbl] at hloop
      | some r =>
        simp only [hbl] at hloop
        obtain ⟨hr, hneg, hmin, -⟩ := D.blandLeaving_eq_some_iff.mp hbl
        have heq₁ := (D.equivalent_pivot hr hs_not hneg.ne).symm
        have hfeas₁ := D.feasible_pivot hfeas hr hs_not hneg hmin
        have hcomp₁ := lemkePivot_comp_inv r hcomp hcs_not
        split_ifs at hloop with hrz
        · cases hloop
          exact ⟨heq₁, hfeas₁, D.mem_pivot_basis.not.mpr <|
            not_or.mpr ⟨hs_ne.symm, fun ⟨_, hne⟩ => hne hrz.symm⟩, hcomp₁⟩
        · obtain ⟨hs₁_not, hcs₁_not⟩ := lemkePivot_leaving_inv hcomp hr hrz hs_not hcs_not
          obtain ⟨heq', hfeas', hz0', hcomp'⟩ := lemkeLoop_sound f (lemkeComp r) hfeas₁ hcomp₁
            hs₁_not (lemkeComp_ne_z0_iff.mpr hrz) hcs₁_not hloop
          exact ⟨heq'.trans heq₁, hfeas', hz0', hcomp'⟩

private theorem lemkeInitPivot_feas {n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (L : LCPInstance n K) (d : Fin n → K)
    (hd_ok : ∀ i : Fin n, 0 ≤ d i ∧ (L.rhs i < 0 → 0 < d i))
    {r0 : Fin n} (hr0_min : ∀ k ∈ Finset.univ.filter (fun i : Fin n => 0 < d i),
      L.rhs r0 / d r0 ≤ L.rhs k / d k)
    (hr0_div_le : L.rhs r0 / d r0 ≤ 0) :
    ((lemkeInitDict L d).pivot (lemkeWVar r0) (lemkeZ0Var n)).Feasible := by
  intro v hv
  rcases (lemkeInitDict L d).mem_pivot_basis.mp hv with rfl | ⟨hv0, hvn⟩
  · simp only [Simplex.Dictionary.pivot, ↓reduceIte, lemkeInitDict_rhs, lemkeInitDict_coeff_z0,
      neg_div, neg_nonneg]
    exact hr0_div_le
  · obtain ⟨i, rfl⟩ := (mem_lemkeInitDict_basis L d).mp hv0
    simp only [Simplex.Dictionary.pivot, lemkeWVar_ne_lemkeZ0Var i, eq_true (And.intro hv0 hvn),
      ↓reduceIte, lemkeInitDict_rhs, lemkeInitDict_coeff_z0]
    rcases eq_or_lt_of_le (hd_ok i).1 with hdi0 | hdi_pos
    · rw [← hdi0, zero_mul, zero_div, sub_zero]
      exact not_lt.mp fun hlt => ((hd_ok i).2 hlt).ne hdi0
    · have hmul := mul_le_mul_of_nonneg_left
        (hr0_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi_pos⟩)) hdi_pos.le
      rwa [mul_div_cancel₀ _ hdi_pos.ne', ← mul_div_assoc, ← sub_nonneg] at hmul

/-- **Soundness of `lemkeRun`:** whenever `lemkeRun L d f` returns `.solved D`, `D.basicSolution`
restricts to a valid complementary solution of `L`. -/
theorem lemkeRun_sound {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {L : LCPInstance n K} {d : Fin n → K} {f : ℕ} {D : Simplex.Dictionary (Fin (n + n + 1)) K}
    (hrun : lemkeRun L d f = .solved D) :
    ∃ s : LCPSolution L,
      (∀ i : Fin n, s.w i = D.basicSolution (lemkeWVar i)) ∧
      (∀ i : Fin n, s.z i = D.basicSolution (lemkeZVar i)) := by
  set D0 := lemkeInitDict L d
  have hz0_not := lemkeZ0Var_notMem_lemkeInitDict L d
  have hcz0_not : lemkeComp (lemkeZ0Var n) ∉ D0.basis := lemkeComp_lemkeZ0Var.substr hz0_not
  have hcomp0 : LemkeCompInv D0 := fun v hv _ => by
    obtain ⟨i, rfl⟩ := (mem_lemkeInitDict_basis L d).mp hv
    exact lemkeComp_lemkeWVar i ▸ lemkeZVar_notMem_lemkeInitDict L d i
  have hterm : D.Equivalent D0 ∧ D.Feasible ∧ lemkeZ0Var n ∉ D.basis ∧ LemkeCompInv D := by
    simp only [lemkeRun] at hrun
    split_ifs at hrun with hposL hd_ok
    · cases hrun
      refine ⟨Simplex.Dictionary.Equivalent.refl D0, fun v hv => ?_, hz0_not, hcomp0⟩
      obtain ⟨i, rfl⟩ := (mem_lemkeInitDict_basis L d).mp hv
      exact (lemkeInitDict_rhs L d i).symm ▸ hposL i
    · rcases f with _ | f'
      · cases hrun
      · set posD := Finset.univ.filter fun i : Fin n => 0 < d i
        cases hmin : Simplex.minOpt
            (posD.filter fun i => ∀ k ∈ posD, L.rhs i / d i ≤ L.rhs k / d k) with
        | none => simp [hmin] at hrun
        | some r0 =>
          simp only [hmin] at hrun
          obtain ⟨hr0_posD, hr0_min⟩ :=
            Finset.mem_filter.mp (Simplex.minOpt_eq_some_iff.mp hmin).1
          obtain ⟨i₀, hi₀_neg⟩ := by simpa only [not_forall, not_le] using hposL
          have hi₀_d := (hd_ok i₀).2 hi₀_neg
          have hr0_div_le : L.rhs r0 / d r0 ≤ 0 := (hr0_min i₀
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_d⟩)).trans
              (div_nonpos_of_nonpos_of_nonneg hi₀_neg.le hi₀_d.le)
          have heq1 := (D0.equivalent_pivot (lemkeWVar_mem_lemkeInitDict L d r0) hz0_not
            (lemkeInitDict_coeff_z0 L d r0 ▸ (Finset.mem_filter.mp hr0_posD).2.ne')).symm
          obtain ⟨hzr0_not, hw0_not⟩ := lemkePivot_leaving_inv hcomp0
            (lemkeWVar_mem_lemkeInitDict L d r0) (lemkeWVar_ne_lemkeZ0Var r0) hz0_not hcz0_not
          obtain ⟨heq2, hfeas', hz0', hcomp'⟩ := lemkeLoop_sound f' (lemkeComp (lemkeWVar r0))
            (lemkeInitPivot_feas L d hd_ok hr0_min hr0_div_le)
            (lemkePivot_comp_inv (lemkeWVar r0) hcomp0 hcz0_not) hzr0_not
            (lemkeComp_ne_z0_iff.mpr (lemkeWVar_ne_lemkeZ0Var r0)) hw0_not
            (by rwa [lemkeComp_lemkeWVar])
          exact ⟨heq2.trans heq1, hfeas', hz0', hcomp'⟩
  obtain ⟨heq', hfeas', hz0_not, hcomp'⟩ := hterm
  have hnonneg := D.feasible_iff_nonneg_basicSolution.mp hfeas'
  refine ⟨{
    w := fun i => D.basicSolution (lemkeWVar i)
    z := fun i => D.basicSolution (lemkeZVar i)
    eq_rhs := funext fun i => by
      have hi := (isSolution_lemkeInitDict_iff _ _ _).mp
        ((heq'.isSolution_iff _).mp D.isSolution_basicSolution) i
      rw [D.basicSolution_of_notMem hz0_not, mul_zero, add_zero] at hi
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, hi, add_sub_cancel_right]
    nonneg_w := fun i => hnonneg (lemkeWVar i)
    nonneg_z := fun i => hnonneg (lemkeZVar i)
    comp := fun i => by
      by_cases hwi : lemkeWVar i ∈ D.basis
      · rw [D.basicSolution_of_notMem (i := lemkeZVar i)
          (lemkeComp_lemkeWVar i ▸ hcomp' _ hwi (lemkeWVar_ne_lemkeZ0Var i)), mul_zero]
      · rw [D.basicSolution_of_notMem hwi, zero_mul] }, fun _ => rfl, fun _ => rfl⟩

end Cslib.Algorithms.Lean.LCP
