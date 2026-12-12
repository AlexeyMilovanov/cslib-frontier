/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.Combinatorics.KovariSosTuran
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Hadamard
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.TotallyRegular
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Families
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spiky-Noise Matrix Rigidity and Approximate Depth-Two Linear Circuit Lower Bounds

This module formalizes `(r, s, θ)` approximate ("spiky-noise") matrix rigidity over `ℝ` and `ℂ`
(`[RCLike K]`), where a low-rank matrix `L` of rank at most `r` may approximate `A` within entrywise
tolerance `θ ≥ 0` everywhere outside at most `s` arbitrary ("spiky") outlier entries, and derives
unbounded-weight approximate depth-`2` linear circuit wire lower bounds.

## Main definitions

* `Matrix.spikyApproxErrorCount A L θ`: number of entries `(i, j)` with `θ < ‖A i j - L i j‖`.
* `Matrix.spikyApproxRigidity A r θ`: minimum `spikyApproxErrorCount A L θ` over `L.rank ≤ r`.
* `Matrix.cauchyAddOne K N`: the `N × N` Hilbert–Cauchy matrix `(i, j) ↦ 1 / (i + j + 1)`.
* `Matrix.cauchyNoiseMargin N r`: explicit singular-perturbation tolerance margin for `(r + 1) ×
  (r + 1)` submatrices of the `N × N` Hilbert–Cauchy matrix `Matrix.cauchyAddOne K N`.

## Main results

* `Matrix.spikyApproxRigidity_le`, `Matrix.exists_spikyApproxRigidity_eq`: upper-bound and
  `sInf`-attainment interface for `Matrix.spikyApproxRigidity`.
* `Matrix.unitaryFlat_spikeFree_rect_bound`: orthogonal-projection energy bound
  `|U| |W| (1 - θ²) ≤ r N` on any `θ`-clean rectangle `U × W` of a flat scaled-unitary matrix.
* `Matrix.unitaryFlat_spikyApproxRigidity_ge`: row-averaging `(r, s, θ)`-rigidity lower bound
  `N² (1 - θ²) / (4 (r + 1 - θ²))` and exact `r = 0` value `N²`.
* `Matrix.unitaryFlat_spikyApproxRigidity_kovariSosTuran`: Kővári–Sós–Turán polynomial trade-off
  between `spikyApproxRigidity H r θ` and target rank `r`.
* `Matrix.cauchyAddOne_spikyApproxRigidity_ge`: perturbed Cauchy determinant + Hadamard
  inequality lower bounds `(N - r) (N / (r + 1))` and `(N² / (8 r)) log₂ (N / r)` on
  `Matrix.cauchyAddOne K N` below `cauchyNoiseMargin N r`.
* `Matrix.approx_depthTwo_factor_wires_ge_of_spikyApproxRigidity`,
  `Matrix.approx_depthTwo_skip_wires_ge_of_spikyApproxRigidity`,
  `Matrix.unitaryFlat_approx_depthTwo_wires_ge`: Abel-summation lower bounds on `diffCount` wire
  size for unbounded-weight `θ`-approximate depth-`2` factorizations `A * B` and `A * B + S`,
  giving `(1 / 2) √(1 - θ²) N log ⌊(1 - θ²) N / (8 max 1 (log N))⌋₊` on flat unitary matrices.

## References

* [A. A. Razborov, *On Rigid Matrices*][Razborov1989Rigid]
* P. Pudlák and Z. Vavřín, *Computation of rigidity of order n²/r for one simple matrix*,
  Comment. Math. Univ. Carolin. 32(2):213–218 (1991); see also
  [P. Pudlák, *Communication in Bounded Depth Circuits*][Pudlak1994]
* B. S. Kashin and A. A. Razborov, *Improved lower bounds on the rigidity of Hadamard matrices*
  (1998)
* N. Alon, R. Panigrahy, and S. Yekhanin, *Deterministic approximation algorithms for the nearest
  codeword problem* (2009)
* H. Wunderlich, *On a theorem of Razborov* (2012)
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009]
* [R. de Wolf, *Lower Bounds on Matrix Rigidity via a Quantum Argument*][deWolf2006]
* [J. Friedman, *A note on matrix rigidity*][Friedman1993];
  [M. A. Shokrollahi, D. A. Spielman, and V. Stemann, *A remark on matrix
  rigidity*][ShokrollahiSpielmanStemann1997];
  [B. Bollobás, *Modern Graph Theory*][Bollobas1998];
  [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977];
  transitive rank infrastructure from `CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean`
  ([Schlesinger2026Algebraic], unrefereed formalization archive).
-/

public section

open Finset
open scoped BigOperators

namespace Matrix

open scoped Classical in
/-- Number of outlier ("spike") entries `(i, j)` where `L` fails to approximate `A` within `θ`. -/
@[expose] noncomputable def spikyApproxErrorCount {K m n : Type*} [RCLike K]
    [Fintype m] [Fintype n] (A L : Matrix m n K) (θ : ℝ) : ℕ :=
  #(univ.filter fun p : m × n => θ < ‖A p.1 p.2 - L p.1 p.2‖)

/-- Approximate `(r, θ)`-rigidity: the minimum number of outlier entries with error strictly above
`θ` over all matrices `L` of rank at most `r`. -/
@[expose] noncomputable def spikyApproxRigidity {K m n : Type*} [RCLike K]
    [Fintype m] [Fintype n] (A : Matrix m n K) (r : ℕ) (θ : ℝ) : ℕ :=
  sInf {s : ℕ | ∃ L : Matrix m n K, L.rank ≤ r ∧ spikyApproxErrorCount A L θ ≤ s}

/-- The `N × N` Hilbert–Cauchy matrix `(i, j) ↦ 1 / ((i : K) + (j : K) + 1)`. -/
@[expose] def cauchyAddOne (K : Type*) [Field K] (N : ℕ) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j => 1 / ((i.val : K) + (j.val : K) + 1)

/-- Entrywise formula for `Matrix.cauchyAddOne`. -/
@[simp] theorem cauchyAddOne_apply {K : Type*} [Field K] {N : ℕ} (i j : Fin N) :
    cauchyAddOne K N i j = 1 / ((i.val : K) + (j.val : K) + 1) :=
  rfl

/-- Explicit singular-perturbation entrywise tolerance margin below which every `(r + 1) × (r + 1)`
submatrix of `cauchyAddOne K N` stays nonsingular. -/
@[expose] noncomputable def cauchyNoiseMargin (N r : ℕ) : ℝ :=
  ((∏ k ∈ range r, ((k + 1).factorial : ℝ)) ^ 2) /
    (((r + 1 : ℕ) : ℝ) ^ (r + 1) * ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2))

/-! ### Section 1: Attainment, orthogonal projection, and unitary-flat `(r, s, θ)`-rigidity -/

/-- Any matrix `L` of rank at most `r` upper-bounds `spikyApproxRigidity A r θ` by
`spikyApproxErrorCount A L θ`. -/
theorem spikyApproxRigidity_le {K m n : Type*} [RCLike K] [Fintype m] [Fintype n]
    {A L : Matrix m n K} {r : ℕ} {θ : ℝ} (hL : L.rank ≤ r) :
    spikyApproxRigidity A r θ ≤ spikyApproxErrorCount A L θ :=
  Nat.sInf_le ⟨L, hL, le_rfl⟩

/-- Attainment of `spikyApproxRigidity A r θ` by a matrix `L` of rank at most `r`. -/
theorem exists_spikyApproxRigidity_eq {K m n : Type*} [RCLike K]
    [Fintype m] [Fintype n] (A : Matrix m n K) (r : ℕ) (θ : ℝ) :
    ∃ L : Matrix m n K, L.rank ≤ r ∧ spikyApproxErrorCount A L θ = spikyApproxRigidity A r θ := by
  have hne : {s : ℕ | ∃ L : Matrix m n K, L.rank ≤ r ∧ spikyApproxErrorCount A L θ ≤ s}.Nonempty :=
    ⟨spikyApproxErrorCount A 0 θ, 0, by simp only [rank_zero, zero_le], le_rfl⟩
  obtain ⟨L, hL, hle⟩ := Nat.sInf_mem hne
  exact ⟨L, hL, le_antisymm hle (spikyApproxRigidity_le hL)⟩

private theorem spikyApproxErrorCount_eq_sum_rows {K m n : Type*} [RCLike K]
    [Fintype m] [Fintype n] (A L : Matrix m n K) (θ : ℝ) :
    spikyApproxErrorCount A L θ =
      open scoped Classical in ∑ i : m, #(univ.filter fun j : n => θ < ‖A i j - L i j‖) := by
  classical
  change #(univ.filter fun p : m × n => θ < ‖A p.1 p.2 - L p.1 p.2‖) = _
  rw [card_filter, Fintype.sum_prod_type]
  simp only [card_filter]

/-- Fin-indexed lightest-subset averaging lemma; parallels private `exists_card_eq_and_mul_sum_le`
in `CslibFrontier/Foundations/LinearAlgebra/Matrix/Rigidity/Hadamard.lean` (unexported). -/
private theorem exists_fin_subset_card_and_mul_sum_le {N a : ℕ} (c : Fin N → ℕ) (ha : a ≤ N) :
    ∃ U : Finset (Fin N), U.card = a ∧ N * ∑ i ∈ U, c i ≤ a * ∑ i : Fin N, c i := by
  let σ : Equiv.Perm (Fin N) := Tuple.sort c
  have hmono : Monotone (c ∘ σ) := Tuple.monotone_sort c
  let S : Finset (Fin N) := univ.filter fun k : Fin N => k.val < a
  let Sc : Finset (Fin N) := univ.filter fun k : Fin N => ¬k.val < a
  have hS_card : S.card = a := Fin.card_filter_val_lt.trans (min_eq_right ha)
  have hSc_card : Sc.card = N - a := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun k => k.val < a
    rw [card_univ, Fintype.card_fin] at h
    change S.card + Sc.card = N at h
    omega
  let g : Fin N → ℕ := fun k => c (σ k)
  have hcross : (N - a) * ∑ x ∈ S, g x ≤ a * ∑ y ∈ Sc, g y := by
    rw [← hSc_card, ← hS_card]
    calc Sc.card * ∑ x ∈ S, g x = ∑ x ∈ S, ∑ _y ∈ Sc, g x := by
          simp only [sum_const, smul_eq_mul, mul_sum]
      _ ≤ ∑ x ∈ S, ∑ y ∈ Sc, g y := sum_le_sum fun x hx => sum_le_sum fun y hy =>
          hmono (Fin.mk_le_mk.mpr ((mem_filter.mp hx).2.le.trans (not_lt.mp (mem_filter.mp hy).2)))
      _ = S.card * ∑ y ∈ Sc, g y := by
          rw [sum_comm]; simp only [sum_const, smul_eq_mul, mul_sum]
  have htot : ∑ i : Fin N, c i = ∑ x ∈ S, g x + ∑ y ∈ Sc, g y := by
    rw [sum_filter_add_sum_filter_not]
    exact (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
  refine ⟨S.map σ.toEmbedding, by rw [card_map, hS_card], ?_⟩
  rw [sum_map, htot]
  change N * ∑ x ∈ S, g x ≤ a * (∑ x ∈ S, g x + ∑ y ∈ Sc, g y)
  calc N * ∑ x ∈ S, g x = a * ∑ x ∈ S, g x + (N - a) * ∑ x ∈ S, g x := by
        rw [← add_mul, Nat.add_sub_of_le ha]
    _ ≤ a * (∑ x ∈ S, g x + ∑ y ∈ Sc, g y) := by
        rw [mul_add]; exact Nat.add_le_add_left hcross _

private theorem sum_norm_mulVec_sq_of_conjTranspose_mul {K : Type*} [RCLike K] {N : ℕ}
    {H : Matrix (Fin N) (Fin N) K} (hunit : H.conjTranspose * H = (N : K) • 1)
    (w : Fin N → K) :
    ∑ i : Fin N, ‖(H *ᵥ w) i‖ ^ 2 = (N : ℝ) * ∑ j : Fin N, ‖w j‖ ^ 2 := by
  rw [sum_norm_sq_mulVec_eq_re_dotProduct, hunit, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, ← RCLike.ofReal_natCast N, RCLike.re_ofReal_mul, re_star_dotProduct_self]

/-- Orthogonal-projection Frobenius energy bound on any `θ`-clean rectangle `U × W` of a flat
scaled-unitary matrix `H`. -/
theorem unitaryFlat_spikeFree_rect_bound {K : Type*} [RCLike K] {N r : ℕ} {θ : ℝ}
    {H L : Matrix (Fin N) (Fin N) K} (hunit : H.conjTranspose * H = (N : K) • 1)
    (hflat : ∀ i j, ‖H i j‖ = 1) (hrk : L.rank ≤ r) (U W : Finset (Fin N))
    (hclean : ∀ i ∈ U, ∀ j ∈ W, ‖H i j - L i j‖ ≤ θ) :
    (U.card : ℝ) * (W.card : ℝ) * (1 - θ ^ 2) ≤ (r : ℝ) * (N : ℝ) := by
  let E := EuclideanSpace K W
  let ML : Matrix U W K := L.submatrix Subtype.val Subtype.val
  let rH : U → E := fun i => WithLp.toLp 2 (fun j : W => H i.val j.val)
  let rL : U → E := fun i => WithLp.toLp 2 (fun j : W => L i.val j.val)
  let V₀ : Submodule K E := Submodule.span K (Set.range rL)
  have hrL_eq : Set.range rL = (EuclideanSpace.equiv W K).symm '' Set.range ML.row := by
    ext x
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    rfl
  have hV₀_eq : V₀ = (Submodule.span K (Set.range ML.row)).map
      (EuclideanSpace.equiv W K).symm.toLinearMap := by
    dsimp only [V₀]
    rw [hrL_eq, LinearMap.map_span]
    rfl
  have hdim_V₀ : Module.finrank K V₀ ≤ r := by
    rw [hV₀_eq, LinearEquiv.finrank_map_eq, ML.finrank_span_range_row]
    exact (rank_submatrix_le L Subtype.val Subtype.val).trans hrk
  have hrH_norm (i : U) : ‖rH i‖ ^ 2 = (W.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [rH, hflat, one_pow, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  have herr_le (i : U) : ‖rH i - V₀.starProjection (rH i)‖ ^ 2 ≤ (W.card : ℝ) * θ ^ 2 := by
    have hmem : V₀.starProjection (rH i) - rL i ∈ V₀ :=
      V₀.sub_mem (V₀.starProjection_apply_mem (rH i)) (Submodule.subset_span ⟨i, rfl⟩)
    have horth : inner K (rH i - V₀.starProjection (rH i)) (V₀.starProjection (rH i) - rL i) = 0 :=
      V₀.starProjection_inner_eq_zero (rH i) _ hmem
    have hadd : (rH i - V₀.starProjection (rH i)) + (V₀.starProjection (rH i) - rL i) =
        rH i - rL i := sub_add_sub_cancel _ _ _
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hadd] at hp
    have hsq : ‖rH i - V₀.starProjection (rH i)‖ ^ 2 ≤ ‖rH i - rL i‖ ^ 2 := by
      simp only [sq]
      linarith [mul_self_nonneg ‖V₀.starProjection (rH i) - rL i‖]
    refine hsq.trans ?_
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : W, ‖(rH i - rL i).ofLp j‖ ^ 2
        ≤ ∑ _j : W, θ ^ 2 := sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hclean i.val i.property j.val j.property) 2
      _ = (W.card : ℝ) * θ ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hpyth (i : U) :
      ‖rH i‖ ^ 2 = ‖rH i - V₀.starProjection (rH i)‖ ^ 2 + ‖V₀.starProjection (rH i)‖ ^ 2 := by
    have horth : inner K (rH i - V₀.starProjection (rH i)) (V₀.starProjection (rH i)) = 0 :=
      V₀.starProjection_inner_eq_zero (rH i) _ (V₀.starProjection_apply_mem (rH i))
    have hadd : rH i - V₀.starProjection (rH i) + V₀.starProjection (rH i) = rH i :=
      sub_add_cancel _ _
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hadd] at h
    simpa only [sq] using h
  let d := Module.finrank K V₀
  let b : OrthonormalBasis (Fin d) K V₀ := stdOrthonormalBasis K V₀
  have hproj_parseval (i : U) :
      ‖V₀.starProjection (rH i)‖ ^ 2 = ∑ t : Fin d, ‖inner K (b t : E) (rH i)‖ ^ 2 := by
    let yi : V₀ := ⟨V₀.starProjection (rH i), V₀.starProjection_apply_mem (rH i)⟩
    have h1 : ‖V₀.starProjection (rH i)‖ ^ 2 = ‖yi‖ ^ 2 := rfl
    rw [h1, ← b.sum_sq_norm_inner_right yi]
    refine sum_congr rfl fun t _ => ?_
    congr 2
    have horth : inner K (rH i - V₀.starProjection (rH i)) (b t : E) = 0 :=
      V₀.starProjection_inner_eq_zero (rH i) (b t : E) (b t).property
    have horth' : inner K (b t : E) (rH i - V₀.starProjection (rH i)) = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    have hsplit : inner K (b t : E) (rH i) =
        inner K (b t : E) (rH i - V₀.starProjection (rH i)) +
          inner K (b t : E) (V₀.starProjection (rH i)) := by
      rw [← inner_add_right, sub_add_cancel]
    rw [hsplit, horth', zero_add]
    rfl
  have hbasis_energy (t : Fin d) : ∑ i : U, ‖inner K (b t : E) (rH i)‖ ^ 2 ≤ (N : ℝ) := by
    let u : W → K := (b t : E).ofLp
    have hu_norm : ∑ j : W, ‖u j‖ ^ 2 = 1 := by
      have hb1 : ‖(b t : E)‖ = 1 := b.orthonormal.1 t
      have h := EuclideanSpace.norm_sq_eq (b t : E)
      rw [hb1, one_pow] at h
      exact h.symm
    let w : Fin N → K := fun j => if hj : j ∈ W then star (u ⟨j, hj⟩) else 0
    have hw_norm : ∑ j : Fin N, ‖w j‖ ^ 2 = 1 := by
      have hsub : ∑ j : Fin N, ‖w j‖ ^ 2 = ∑ j ∈ W, ‖w j‖ ^ 2 :=
        (sum_subset (subset_univ W) fun j _ hj => by
          simp only [w, hj, ↓reduceDIte, norm_zero, sq, mul_zero]).symm
      rw [hsub, ← sum_attach W]
      have heq : (∑ j : W, ‖w j.val‖ ^ 2) = ∑ j : W, ‖u j‖ ^ 2 :=
        sum_congr rfl fun j _ => by simp only [w, j.property, ↓reduceDIte, norm_star]
      exact heq.trans hu_norm
    have hinner_eq (i : U) : inner K (b t : E) (rH i) = (H *ᵥ w) i.val := by
      rw [PiLp.inner_apply]
      change (∑ j : W, inner K (u j) (H i.val j.val)) = ∑ j : Fin N, H i.val j * w j
      have hsub : (∑ j : Fin N, H i.val j * w j) = ∑ j ∈ W, H i.val j * w j :=
        (sum_subset (subset_univ W) fun j _ hj => by simp only [w, hj, ↓reduceDIte, mul_zero]).symm
      rw [hsub, ← sum_attach W]
      refine sum_congr rfl fun j _ => ?_
      simp only [RCLike.inner_apply, w, j.property, ↓reduceDIte, RCLike.star_def]
    simp_rw [hinner_eq]
    rw [sum_coe_sort U (fun i => ‖(H *ᵥ w) i‖ ^ 2)]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ => sq_nonneg _).trans ?_
    rw [sum_norm_mulVec_sq_of_conjTranspose_mul hunit w, hw_norm, mul_one]
  have hsum_proj : ∑ i : U, ‖V₀.starProjection (rH i)‖ ^ 2 ≤ (r : ℝ) * (N : ℝ) := by
    simp_rw [hproj_parseval]
    rw [sum_comm]
    calc ∑ t : Fin d, ∑ i : U, ‖inner K (b t : E) (rH i)‖ ^ 2
        ≤ ∑ _t : Fin d, (N : ℝ) := sum_le_sum fun t _ => hbasis_energy t
      _ = (d : ℝ) * (N : ℝ) := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdim_V₀) (Nat.cast_nonneg N)
  have hsum_tot :
      (U.card : ℝ) * (W.card : ℝ) ≤
        (U.card : ℝ) * ((W.card : ℝ) * θ ^ 2) + ∑ i : U, ‖V₀.starProjection (rH i)‖ ^ 2 := by
    have h1 : (U.card : ℝ) * (W.card : ℝ) = ∑ i : U, ‖rH i‖ ^ 2 := by
      simp_rw [hrH_norm]
      simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [h1]
    simp_rw [hpyth]
    rw [sum_add_distrib]
    have h2 : ∑ i : U, ‖rH i - V₀.starProjection (rH i)‖ ^ 2 ≤
        (U.card : ℝ) * ((W.card : ℝ) * θ ^ 2) := by
      calc ∑ i : U, ‖rH i - V₀.starProjection (rH i)‖ ^ 2
          ≤ ∑ _i : U, (W.card : ℝ) * θ ^ 2 := sum_le_sum fun i _ => herr_le i
        _ = (U.card : ℝ) * ((W.card : ℝ) * θ ^ 2) := by
            simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    linarith
  linarith

/-- Row-averaging `(r, θ)`-rigidity lower bound `N² (1 - θ²) / (4 (r + 1 - θ²))` (and exact `N²`
value at `r = 0`) for flat scaled-unitary matrices. -/
theorem unitaryFlat_spikyApproxRigidity_ge {K : Type*} [RCLike K] {N r : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {H : Matrix (Fin N) (Fin N) K}
    (hunit : H.conjTranspose * H = (N : K) • 1) (hflat : ∀ i j, ‖H i j‖ = 1)
    (hr : 2 * (r : ℝ) + (1 - θ ^ 2) ≤ (1 - θ ^ 2) * (N : ℝ)) :
    (N : ℝ) ^ 2 * (1 - θ ^ 2) / (4 * ((r : ℝ) + (1 - θ ^ 2))) ≤
      (spikyApproxRigidity H r θ : ℝ) ∧
    (r = 0 → spikyApproxRigidity H 0 θ = N ^ 2) := by
  classical
  set δ : ℝ := 1 - θ ^ 2
  have hθsq : θ ^ 2 < 1 := by nlinarith
  have hδ : 0 < δ := by linarith
  refine ⟨?_, ?_⟩
  · let k : ℕ := ⌊2 * (r : ℝ) / δ⌋₊ + 1
    have hk_pos : 0 < (k : ℝ) := by positivity
    have hk_gt : 2 * (r : ℝ) / δ < (k : ℝ) := by
      dsimp only [k]
      push_cast
      exact Nat.lt_floor_add_one _
    have hk_le_div : (k : ℝ) ≤ (2 * (r : ℝ) + δ) / δ := by
      dsimp only [k]
      push_cast
      have hfl : (⌊2 * (r : ℝ) / δ⌋₊ : ℝ) ≤ 2 * (r : ℝ) / δ := Nat.floor_le (by positivity)
      rw [add_div, div_self hδ.ne']
      linarith
    have hkN_real : (k : ℝ) ≤ (N : ℝ) :=
      hk_le_div.trans ((div_le_iff₀ hδ).mpr (by linarith))
    have hkN : k ≤ N := by exact_mod_cast hkN_real
    obtain ⟨L, hL, hLs⟩ := exists_spikyApproxRigidity_eq H r θ
    set s := spikyApproxRigidity H r θ
    let c (i : Fin N) : ℕ := #(univ.filter fun j : Fin N => θ < ‖H i j - L i j‖)
    have hcsum : ∑ i : Fin N, c i = s := by
      rw [← hLs, spikyApproxErrorCount_eq_sum_rows]
    obtain ⟨U, hUcard, hUsum⟩ := exists_fin_subset_card_and_mul_sum_le c hkN
    rw [hcsum] at hUsum
    let badCols : Finset (Fin N) :=
      U.biUnion fun i => univ.filter fun j : Fin N => θ < ‖H i j - L i j‖
    let W : Finset (Fin N) := badColsᶜ
    have hbad_le : N * badCols.card ≤ k * s :=
      (Nat.mul_le_mul_left N card_biUnion_le).trans hUsum
    have hclean : ∀ i ∈ U, ∀ j ∈ W, ‖H i j - L i j‖ ≤ θ := by
      intro i hi j hj
      by_contra hgt
      exact mem_compl.mp hj (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ j, not_le.mp hgt⟩⟩)
    have hrect := unitaryFlat_spikeFree_rect_bound hunit hflat hL U W hclean
    rw [hUcard] at hrect
    have h2r_lt : 2 * (r : ℝ) < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk_gt
    have h2W : 2 * (W.card : ℝ) ≤ (N : ℝ) := by
      have hmul : ((k : ℝ) * δ) * (2 * (W.card : ℝ)) ≤ ((k : ℝ) * δ) * (N : ℝ) := by
        have h1 : ((k : ℝ) * δ) * (2 * (W.card : ℝ)) =
            2 * ((k : ℝ) * (W.card : ℝ) * δ) := by ring
        rw [h1]
        have hrect' : 2 * ((k : ℝ) * (W.card : ℝ) * δ) ≤ 2 * ((r : ℝ) * (N : ℝ)) := by
          dsimp only [δ]; linarith
        refine hrect'.trans ?_
        have h2 : 2 * ((r : ℝ) * (N : ℝ)) = (2 * (r : ℝ)) * (N : ℝ) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right h2r_lt.le (Nat.cast_nonneg N)
      exact le_of_mul_le_mul_left hmul (mul_pos hk_pos hδ)
    have hcompl : W.card + badCols.card = N := by
      simpa only [W, Fintype.card_fin] using card_compl_add_card badCols
    have hbad_ge : (N : ℝ) ≤ 2 * (badCols.card : ℝ) := by
      have hcomplR : (W.card : ℝ) + (badCols.card : ℝ) = (N : ℝ) := by exact_mod_cast hcompl
      linarith
    have hNsq : (N : ℝ) ^ 2 ≤ 2 * (k : ℝ) * (s : ℝ) := by
      have hbadR : (N : ℝ) * (badCols.card : ℝ) ≤ (k : ℝ) * (s : ℝ) := by
        exact_mod_cast hbad_le
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hk_le_two : (k : ℝ) ≤ 2 * ((r : ℝ) + δ) / δ := by
      refine hk_le_div.trans ?_
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
    have hdenom_pos : 0 < 4 * ((r : ℝ) + δ) := by positivity
    rw [div_le_iff₀ hdenom_pos]
    have hks_le : 2 * (k : ℝ) * (s : ℝ) ≤ (4 * ((r : ℝ) + δ) / δ) * (s : ℝ) := by
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have h2k : 2 * (k : ℝ) ≤ 4 * ((r : ℝ) + δ) / δ := by
        calc 2 * (k : ℝ) ≤ 2 * (2 * ((r : ℝ) + δ) / δ) := by linarith
          _ = 4 * ((r : ℝ) + δ) / δ := by ring
      exact mul_le_mul_of_nonneg_right h2k hs0
    have hfin := hNsq.trans hks_le
    have hmul_δ := mul_le_mul_of_nonneg_right hfin hδ.le
    have hsimp : (4 * ((r : ℝ) + δ) / δ) * (s : ℝ) * δ =
        (s : ℝ) * (4 * ((r : ℝ) + δ)) := by
      field_simp [hδ.ne']
    linarith
  · intro _
    obtain ⟨L, hL, hLs⟩ := exists_spikyApproxRigidity_eq H 0 θ
    rw [← hLs]
    have hL0 : L = 0 := rank_eq_zero_iff.mp (Nat.le_zero.mp hL)
    subst hL0
    change #(univ.filter fun p : Fin N × Fin N => θ < ‖H p.1 p.2 - (0 : Matrix _ _ K) p.1 p.2‖) =
      N ^ 2
    have hfilt : (univ.filter fun p : Fin N × Fin N =>
        θ < ‖H p.1 p.2 - (0 : Matrix (Fin N) (Fin N) K) p.1 p.2‖) = univ := by
      refine filter_true_of_mem fun p _ => ?_
      simp only [Matrix.zero_apply, sub_zero, hflat]
      exact hθ1
    rw [hfilt, card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- Kővári–Sós–Turán polynomial bound on clean entries of a flat scaled-unitary matrix.

For constant rank `r = O(1)`, the symmetric `k × k` forbidden-rectangle bound yields an asymptotic
`Ω(N ^ (3 / 2) log N)` lower bound on `spikyApproxRigidity H r θ` (and `N ^ 2` at `r = 0`), which
is subsumed by `unitaryFlat_spikyApproxRigidity_ge` (`Ω((1 - θ²) N² / r)`) for every `r ≥ 1`. -/
theorem unitaryFlat_spikyApproxRigidity_kovariSosTuran {K : Type*} [RCLike K] {N r : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {H : Matrix (Fin N) (Fin N) K}
    (hunit : H.conjTranspose * H = (N : K) • 1) (hflat : ∀ i j, ‖H i j‖ = 1) :
    let k := ⌊Real.sqrt ((r : ℝ) * (N : ℝ) / (1 - θ ^ 2))⌋₊ + 1
    ((N ^ 2 - spikyApproxRigidity H r θ - (k - 1) * N : ℕ) : ℝ) ^ k ≤
      ((k - 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * k - 1) := by
  classical
  intro k
  have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hlhs : ((0 ^ 2 - spikyApproxRigidity H r θ - (k - 1) * 0 : ℕ) : ℝ) ^ k = 0 := by
      simp only [sq, mul_zero, zero_tsub, Nat.cast_zero, zero_pow (by omega : k ≠ 0)]
    have hrhs : ((k - 1 : ℕ) : ℝ) * ((0 : ℕ) : ℝ) ^ (2 * k - 1) = 0 := by
      simp only [Nat.cast_zero, zero_pow (by omega : 2 * k - 1 ≠ 0), mul_zero]
    linarith
  set δ : ℝ := 1 - θ ^ 2
  have hθsq : θ ^ 2 < 1 := by nlinarith
  have hδ : 0 < δ := by linarith
  obtain ⟨L, hL, hLs⟩ := exists_spikyApproxRigidity_eq H r θ
  let Sbad : Finset (Fin N × Fin N) := univ.filter fun p => θ < ‖H p.1 p.2 - L p.1 p.2‖
  have hSbad_card : Sbad.card = spikyApproxRigidity H r θ := hLs
  let Sclean : Finset (Fin N × Fin N) := univ \ Sbad
  have hSclean_card : Sclean.card = N ^ 2 - spikyApproxRigidity H r θ := by
    rw [card_univ_sdiff, Fintype.card_prod, Fintype.card_fin, ← sq, hSbad_card]
  have hno_rect : ∀ U W : Finset (Fin N), U.card = k → W.card = k → ¬ U ×ˢ W ⊆ Sclean := by
    intro U W hU hW hsub
    have hclean : ∀ i ∈ U, ∀ j ∈ W, ‖H i j - L i j‖ ≤ θ := by
      intro i hi j hj
      have hmem : (i, j) ∈ Sclean := hsub (mem_product.mpr ⟨hi, hj⟩)
      have hnot : (i, j) ∉ Sbad := (mem_sdiff.mp hmem).2
      simpa only [Sbad, mem_filter, mem_univ, true_and, not_lt] using hnot
    have hrect := unitaryFlat_spikeFree_rect_bound hunit hflat hL U W hclean
    rw [hU, hW] at hrect
    have hk_gt : Real.sqrt ((r : ℝ) * (N : ℝ) / δ) < (k : ℝ) := by
      dsimp only [k, δ]
      push_cast
      exact Nat.lt_floor_add_one _
    have hsq_lt : (r : ℝ) * (N : ℝ) / δ < (k : ℝ) ^ 2 := by
      have hnn : 0 ≤ (r : ℝ) * (N : ℝ) / δ := by positivity
      calc (r : ℝ) * (N : ℝ) / δ
          = (Real.sqrt ((r : ℝ) * (N : ℝ) / δ)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ < (k : ℝ) ^ 2 := pow_lt_pow_left₀ hk_gt (Real.sqrt_nonneg _) two_ne_zero
    have hmul_lt : (r : ℝ) * (N : ℝ) < (k : ℝ) ^ 2 * δ := (div_lt_iff₀ hδ).mp hsq_lt
    dsimp only [δ] at hmul_lt
    nlinarith
  have hkst := Cslib.kovari_sos_turan Sclean hno_rect
  simp only [Fintype.card_fin, hSclean_card] at hkst
  have hNk_le : N + 1 - k ≤ N := by omega
  have hpow_le : (N * (N + 1 - k)) ^ k ≤ N * N ^ (2 * k - 1) := by
    calc (N * (N + 1 - k)) ^ k
        ≤ (N * N) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_left N hNk_le) k
      _ = N ^ (2 * k) := by rw [← sq, ← pow_mul]
      _ = N * N ^ (2 * k - 1) := by
          conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  have hnat : N * (N ^ 2 - spikyApproxRigidity H r θ - (k - 1) * N) ^ k ≤
      N * ((k - 1) * N ^ (2 * k - 1)) := by
    calc N * (N ^ 2 - spikyApproxRigidity H r θ - (k - 1) * N) ^ k
        ≤ (k - 1) * (N * (N + 1 - k)) ^ k := hkst
      _ ≤ (k - 1) * (N * N ^ (2 * k - 1)) := Nat.mul_le_mul_left (k - 1) hpow_le
      _ = N * ((k - 1) * N ^ (2 * k - 1)) := by ring
  have hnat' := Nat.le_of_mul_le_mul_left hnat hNpos
  exact_mod_cast hnat'

/-! ### Section 2: Cauchy noise margin and perturbed regularity -/

private theorem factorial_le_prod_finset_pos :
    ∀ (d : ℕ) (S : Finset ℕ), S.card = d → (∀ x ∈ S, 1 ≤ x) → d.factorial ≤ ∏ x ∈ S, x
  | 0, S, hcard, _ => by
    rw [card_eq_zero.mp hcard]
    simp only [Nat.factorial_zero, prod_empty, le_refl]
  | d + 1, S, hcard, hpos => by
    have hne : S.Nonempty := card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := S.max'_mem hne
    have hm_ge : d + 1 ≤ m := by
      by_contra hlt
      have hsub : S ⊆ Icc 1 d := fun x hx => mem_Icc.mpr ⟨hpos x hx,
        (S.le_max' x hx).trans (by omega)⟩
      have hle := card_le_card hsub
      rw [hcard, Nat.card_Icc] at hle
      omega
    have herase_card : (S.erase m).card = d := by rw [card_erase_of_mem hm_mem, hcard]; omega
    have herase_pos : ∀ x ∈ S.erase m, 1 ≤ x := fun x hx => hpos x (mem_of_mem_erase hx)
    have ih := factorial_le_prod_finset_pos d (S.erase m) herase_card herase_pos
    rw [← mul_prod_erase S (fun x => x) hm_mem, Nat.factorial_succ]
    exact Nat.mul_le_mul hm_ge ih

private theorem vandermonde_abs_prod_ge_factorials :
    ∀ (r : ℕ) (z : Fin (r + 1) → ℕ), Function.Injective z →
      ∏ k ∈ range r, ((k + 1).factorial : ℝ) ≤
        ∏ a : Fin (r + 1), ∏ a' ∈ univ.filter (a < ·), |((z a' : ℕ) : ℝ) - ((z a : ℕ) : ℝ)|
  | 0, _, _ => by
    simp only [range_zero, prod_empty]
    rw [Fin.prod_univ_one]
    have hempty : univ.filter ((0 : Fin 1) < ·) = ∅ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, Fin.eq_zero x, lt_self_iff_false, notMem_empty]
    rw [hempty, prod_empty]
  | r + 1, z, hz => by
    obtain ⟨m, _, hm_max⟩ := exists_max_image univ z univ_nonempty
    let z' : Fin (r + 1) → ℕ := z ∘ m.succAbove
    have hz' : Function.Injective z' := hz.comp (Fin.succAbove_right_injective)
    have ih := vandermonde_abs_prod_ge_factorials r z' hz'
    have houter :
        (∏ a : Fin (r + 2), ∏ a' ∈ univ.filter (a < ·), |((z a' : ℕ) : ℝ) - ((z a : ℕ) : ℝ)|) =
          (∏ a' ∈ univ.filter (m < ·), |((z a' : ℕ) : ℝ) - ((z m : ℕ) : ℝ)|) *
            ∏ u : Fin (r + 1),
              ∏ a' ∈ univ.filter (m.succAbove u < ·),
                |((z a' : ℕ) : ℝ) - ((z (m.succAbove u) : ℕ) : ℝ)| :=
      Fin.prod_univ_succAbove _ m
    have hinner (u : Fin (r + 1)) :
        (∏ a' ∈ univ.filter (m.succAbove u < ·),
            |((z a' : ℕ) : ℝ) - ((z (m.succAbove u) : ℕ) : ℝ)|) =
          (if m.succAbove u < m then |((z m : ℕ) : ℝ) - ((z (m.succAbove u) : ℕ) : ℝ)| else 1) *
            ∏ v ∈ univ.filter (u < ·), |((z' v : ℕ) : ℝ) - ((z' u : ℕ) : ℝ)| := by
      let f : Fin (r + 2) → ℝ := fun a' =>
        if m.succAbove u < a' then |((z a' : ℕ) : ℝ) - ((z (m.succAbove u) : ℕ) : ℝ)| else 1
      have h1 : (∏ a' ∈ univ.filter (m.succAbove u < ·),
          |((z a' : ℕ) : ℝ) - ((z (m.succAbove u) : ℕ) : ℝ)|) = ∏ a' : Fin (r + 2), f a' := by
        rw [← prod_filter_mul_prod_filter_not univ (m.succAbove u < ·) f]
        have hp1 : (∏ a' ∈ univ.filter (m.succAbove u < ·), f a') =
            ∏ a' ∈ univ.filter (m.succAbove u < ·),
              |((z a' : ℕ) : ℝ) - ((z (m.succAbove u) : ℕ) : ℝ)| :=
          prod_congr rfl fun a' ha' => ite_eq_left (mem_filter.mp ha').2
        have hp2 : (∏ a' ∈ univ.filter (fun x => ¬m.succAbove u < x), f a') = 1 :=
          prod_eq_one fun a' ha' => ite_eq_right (mem_filter.mp ha').2
        rw [hp1, hp2, mul_one]
      rw [h1, Fin.prod_univ_succAbove f m]
      congr 1
      have h2 : (∏ v : Fin (r + 1), f (m.succAbove v)) =
          ∏ v ∈ univ.filter (u < ·), |((z' v : ℕ) : ℝ) - ((z' u : ℕ) : ℝ)| := by
        rw [← prod_filter_mul_prod_filter_not univ (u < ·) (fun v => f (m.succAbove v))]
        have hq1 : (∏ v ∈ univ.filter (u < ·), f (m.succAbove v)) =
            ∏ v ∈ univ.filter (u < ·), |((z' v : ℕ) : ℝ) - ((z' u : ℕ) : ℝ)| :=
          prod_congr rfl fun v hv =>
            ite_eq_left (Fin.succAbove_lt_succAbove_iff.mpr (mem_filter.mp hv).2)
        have hq2 : (∏ v ∈ univ.filter (fun x => ¬u < x), f (m.succAbove v)) = 1 :=
          prod_eq_one fun v hv =>
            ite_eq_right (mt Fin.succAbove_lt_succAbove_iff.mp (mem_filter.mp hv).2)
        rw [hq1, hq2, mul_one]
      exact h2
    have hm_factors :
        (∏ a' ∈ univ.filter (m < ·), |((z a' : ℕ) : ℝ) - ((z m : ℕ) : ℝ)|) *
          (∏ u : Fin (r + 1),
            if m.succAbove u < m then |((z m : ℕ) : ℝ) - ((z (m.succAbove u) : ℕ) : ℝ)| else 1) =
          ∏ u : Fin (r + 1), |((z m : ℕ) : ℝ) - ((z (m.succAbove u) : ℕ) : ℝ)| := by
      have hpart1 :
          (∏ a' ∈ univ.filter (m < ·), |((z a' : ℕ) : ℝ) - ((z m : ℕ) : ℝ)|) =
            ∏ u : Fin (r + 1), if m < m.succAbove u then
              |((z m : ℕ) : ℝ) - ((z (m.succAbove u) : ℕ) : ℝ)| else 1 := by
        let g : Fin (r + 2) → ℝ := fun a' =>
          if m < a' then |((z a' : ℕ) : ℝ) - ((z m : ℕ) : ℝ)| else 1
        have hg1 : (∏ a' ∈ univ.filter (m < ·), |((z a' : ℕ) : ℝ) - ((z m : ℕ) : ℝ)|) =
            ∏ a' : Fin (r + 2), g a' := by
          rw [← prod_filter_mul_prod_filter_not univ (m < ·) g]
          have hp1 : (∏ a' ∈ univ.filter (m < ·), g a') =
              ∏ a' ∈ univ.filter (m < ·), |((z a' : ℕ) : ℝ) - ((z m : ℕ) : ℝ)| :=
            prod_congr rfl fun a' ha' => ite_eq_left (mem_filter.mp ha').2
          have hp2 : (∏ a' ∈ univ.filter (fun x => ¬m < x), g a') = 1 :=
            prod_eq_one fun a' ha' => ite_eq_right (mem_filter.mp ha').2
          rw [hp1, hp2, mul_one]
        rw [hg1, Fin.prod_univ_succAbove g m, show g m = 1 from ite_eq_right (lt_irrefl m), one_mul]
        refine prod_congr rfl fun u _ => ?_
        dsimp only [g]
        split_ifs with hlt
        · exact abs_sub_comm _ _
        · rfl
      rw [hpart1, ← prod_mul_distrib]
      refine prod_congr rfl fun u _ => ?_
      have hne : m.succAbove u ≠ m := Fin.succAbove_ne m u
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt, one_mul]
      · rw [ite_eq_left hgt, ite_eq_right (not_lt.mpr hgt.le), mul_one]
    have hsplit_all :
        (∏ a : Fin (r + 2), ∏ a' ∈ univ.filter (a < ·), |((z a' : ℕ) : ℝ) - ((z a : ℕ) : ℝ)|) =
          (∏ u : Fin (r + 1), |((z m : ℕ) : ℝ) - ((z (m.succAbove u) : ℕ) : ℝ)|) *
            ∏ u : Fin (r + 1),
              ∏ v ∈ univ.filter (u < ·), |((z' v : ℕ) : ℝ) - ((z' u : ℕ) : ℝ)| := by
      rw [houter]
      simp_rw [hinner]
      rw [prod_mul_distrib, ← mul_assoc, hm_factors]
    let diffNat : Fin (r + 1) → ℕ := fun u => z m - z (m.succAbove u)
    have hdiff_pos (u : Fin (r + 1)) : 1 ≤ diffNat u := by
      have hle : z (m.succAbove u) ≤ z m := hm_max (m.succAbove u) (mem_univ _)
      have hne : z (m.succAbove u) ≠ z m := fun h => Fin.succAbove_ne m u (hz h)
      dsimp only [diffNat]
      omega
    have hdiff_inj : Function.Injective diffNat := by
      intro u₁ u₂ heq
      have hle1 : z (m.succAbove u₁) ≤ z m := hm_max _ (mem_univ _)
      have hle2 : z (m.succAbove u₂) ≤ z m := hm_max _ (mem_univ _)
      dsimp only [diffNat] at heq
      exact hz' (by dsimp only [z', Function.comp_apply]; omega)
    have hfac : (((r + 1).factorial : ℕ) : ℝ) ≤
        ∏ u : Fin (r + 1), |((z m : ℕ) : ℝ) - ((z (m.succAbove u) : ℕ) : ℝ)| := by
      let S : Finset ℕ := univ.map ⟨diffNat, hdiff_inj⟩
      have hScard : S.card = r + 1 := by rw [card_map, card_univ, Fintype.card_fin]
      have hSpos : ∀ x ∈ S, 1 ≤ x := by
        intro x hx
        obtain ⟨u, _, rfl⟩ := mem_map.mp hx
        exact hdiff_pos u
      have hnat := factorial_le_prod_finset_pos (r + 1) S hScard hSpos
      have hprodS : ∏ x ∈ S, x = ∏ u : Fin (r + 1), diffNat u :=
        prod_map univ ⟨diffNat, hdiff_inj⟩ id
      rw [hprodS] at hnat
      have hreal : ((∏ u : Fin (r + 1), diffNat u : ℕ) : ℝ) =
          ∏ u : Fin (r + 1), |((z m : ℕ) : ℝ) - ((z (m.succAbove u) : ℕ) : ℝ)| := by
        rw [Nat.cast_prod]
        refine prod_congr rfl fun u _ => ?_
        have hle : z (m.succAbove u) ≤ z m := hm_max _ (mem_univ _)
        dsimp only [diffNat]
        rw [Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
      rw [← hreal]
      exact_mod_cast hnat
    rw [prod_range_succ, mul_comm, hsplit_all]
    exact mul_le_mul hfac ih (by positivity)
      (prod_nonneg fun _ _ => abs_nonneg _)

private theorem cauchyAddOne_no_clean_submatrix {K : Type*} [RCLike K] {N r : ℕ}
    (hN : 1 ≤ N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < cauchyNoiseMargin N r)
    {L : Matrix (Fin N) (Fin N) K} (hL : L.rank ≤ r)
    {f g : Fin (r + 1) → Fin N} (hf : Function.Injective f) (hg : Function.Injective g) :
    ¬ ∀ a b : Fin (r + 1),
        ‖cauchyAddOne K N (f a) (g b) - L (f a) (g b)‖ ≤ θ := by
  intro hclean
  let C := cauchyAddOne K N
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) K := C.submatrix f g
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) K := L.submatrix f g
  have hBrank : B.rank ≤ r := (rank_submatrix_le L f g).trans hL
  -- 1. Lower bound `‖M.det‖` via `Cslib.LinearAlgebra.TotalPositivity.det_ordCauchyMatrix_div`
  -- and `vandermonde_abs_prod_ge_factorials`.
  let x : Fin (r + 1) → ℝ := fun a => (((f a).val + 1 : ℕ) : ℝ)
  let y : Fin (r + 1) → ℝ := fun b => ((g b).val : ℝ)
  have hxy_pos (a b : Fin (r + 1)) : 0 < x a + y b := by
    dsimp only [x, y]; positivity
  have hxy_le (a b : Fin (r + 1)) : x a + y b ≤ ((2 * N : ℕ) : ℝ) := by
    have ha : (f a).val < N := (f a).isLt
    have hb : (g b).val < N := (g b).isLt
    have hnat : ((f a).val + 1) + (g b).val ≤ 2 * N := by omega
    dsimp only [x, y]
    exact_mod_cast hnat
  let MR := Cslib.LinearAlgebra.TotalPositivity.ordCauchyMatrix x y
  have hM_map : M = MR.map (algebraMap ℝ K) := by
    ext a b
    dsimp only [M, C, MR, Cslib.LinearAlgebra.TotalPositivity.ordCauchyMatrix]
    rw [Matrix.map_apply, Matrix.submatrix_apply, cauchyAddOne_apply, one_div, of_apply, map_inv₀]
    congr 1
    dsimp only [x, y]
    push_cast
    ring
  have hMdet_norm : ‖M.det‖ = |MR.det| := by
    have hmap_det : (MR.map (algebraMap ℝ K)).det = algebraMap ℝ K MR.det :=
      (RingHom.map_det (algebraMap ℝ K) MR).symm
    rw [hM_map, hmap_det, RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal]
  have hdet_lower :
      ((∏ k ∈ range r, ((k + 1).factorial : ℝ)) ^ 2) / ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2) ≤
        ‖M.det‖ := by
    rw [hMdet_norm]
    dsimp only [MR]
    rw [Cslib.LinearAlgebra.TotalPositivity.det_ordCauchyMatrix_div x y
      (fun a b => (hxy_pos a b).ne'), abs_div, abs_mul, abs_prod, abs_prod]
    have hden_pos : 0 < ∏ a : Fin (r + 1), ∏ b : Fin (r + 1), (x a + y b) :=
      prod_pos fun a _ => prod_pos fun b _ => hxy_pos a b
    rw [abs_of_pos hden_pos]
    have hden_le :
        (∏ a : Fin (r + 1), ∏ b : Fin (r + 1), (x a + y b)) ≤
          ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2) := by
      calc ∏ a : Fin (r + 1), ∏ b : Fin (r + 1), (x a + y b)
          ≤ ∏ _a : Fin (r + 1), ∏ _b : Fin (r + 1), ((2 * N : ℕ) : ℝ) :=
            Finset.prod_le_prod₀ (fun a _ => prod_nonneg fun b _ => (hxy_pos a b).le) fun a _ =>
              Finset.prod_le_prod₀ (fun b _ => (hxy_pos a b).le) fun b _ => hxy_le a b
        _ = ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2) := by
            simp only [prod_const, card_univ, Fintype.card_fin]
            rw [← pow_mul, sq]
    have hnum_x :
        ∏ k ∈ range r, ((k + 1).factorial : ℝ) ≤
          ∏ a : Fin (r + 1), |∏ a' ∈ univ.filter (a < ·), (x a' - x a)| := by
      simp_rw [abs_prod]
      have hx_inj : Function.Injective (fun a : Fin (r + 1) => (f a).val + 1) :=
        fun a₁ a₂ (h : (f a₁).val + 1 = (f a₂).val + 1) => hf (Fin.ext (by omega))
      exact vandermonde_abs_prod_ge_factorials r _ hx_inj
    have hnum_y :
        ∏ k ∈ range r, ((k + 1).factorial : ℝ) ≤
          ∏ b : Fin (r + 1), |∏ b' ∈ univ.filter (b < ·), (y b' - y b)| := by
      simp_rw [abs_prod]
      have hy_inj : Function.Injective (fun b : Fin (r + 1) => (g b).val) := fun b₁ b₂ h =>
        hg (Fin.ext h)
      exact vandermonde_abs_prod_ge_factorials r _ hy_inj
    have hnum_sq :
        (∏ k ∈ range r, ((k + 1).factorial : ℝ)) ^ 2 ≤
          (∏ a : Fin (r + 1), |∏ a' ∈ univ.filter (a < ·), (x a' - x a)|) *
            (∏ b : Fin (r + 1), |∏ b' ∈ univ.filter (b < ·), (y b' - y b)|) := by
      rw [sq]
      exact mul_le_mul hnum_x hnum_y (by positivity)
        (prod_nonneg fun _ _ => abs_nonneg _)
    have h2N_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2) := by positivity
    calc ((∏ k ∈ range r, ((k + 1).factorial : ℝ)) ^ 2) / ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2)
        ≤ ((∏ a : Fin (r + 1), |∏ a' ∈ univ.filter (a < ·), (x a' - x a)|) *
            (∏ b : Fin (r + 1), |∏ b' ∈ univ.filter (b < ·), (y b' - y b)|)) /
            ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2) :=
          div_le_div_of_nonneg_right hnum_sq h2N_pos.le
      _ ≤ ((∏ a : Fin (r + 1), |∏ a' ∈ univ.filter (a < ·), (x a' - x a)|) *
            (∏ b : Fin (r + 1), |∏ b' ∈ univ.filter (b < ·), (y b' - y b)|)) /
            ∏ a : Fin (r + 1), ∏ b : Fin (r + 1), (x a + y b) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _)
              (prod_nonneg fun _ _ => abs_nonneg _))
            hden_pos hden_le
  -- 2. Upper bound `‖M.det‖ ≤ (r + 1) ^ (r + 1) * θ` via ONB extension of `ker B` + Hadamard.
  let E := EuclideanSpace K (Fin (r + 1))
  let T : E →ₗ[K] (Fin (r + 1) → K) :=
    B.mulVecLin.comp (EuclideanSpace.equiv (Fin (r + 1)) K).toLinearMap
  have hrange_T : Module.finrank K (LinearMap.range T) ≤ r := by
    have hreq : LinearMap.range T = LinearMap.range B.mulVecLin :=
      LinearMap.range_comp_of_range_eq_top B.mulVecLin (LinearEquiv.range _)
    rw [hreq, B.finrank_range_mulVecLin]
    exact hBrank
  have hker_pos : 0 < Module.finrank K (LinearMap.ker T) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [finrank_euclideanSpace, Fintype.card_fin] at hrn
    omega
  have hker_ne_bot : LinearMap.ker T ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hv₀_norm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  let w₀ : E := (((‖v₀‖ : ℝ) : K)⁻¹) • v₀
  have hw₀_mem : w₀ ∈ LinearMap.ker T := Submodule.smul_mem _ _ hv₀_mem
  have hw₀_norm : ‖w₀‖ = 1 := by
    simp only [w₀, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv₀_norm_pos,
      inv_mul_cancel₀ hv₀_norm_pos.ne']
  have hon_single : Orthonormal K (({(0 : Fin (r + 1))} : Set (Fin (r + 1))).domRestrict
      (fun _ => w₀)) := by
    refine ⟨fun ⟨i, _⟩ => hw₀_norm, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_⟩
    rw [Set.mem_singleton_iff] at hi hj
    exact absurd (Subtype.ext (hi.trans hj.symm)) hij
  have hcard_E : Module.finrank K E = Fintype.card (Fin (r + 1)) := finrank_euclideanSpace
  obtain ⟨u, hu0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard_E hon_single
  have hu0_eq : u 0 = w₀ := hu0 0 (Set.mem_singleton 0)
  let U : Matrix (Fin (r + 1)) (Fin (r + 1)) K := Matrix.of fun b c => (u c).ofLp b
  have hUU : U.conjTranspose * U = 1 := by
    ext c₁ c₂
    simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.one_apply]
    have hinner := u.orthonormal.2
    by_cases h12 : c₁ = c₂
    · subst h12
      simp only [↓reduceIte]
      have hn : ‖u c₁‖ ^ 2 = 1 := by rw [u.orthonormal.1 c₁, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      rw [← RCLike.ofReal_one, ← hn, RCLike.ofReal_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
    · simp only [h12, ↓reduceIte]
      have ho : inner K (u c₁) (u c₂) = 0 := hinner h12
      rw [PiLp.inner_apply] at ho
      simpa only [RCLike.inner_apply, RCLike.star_def, mul_comm] using ho
  have hUdet_norm : ‖U.det‖ = 1 := by
    have h1 := congrArg Matrix.det hUU
    rw [det_mul, det_conjTranspose, det_one] at h1
    have h2 := congrArg norm h1
    rw [norm_mul, norm_star, norm_one, ← sq] at h2
    nlinarith [norm_nonneg U.det]
  have hMU_det : ‖(M * U).det‖ = ‖M.det‖ := by
    rw [det_mul, norm_mul, hUdet_norm, mul_one]
  have hcs_vec (X : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (v : E) (hv : ‖v‖ = 1) (Bnd : ℝ)
      (hBnd0 : 0 ≤ Bnd) (hX : ∀ a b, ‖X a b‖ ≤ Bnd) :
      ∑ a : Fin (r + 1), ‖(X *ᵥ v.ofLp) a‖ ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * Bnd ^ 2 := by
    have hv_sq : ∑ b : Fin (r + 1), ‖v.ofLp b‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq v
      rw [hv, one_pow] at h
      exact h.symm
    have hrow (a : Fin (r + 1)) : ‖(X *ᵥ v.ofLp) a‖ ^ 2 ≤ ((r + 1 : ℕ) : ℝ) * Bnd ^ 2 := by
      have hnorm : ‖(X *ᵥ v.ofLp) a‖ ≤ ∑ b : Fin (r + 1), ‖X a b‖ * ‖v.ofLp b‖ := by
        simpa only [mulVec, dotProduct, norm_mul] using
          norm_sum_le univ (fun b => X a b * v.ofLp b)
      have hsq1 : ‖(X *ᵥ v.ofLp) a‖ ^ 2 ≤ (∑ b : Fin (r + 1), ‖X a b‖ * ‖v.ofLp b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hcs := sum_mul_sq_le_sq_mul_sq univ (fun b => ‖X a b‖) (fun b => ‖v.ofLp b‖)
      rw [hv_sq, mul_one] at hcs
      refine hsq1.trans (hcs.trans ?_)
      calc ∑ b : Fin (r + 1), ‖X a b‖ ^ 2
          ≤ ∑ _b : Fin (r + 1), Bnd ^ 2 :=
            sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (hX a b) 2
        _ = ((r + 1 : ℕ) : ℝ) * Bnd ^ 2 := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ a : Fin (r + 1), ‖(X *ᵥ v.ofLp) a‖ ^ 2
        ≤ ∑ _a : Fin (r + 1), ((r + 1 : ℕ) : ℝ) * Bnd ^ 2 := sum_le_sum fun a _ => hrow a
      _ = ((r + 1 : ℕ) : ℝ) ^ 2 * Bnd ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hcol0 : ∑ a : Fin (r + 1), ‖(M * U) a 0‖ ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * θ ^ 2 := by
    have hBu0 : B *ᵥ (u 0).ofLp = 0 := by
      rw [hu0_eq]
      exact LinearMap.mem_ker.mp hw₀_mem
    have hMU0 (a : Fin (r + 1)) : (M * U) a 0 = ((M - B) *ᵥ (u 0).ofLp) a := by
      have h1 : (M * U) a 0 = (M *ᵥ (u 0).ofLp) a := rfl
      rw [h1, sub_mulVec, Pi.sub_apply, hBu0, Pi.zero_apply, sub_zero]
    simp_rw [hMU0]
    exact hcs_vec (M - B) (u 0) (u.orthonormal.1 0) θ hθ0 (fun a b => hclean a b)
  have hcol_succ (c : Fin r) :
      ∑ a : Fin (r + 1), ‖(M * U) a c.succ‖ ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
    have hM_le1 (a b : Fin (r + 1)) : ‖M a b‖ ≤ 1 := by
      have hcast : (((f a).val : K) + ((g b).val : K) + 1) =
          (((f a).val + (g b).val + 1 : ℕ) : K) := by
        push_cast
        ring
      simp only [M, C, submatrix_apply, cauchyAddOne_apply, one_div, hcast, norm_inv,
        RCLike.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _)
    have h := hcs_vec M (u c.succ) (u.orthonormal.1 c.succ) 1 zero_le_one hM_le1
    rw [one_pow, mul_one] at h
    exact h
  have hdet_upper : ‖M.det‖ ≤ ((r + 1 : ℕ) : ℝ) ^ (r + 1) * θ := by
    have hhad : ‖(M * U).det‖ ^ 2 ≤ ∏ c : Fin (r + 1), ∑ a : Fin (r + 1), ‖(M * U) a c‖ ^ 2 := by
      simpa only [det_transpose, transpose_apply] using Matrix.hadamard_det_sq_le (M * U)ᵀ
    rw [hMU_det, Fin.prod_univ_succ] at hhad
    have htail : (∏ c : Fin r, ∑ a : Fin (r + 1), ‖(M * U) a c.succ‖ ^ 2) ≤
        (((r + 1 : ℕ) : ℝ) ^ 2) ^ r := by
      calc ∏ c : Fin r, ∑ a : Fin (r + 1), ‖(M * U) a c.succ‖ ^ 2
          ≤ ∏ _c : Fin r, ((r + 1 : ℕ) : ℝ) ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
              fun c _ => hcol_succ c
        _ = (((r + 1 : ℕ) : ℝ) ^ 2) ^ r := by
            simp only [prod_const, card_univ, Fintype.card_fin]
    have hsq_le : ‖M.det‖ ^ 2 ≤ (((r + 1 : ℕ) : ℝ) ^ (r + 1) * θ) ^ 2 := by
      refine hhad.trans ?_
      calc (∑ a : Fin (r + 1), ‖(M * U) a 0‖ ^ 2) *
            (∏ c : Fin r, ∑ a : Fin (r + 1), ‖(M * U) a c.succ‖ ^ 2)
          ≤ (((r + 1 : ℕ) : ℝ) ^ 2 * θ ^ 2) * (((r + 1 : ℕ) : ℝ) ^ 2) ^ r :=
            mul_le_mul hcol0 htail (prod_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
              (by positivity)
        _ = (((r + 1 : ℕ) : ℝ) ^ 2 * (((r + 1 : ℕ) : ℝ) ^ 2) ^ r) * θ ^ 2 := by ring
        _ = ((r + 1 : ℕ) : ℝ) ^ (2 + 2 * r) * θ ^ 2 := by rw [← pow_mul, ← pow_add]
        _ = (((r + 1 : ℕ) : ℝ) ^ (r + 1) * θ) ^ 2 := by
            rw [mul_pow, ← pow_mul, show 2 + 2 * r = (r + 1) * 2 by omega]
    have hrhs_nn : 0 ≤ ((r + 1 : ℕ) : ℝ) ^ (r + 1) * θ := by positivity
    nlinarith [norm_nonneg M.det]
  -- 3. Contradict `θ < cauchyNoiseMargin N r`.
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) ^ (r + 1) := by positivity
  have hmargin_lt :
      ((r + 1 : ℕ) : ℝ) ^ (r + 1) * θ <
        ((∏ k ∈ range r, ((k + 1).factorial : ℝ)) ^ 2) / ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2) := by
    have hm := mul_lt_mul_of_pos_left hθ hr1_pos
    dsimp only [cauchyNoiseMargin] at hm
    have hsimp : ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        (((∏ k ∈ range r, ((k + 1).factorial : ℝ)) ^ 2) /
          (((r + 1 : ℕ) : ℝ) ^ (r + 1) * ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2))) =
        ((∏ k ∈ range r, ((k + 1).factorial : ℝ)) ^ 2) / ((2 * N : ℕ) : ℝ) ^ ((r + 1) ^ 2) := by
      field_simp [hr1_pos.ne']
    rwa [hsimp] at hm
  linarith

/-- Perturbed Cauchy determinant + Hadamard inequality `(r, θ)`-rigidity lower bounds for
`cauchyAddOne K N` below `cauchyNoiseMargin N r`. -/
theorem cauchyAddOne_spikyApproxRigidity_ge {K : Type*} [RCLike K] {N r : ℕ} (hN : 1 ≤ N)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < cauchyNoiseMargin N r) :
    (r < N → (N - r) * (N / (r + 1)) ≤ spikyApproxRigidity (cauchyAddOne K N) r θ) ∧
    (1 ≤ r → 2 * r ≤ N → N ≤ 2 ^ r →
      (N : ℝ) ^ 2 / (8 * (r : ℝ)) * (Real.log ((N : ℝ) / (r : ℝ)) / Real.log 2) ≤
        (spikyApproxRigidity (cauchyAddOne K N) r θ : ℝ)) := by
  classical
  let C := cauchyAddOne K N
  obtain ⟨L, hL, hLs⟩ := exists_spikyApproxRigidity_eq C r θ
  let Sbad : Finset (Fin N × Fin N) := univ.filter fun p => θ < ‖C p.1 p.2 - L p.1 p.2‖
  have hSbad_eq : Sbad.card = spikyApproxRigidity C r θ := hLs
  have hno_disj (I J : Finset (Fin N)) (hI : I.card = r + 1) (hJ : J.card = r + 1) :
      ¬ Disjoint (I ×ˢ J) Sbad := by
    intro hdisj
    let f : Fin (r + 1) → Fin N := Subtype.val ∘ (I.equivFinOfCardEq hI).symm
    let g : Fin (r + 1) → Fin N := Subtype.val ∘ (J.equivFinOfCardEq hJ).symm
    have hf : Function.Injective f := Subtype.val_injective.comp (Equiv.injective _)
    have hg : Function.Injective g := Subtype.val_injective.comp (Equiv.injective _)
    refine cauchyAddOne_no_clean_submatrix hN hθ0 hθ hL hf hg fun a b => ?_
    by_contra hgt
    have hp_prod : (f a, g b) ∈ I ×ˢ J :=
      mem_product.mpr ⟨((I.equivFinOfCardEq hI).symm a).property,
        ((J.equivFinOfCardEq hJ).symm b).property⟩
    have hp_bad : (f a, g b) ∈ Sbad := mem_filter.mpr ⟨mem_univ _, not_le.mp hgt⟩
    exact disjoint_left.mp hdisj hp_prod hp_bad
  refine ⟨?_, ?_⟩
  · intro hrN
    rw [← hSbad_eq]
    let q := N / (r + 1)
    let Jblock (t : ℕ) : Finset (Fin N) :=
      univ.filter fun j : Fin N => t * (r + 1) ≤ j.val ∧ j.val < (t + 1) * (r + 1)
    have hJcard {t : ℕ} (ht : t < q) : (Jblock t).card = r + 1 := by
      have hbound : (t + 1) * (r + 1) ≤ N :=
        (Nat.mul_le_mul_right (r + 1) (Nat.succ_le_of_lt ht)).trans (Nat.div_mul_le_self N (r + 1))
      have hstep : t * (r + 1) + (r + 1) = (t + 1) * (r + 1) := by ring
      let emb : Fin (r + 1) ↪ Fin N :=
        ⟨fun k => ⟨t * (r + 1) + k.val, by have := k.isLt; omega⟩, fun a b h => Fin.ext (by
          have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
      have hemb_val (k : Fin (r + 1)) : (emb k).val = t * (r + 1) + k.val := rfl
      have heq : Jblock t = univ.map emb := by
        ext j
        simp only [Jblock, mem_filter, mem_univ, true_and, mem_map]
        refine ⟨fun ⟨h1, h2⟩ => ⟨⟨j.val - t * (r + 1), by omega⟩,
            Fin.ext (by rw [hemb_val]; dsimp only; omega)⟩, ?_⟩
        rintro ⟨k, rfl⟩
        have hk_lt := k.isLt
        rw [hemb_val]
        exact ⟨by omega, by omega⟩
      rw [heq, card_map, card_univ, Fintype.card_fin]
    have hblock_spikes {t : ℕ} (ht : t < q) :
        N - r ≤ (Sbad.filter fun p => p.2 ∈ Jblock t).card := by
      let Iclean : Finset (Fin N) := univ.filter fun i : Fin N => ∀ j ∈ Jblock t, (i, j) ∉ Sbad
      have hIclean_le : Iclean.card ≤ r := by
        by_contra hgt
        obtain ⟨I', hI'sub, hI'card⟩ := exists_subset_card_eq (s := Iclean) (n := r + 1) (by omega)
        refine hno_disj I' (Jblock t) hI'card (hJcard ht) (disjoint_left.mpr fun p hp hbad => ?_)
        rw [mem_product] at hp
        exact (mem_filter.mp (hI'sub hp.1)).2 p.2 hp.2 hbad
      let Idirt : Finset (Fin N) := Icleanᶜ
      have hIdirt_ge : N - r ≤ Idirt.card := by
        have hc := card_compl_add_card Iclean
        rw [Fintype.card_fin] at hc
        dsimp only [Idirt]
        omega
      have hinj : Idirt.card ≤ (Sbad.filter fun p => p.2 ∈ Jblock t).card := by
        have hmap : Idirt ⊆ (Sbad.filter fun p => p.2 ∈ Jblock t).image Prod.fst := by
          intro i hi
          have hnot : ¬ ∀ j ∈ Jblock t, (i, j) ∉ Sbad := by
            simpa only [Idirt, Iclean, mem_compl, mem_filter, mem_univ, true_and] using hi
          push Not at hnot
          obtain ⟨j, hj, hbad⟩ := hnot
          exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨hbad, hj⟩, rfl⟩
        exact (card_le_card hmap).trans card_image_le
      exact hIdirt_ge.trans hinj
    have hdisj_blocks : (range q : Set ℕ).PairwiseDisjoint
        (fun t => Sbad.filter fun p => p.2 ∈ Jblock t) := by
      intro t₁ ht₁ t₂ ht₂ hne
      refine disjoint_left.mpr fun p hp1 hp2 => ?_
      have hj1 := (mem_filter.mp (mem_filter.mp hp1).2).2
      have hj2 := (mem_filter.mp (mem_filter.mp hp2).2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (t₁ + 1) * (r + 1) ≤ t₂ * (r + 1) := Nat.mul_le_mul_right _ hlt
        omega
      · have : (t₂ + 1) * (r + 1) ≤ t₁ * (r + 1) := Nat.mul_le_mul_right _ hgt
        omega
    have hsub_union : (range q).biUnion (fun t => Sbad.filter fun p => p.2 ∈ Jblock t) ⊆ Sbad :=
      biUnion_subset.mpr fun _ _ => filter_subset _ _
    calc (N - r) * q
        = ∑ _t ∈ range q, (N - r) := by simp only [sum_const, card_range, smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ range q, (Sbad.filter fun p => p.2 ∈ Jblock t).card :=
          sum_le_sum fun t ht => hblock_spikes (mem_range.mp ht)
      _ = ((range q).biUnion fun t => Sbad.filter fun p => p.2 ∈ Jblock t).card :=
          (card_biUnion hdisj_blocks).symm
      _ ≤ Sbad.card := card_le_card hsub_union
  · intro hr1 h2r hNpow
    rw [← hSbad_eq]
    have hn_bound : Fintype.card (Fin N) ≤ r * 2 ^ (r + 1) := by
      rw [Fintype.card_fin]
      calc N ≤ 2 ^ r := hNpow
        _ = 1 * 2 ^ r := (one_mul _).symm
        _ ≤ r * 2 ^ (r + 1) :=
            Nat.mul_le_mul hr1 (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))
    have hge :
        (Fintype.card (Fin N) : ℝ) * ((Fintype.card (Fin N) - r : ℕ) : ℝ) /
            (2 * ((r : ℝ) + 1)) * Real.logb 2 ((Fintype.card (Fin N) : ℝ) / (r : ℝ)) ≤
          (Sbad.card : ℝ) := by
      by_contra hlt
      obtain ⟨I, J, hI, hJ, hdisj⟩ :=
        Cslib.exists_disjoint_product_of_card_lt Sbad hr1 hn_bound (not_le.mp hlt)
      exact hno_disj I J hI hJ hdisj
    simp only [Fintype.card_fin, Real.logb] at hge
    refine le_trans ?_ hge
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hNr_ge1 : (1 : ℝ) ≤ (N : ℝ) / (r : ℝ) := (le_div_iff₀ hr_pos).mpr (by
      have : r ≤ N := by omega
      linarith [show (r : ℝ) ≤ (N : ℝ) by exact_mod_cast this])
    have hlog_nn : 0 ≤ Real.log ((N : ℝ) / (r : ℝ)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hNr_ge1) (Real.log_pos one_lt_two).le
    refine mul_le_mul_of_nonneg_right ?_ hlog_nn
    have hrN_le : r ≤ N := by omega
    have hNr_sub : (N : ℝ) / 2 ≤ ((N - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hrN_le]
      have h2rR : 2 * (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2r
      linarith
    have hden_le : 2 * ((r : ℝ) + 1) ≤ 4 * (r : ℝ) := by
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    calc (N : ℝ) ^ 2 / (8 * (r : ℝ))
        = (N : ℝ) * ((N : ℝ) / 2) / (4 * (r : ℝ)) := by ring
      _ ≤ (N : ℝ) * ((N - r : ℕ) : ℝ) / (4 * (r : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNr_sub (Nat.cast_nonneg N)) (by positivity)
      _ ≤ (N : ℝ) * ((N - r : ℕ) : ℝ) / (2 * ((r : ℝ) + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

/-! ### Section 3: Abel summation + Cauchy–Schwarz potential and approximate depth-`2` wires -/

private theorem log_div_le_sub_div_sqrt_mul {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    Real.log (a / b) ≤ (a - b) / Real.sqrt (a * b) := by
  have ha : 0 < a := hb.trans_le hba
  let x : ℝ := Real.sqrt (a / b)
  have hx_ge1 : 1 ≤ x := Real.one_le_sqrt.mpr ((one_le_div hb).mpr hba)
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  have hx_sq : x ^ 2 = a / b := Real.sq_sqrt (div_pos ha hb).le
  let u : ℝ := (x - 1 / x) / 2
  have hu_nn : 0 ≤ u := by
    have hinv : 1 / x ≤ 1 := div_le_one_of_le₀ hx_ge1 hx_pos.le
    dsimp only [u]; linarith
  have hx_le_quad : x ≤ 1 + u + u ^ 2 / 2 := by
    have hid : 1 + u + u ^ 2 / 2 - x = (x - 1) ^ 4 / (8 * x ^ 2) := by
      dsimp only [u]
      field_simp [hx_pos.ne']
      ring
    have hnn : 0 ≤ (x - 1) ^ 4 / (8 * x ^ 2) := by positivity
    linarith
  have hx_le_exp : x ≤ Real.exp u := hx_le_quad.trans (Real.quadratic_le_exp_of_nonneg hu_nn)
  have hlog_x : Real.log x ≤ u := (Real.log_le_log hx_pos hx_le_exp).trans_eq (Real.log_exp u)
  have hlog_ab : Real.log (a / b) = 2 * Real.log x := by
    rw [← hx_sq, Real.log_pow]; ring
  have hu_eq : 2 * u = (a - b) / Real.sqrt (a * b) := by
    dsimp only [u, x]
    rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    field_simp [hsa.ne', hsb.ne']
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  linarith

private theorem two_mul_log_le_self_of_pos {t : ℝ} (ht : 0 < t) : 2 * Real.log t ≤ t := by
  have h1 := Real.log_le_sub_one_of_pos (half_pos ht)
  rw [show t / 2 = t * 2⁻¹ by ring, Real.log_mul ht.ne' (by norm_num), Real.log_inv] at h1
  have hlog2 : Real.log 2 ≤ 1 := by
    have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_log (by norm_num) hexp).trans_eq (Real.log_exp 1)
  linarith

private theorem abel_potential_tele_sum {r₀ : ℕ} (w S : ℕ → ℝ)
    (hS_step : ∀ r, S r - S (r + 1) = (w r) ^ 2) :
    ∀ d : ℕ, (∀ r ∈ Ico r₀ (r₀ + d + 1), w r ≠ 0) →
      (∑ r ∈ Ico r₀ (r₀ + d), ((r + 1 : ℕ) : ℝ) * (w r - w (r + 1)) +
          ((r₀ + d + 1 : ℕ) : ℝ) * w (r₀ + d)) +
        (S r₀ / w r₀ +
          ∑ r ∈ Ico r₀ (r₀ + d), S (r + 1) * (1 / w (r + 1) - 1 / w r)) =
      ((r₀ : ℝ) * w r₀ + ∑ k ∈ Ico r₀ (r₀ + d + 1), w k) +
        (∑ k ∈ Ico r₀ (r₀ + d), w k + S (r₀ + d) / w (r₀ + d))
  | 0, _ => by
    simp only [add_zero, Ico_self, sum_empty, zero_add]
    rw [Nat.Ico_succ_singleton, sum_singleton]
    push_cast
    ring
  | d + 1, hw_ne => by
    have hw_prev : ∀ r ∈ Ico r₀ (r₀ + d + 1), w r ≠ 0 := fun r hr =>
      hw_ne r (mem_Ico.mpr ⟨(mem_Ico.mp hr).1, (mem_Ico.mp hr).2.trans (Nat.lt_succ_self _)⟩)
    have ih := abel_potential_tele_sum w S hS_step d hw_prev
    have hle1 : r₀ ≤ r₀ + d := Nat.le_add_right r₀ d
    have hle2 : r₀ ≤ r₀ + d + 1 := Nat.le_add_right r₀ (d + 1)
    rw [show r₀ + (d + 1) = r₀ + d + 1 by omega,
      show r₀ + d + 1 + 1 = (r₀ + d + 1) + 1 from rfl,
      sum_Ico_succ_top hle1, sum_Ico_succ_top hle1,
      sum_Ico_succ_top hle2, sum_Ico_succ_top hle1]
    rw [sum_Ico_succ_top hle1] at ih
    have hwn0 : w (r₀ + d) ≠ 0 := hw_ne (r₀ + d) (mem_Ico.mpr ⟨hle1, by omega⟩)
    have hwn1 : w (r₀ + d + 1) ≠ 0 := hw_ne (r₀ + d + 1) (mem_Ico.mpr ⟨hle2, by omega⟩)
    have hS_rel : S (r₀ + d) / w (r₀ + d) = w (r₀ + d) + S (r₀ + d + 1) / w (r₀ + d) := by
      have hs := hS_step (r₀ + d)
      have hseq : S (r₀ + d) = (w (r₀ + d)) ^ 2 + S (r₀ + d + 1) := by linarith
      rw [hseq, add_div, sq, mul_div_cancel_right₀ _ hwn0]
    have hfrac : S (r₀ + d + 1) * (1 / w (r₀ + d + 1) - 1 / w (r₀ + d)) =
        S (r₀ + d + 1) / w (r₀ + d + 1) - S (r₀ + d + 1) / w (r₀ + d) := by ring
    push_cast at ih ⊢
    linarith

private theorem log_tele_sum {r₀ : ℕ} (w : ℕ → ℝ) :
    ∀ d : ℕ, (∀ r ∈ Ico r₀ (r₀ + d + 1), 0 < w r) →
      ∑ r ∈ Ico r₀ (r₀ + d), Real.log (w r / w (r + 1)) = Real.log (w r₀ / w (r₀ + d))
  | 0, hw => by
    have h0 : 0 < w r₀ := hw r₀ (mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self _⟩)
    simp only [add_zero, Ico_self, sum_empty, div_self h0.ne', Real.log_one]
  | d + 1, hw => by
    have hw_prev : ∀ r ∈ Ico r₀ (r₀ + d + 1), 0 < w r := fun r hr =>
      hw r (mem_Ico.mpr ⟨(mem_Ico.mp hr).1, (mem_Ico.mp hr).2.trans (Nat.lt_succ_self _)⟩)
    have ih := log_tele_sum w d hw_prev
    have hle1 : r₀ ≤ r₀ + d := Nat.le_add_right r₀ d
    rw [show r₀ + (d + 1) = r₀ + d + 1 by omega, sum_Ico_succ_top hle1, ih]
    have hw0 : 0 < w r₀ := hw r₀ (mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hwd : 0 < w (r₀ + d) := hw (r₀ + d) (mem_Ico.mpr ⟨hle1, by omega⟩)
    have hwd1 : 0 < w (r₀ + d + 1) := hw (r₀ + d + 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [← Real.log_mul (div_pos hw0 hwd).ne' (div_pos hwd hwd1).ne']
    congr 1
    field_simp [hwd.ne', hwd1.ne']

private theorem antitone_tail_sq_sum_log_le_sum {M r₀ r₁ : ℕ} (hr₀ : 1 ≤ r₀) (hr₀₁ : r₀ < r₁)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hw_anti : Antitone w)
    (hw_zero : ∀ k, M ≤ k → w k = 0)
    (htail : ∀ r ∈ Ico r₀ r₁, C₀ / (r : ℝ) ≤ ∑ k ∈ Ico r M, (w k) ^ 2) :
    Real.sqrt C₀ * Real.log ((r₁ : ℝ) / (r₀ : ℝ)) ≤ ∑ k ∈ range M, w k := by
  let S (r : ℕ) : ℝ := ∑ k ∈ Ico r M, (w k) ^ 2
  have hrmem : r₁ - 1 ∈ Ico r₀ r₁ := mem_Ico.mpr ⟨by omega, by omega⟩
  have hSr1_pos : 0 < S (r₁ - 1) := by
    have hpos : 0 < C₀ / ((r₁ - 1 : ℕ) : ℝ) :=
      div_pos hC₀ (by exact_mod_cast (by omega : 0 < r₁ - 1))
    exact hpos.trans_le (htail (r₁ - 1) hrmem)
  have hr₁_le_M : r₁ ≤ M := by
    by_contra hgt
    have hemp : Ico (r₁ - 1) M = ∅ := Ico_eq_empty (by omega)
    dsimp only [S] at hSr1_pos
    rw [hemp, sum_empty] at hSr1_pos
    exact lt_irrefl 0 hSr1_pos
  have hwr1_pos : 0 < w (r₁ - 1) := by
    by_contra hle
    have hw0_tail : ∀ k ∈ Ico (r₁ - 1) M, (w k) ^ 2 = 0 := by
      intro k hk
      have hle_k : w k ≤ 0 := (hw_anti (mem_Ico.mp hk).1).trans (not_lt.mp hle)
      have hk0 : w k = 0 := le_antisymm hle_k (hw_nn k)
      rw [hk0, zero_pow two_ne_zero]
    dsimp only [S] at hSr1_pos
    rw [sum_eq_zero hw0_tail] at hSr1_pos
    exact lt_irrefl 0 hSr1_pos
  let d : ℕ := r₁ - 1 - r₀
  have hr₁_eq : r₁ = r₀ + d + 1 := by omega
  have hw_pos : ∀ r ∈ Ico r₀ (r₀ + d + 1), 0 < w r := by
    intro r hr
    have hle : r ≤ r₁ - 1 := by have := (mem_Ico.mp hr).2; omega
    exact hwr1_pos.trans_le (hw_anti hle)
  have hS_step (r : ℕ) : S r - S (r + 1) = (w r) ^ 2 := by
    dsimp only [S]
    by_cases hrM : r < M
    · rw [← sum_Ico_consecutive (f := fun k => (w k) ^ 2) (Nat.le_succ r) hrM,
        Nat.Ico_succ_singleton, sum_singleton]
      ring
    · have h1 : Ico r M = ∅ := Ico_eq_empty hrM
      have h2 : Ico (r + 1) M = ∅ := Ico_eq_empty (by omega)
      rw [h1, h2, sum_empty, sub_zero, hw_zero r (not_lt.mp hrM), zero_pow two_ne_zero]
  have htele := abel_potential_tele_sum w S hS_step d (fun r hr => (hw_pos r hr).ne')
  -- Upper bound the RHS of `htele` by `2 * ∑ k ∈ range M, w k`.
  have hRHS1 : (r₀ : ℝ) * w r₀ + ∑ k ∈ Ico r₀ (r₀ + d + 1), w k ≤ ∑ k ∈ range M, w k := by
    have hhead : (r₀ : ℝ) * w r₀ ≤ ∑ k ∈ Ico 0 r₀, w k := by
      calc (r₀ : ℝ) * w r₀ = ∑ _k ∈ Ico 0 r₀, w r₀ := by
            simp only [sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Ico 0 r₀, w k := sum_le_sum fun k hk => hw_anti (mem_Ico.mp hk).2.le
    have hjoin : ∑ k ∈ Ico 0 r₀, w k + ∑ k ∈ Ico r₀ (r₀ + d + 1), w k =
        ∑ k ∈ Ico 0 (r₀ + d + 1), w k :=
      sum_Ico_consecutive w (Nat.zero_le r₀) (by omega)
    have hsub : ∑ k ∈ Ico 0 (r₀ + d + 1), w k ≤ ∑ k ∈ range M, w k := by
      rw [range_eq_Ico]
      exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) fun k _ _ => hw_nn k
    linarith
  have hRHS2 : ∑ k ∈ Ico r₀ (r₀ + d), w k + S (r₀ + d) / w (r₀ + d) ≤ ∑ k ∈ range M, w k := by
    have hwn_pos : 0 < w (r₀ + d) := hw_pos (r₀ + d) (mem_Ico.mpr ⟨by omega, by omega⟩)
    have hStail : S (r₀ + d) / w (r₀ + d) ≤ ∑ k ∈ Ico (r₀ + d) M, w k := by
      dsimp only [S]
      rw [sum_div]
      refine sum_le_sum fun k hk => ?_
      rw [div_le_iff₀ hwn_pos, sq]
      exact mul_le_mul_of_nonneg_left (hw_anti (mem_Ico.mp hk).1) (hw_nn k)
    have hjoin : ∑ k ∈ Ico r₀ (r₀ + d), w k + ∑ k ∈ Ico (r₀ + d) M, w k =
        ∑ k ∈ Ico r₀ M, w k :=
      sum_Ico_consecutive w (Nat.le_add_right r₀ d) (by omega)
    have hsub : ∑ k ∈ Ico r₀ M, w k ≤ ∑ k ∈ range M, w k := by
      rw [range_eq_Ico]
      exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (Nat.zero_le r₀))
        fun k _ _ => hw_nn k
    linarith
  -- Lower bound the LHS of `htele` by `2 * √C₀ * Real.log (r₁ / r₀)`.
  have hpair_lb : ∀ r ∈ Ico r₀ (r₀ + d),
      2 * Real.sqrt C₀ * Real.log (w r / w (r + 1)) ≤
        ((r + 1 : ℕ) : ℝ) * (w r - w (r + 1)) + S (r + 1) * (1 / w (r + 1) - 1 / w r) := by
    intro r hr
    have hwr : 0 < w r :=
      hw_pos r (mem_Ico.mpr ⟨(mem_Ico.mp hr).1, by have := (mem_Ico.mp hr).2; omega⟩)
    have hwr1 : 0 < w (r + 1) :=
      hw_pos (r + 1) (mem_Ico.mpr ⟨by have := (mem_Ico.mp hr).1; omega,
        by have := (mem_Ico.mp hr).2; omega⟩)
    have hw_ge : w (r + 1) ≤ w r := hw_anti (Nat.le_succ r)
    have hSr1 : C₀ / ((r + 1 : ℕ) : ℝ) ≤ S (r + 1) :=
      htail (r + 1) (mem_Ico.mpr ⟨by have := (mem_Ico.mp hr).1; omega,
        by have := (mem_Ico.mp hr).2; omega⟩)
    have hdiff_frac : 1 / w (r + 1) - 1 / w r = (w r - w (r + 1)) / (w r * w (r + 1)) := by
      field_simp [hwr.ne', hwr1.ne']
    rw [hdiff_frac]
    have hsub_nn : 0 ≤ w r - w (r + 1) := sub_nonneg.mpr hw_ge
    have hamgm :
        2 * Real.sqrt C₀ / Real.sqrt (w r * w (r + 1)) ≤
          ((r + 1 : ℕ) : ℝ) + S (r + 1) / (w r * w (r + 1)) := by
      have h1 : C₀ / (((r + 1 : ℕ) : ℝ) * (w r * w (r + 1))) ≤ S (r + 1) / (w r * w (r + 1)) := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right hSr1 (by positivity)
      have ha_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hb_pos : 0 < Real.sqrt (w r * w (r + 1)) := Real.sqrt_pos.mpr (mul_pos hwr hwr1)
      have hsq_nn : 0 ≤ (Real.sqrt ((r + 1 : ℕ) : ℝ) -
          Real.sqrt C₀ / (Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt (w r * w (r + 1)))) ^ 2 :=
        sq_nonneg _
      have hexp_sq :
          (Real.sqrt ((r + 1 : ℕ) : ℝ) -
            Real.sqrt C₀ / (Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt (w r * w (r + 1)))) ^ 2 =
          ((r + 1 : ℕ) : ℝ) + C₀ / (((r + 1 : ℕ) : ℝ) * (w r * w (r + 1))) -
            2 * Real.sqrt C₀ / Real.sqrt (w r * w (r + 1)) := by
        have hsr : 0 < Real.sqrt ((r + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr ha_pos
        rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt ha_pos.le, Real.sq_sqrt hC₀.le,
          Real.sq_sqrt (mul_pos hwr hwr1).le]
        field_simp [hsr.ne', hb_pos.ne', ha_pos.ne', hwr.ne', hwr1.ne']
        ring
      linarith
    have hmul_amgm := mul_le_mul_of_nonneg_left hamgm hsub_nn
    have hlog_step := mul_le_mul_of_nonneg_left (log_div_le_sub_div_sqrt_mul hwr1 hw_ge)
      (by positivity : 0 ≤ 2 * Real.sqrt C₀)
    have hrew1 : (w r - w (r + 1)) * (2 * Real.sqrt C₀ / Real.sqrt (w r * w (r + 1))) =
        2 * Real.sqrt C₀ * ((w r - w (r + 1)) / Real.sqrt (w r * w (r + 1))) := by ring
    have hrew2 : (w r - w (r + 1)) * (((r + 1 : ℕ) : ℝ) + S (r + 1) / (w r * w (r + 1))) =
        ((r + 1 : ℕ) : ℝ) * (w r - w (r + 1)) +
          S (r + 1) * ((w r - w (r + 1)) / (w r * w (r + 1))) := by ring
    linarith
  have hsum_pairs :
      2 * Real.sqrt C₀ * Real.log (w r₀ / w (r₀ + d)) ≤
        ∑ r ∈ Ico r₀ (r₀ + d), (((r + 1 : ℕ) : ℝ) * (w r - w (r + 1)) +
          S (r + 1) * (1 / w (r + 1) - 1 / w r)) := by
    rw [← log_tele_sum w d hw_pos, mul_sum]
    exact sum_le_sum hpair_lb
  have hsc_pos : 0 < Real.sqrt C₀ := Real.sqrt_pos.mpr hC₀
  have hwr0_pos : 0 < w r₀ := hw_pos r₀ (mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have hwnd_pos : 0 < w (r₀ + d) := hw_pos (r₀ + d) (mem_Ico.mpr ⟨by omega, by omega⟩)
  let u_end : ℝ := ((r₀ + d + 1 : ℕ) : ℝ) * w (r₀ + d) / Real.sqrt C₀
  let v_end : ℝ := Real.sqrt C₀ / ((r₀ : ℝ) * w r₀)
  have hu_pos : 0 < u_end := by positivity
  have hv_pos : 0 < v_end := div_pos hsc_pos (mul_pos (by exact_mod_cast hr₀) hwr0_pos)
  have hend1 : 2 * Real.sqrt C₀ * Real.log u_end ≤ ((r₀ + d + 1 : ℕ) : ℝ) * w (r₀ + d) := by
    have h := mul_le_mul_of_nonneg_left (two_mul_log_le_self_of_pos hu_pos) hsc_pos.le
    have hsimp : Real.sqrt C₀ * u_end = ((r₀ + d + 1 : ℕ) : ℝ) * w (r₀ + d) := by
      dsimp only [u_end]; field_simp [hsc_pos.ne']
    linarith
  have hend2 : 2 * Real.sqrt C₀ * Real.log v_end ≤ S r₀ / w r₀ := by
    have hSr0 : C₀ / (r₀ : ℝ) ≤ S r₀ := htail r₀ (mem_Ico.mpr ⟨le_rfl, hr₀₁⟩)
    have h1 : C₀ / ((r₀ : ℝ) * w r₀) ≤ S r₀ / w r₀ := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hSr0 hwr0_pos.le
    have h := mul_le_mul_of_nonneg_left (two_mul_log_le_self_of_pos hv_pos) hsc_pos.le
    have hsimp : Real.sqrt C₀ * v_end = C₀ / ((r₀ : ℝ) * w r₀) := by
      dsimp only [v_end]
      have hr0_ne : (r₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : r₀ ≠ 0)
      field_simp [hr0_ne, hwr0_pos.ne']
      rw [Real.sq_sqrt hC₀.le]
    linarith
  have hlog_prod :
      Real.log (w r₀ / w (r₀ + d)) + Real.log u_end + Real.log v_end =
        Real.log ((r₁ : ℝ) / (r₀ : ℝ)) := by
    have hw_div_pos : 0 < w r₀ / w (r₀ + d) := div_pos hwr0_pos hwnd_pos
    rw [← Real.log_mul hw_div_pos.ne' hu_pos.ne',
      ← Real.log_mul (mul_pos hw_div_pos hu_pos).ne' hv_pos.ne']
    congr 1
    dsimp only [u_end, v_end]
    have hr0_ne : (r₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : r₀ ≠ 0)
    rw [← hr₁_eq]
    field_simp [hwr0_pos.ne', hwnd_pos.ne', hsc_pos.ne', hr0_ne]
  rw [sum_add_distrib] at hsum_pairs
  have hLHS_total :
      2 * Real.sqrt C₀ * Real.log ((r₁ : ℝ) / (r₀ : ℝ)) ≤
        (∑ r ∈ Ico r₀ (r₀ + d), ((r + 1 : ℕ) : ℝ) * (w r - w (r + 1)) +
            ((r₀ + d + 1 : ℕ) : ℝ) * w (r₀ + d)) +
          (S r₀ / w r₀ +
            ∑ r ∈ Ico r₀ (r₀ + d), S (r + 1) * (1 / w (r + 1) - 1 / w r)) := by
    rw [← hlog_prod]
    linarith
  linarith

/-- Unbounded-weight `θ`-approximate depth-`2` factorization `A * B` wire lower bound from inverse-
rank `spikyApproxRigidity` lower bounds on `[r₀, r₁)`. -/
theorem approx_depthTwo_factor_wires_ge_of_spikyApproxRigidity {K : Type*} [RCLike K]
    {N M r₀ r₁ : ℕ} (hr₀ : 1 ≤ r₀) {C₀ θ : ℝ} (H : Matrix (Fin N) (Fin N) K)
    (A : Matrix (Fin N) (Fin M) K) (B : Matrix (Fin M) (Fin N) K)
    (happrox : ∀ i j, ‖H i j - (A * B) i j‖ ≤ θ)
    (hrig : ∀ r ∈ Ico r₀ r₁, C₀ / (r : ℝ) ≤ (spikyApproxRigidity H r θ : ℝ)) :
    2 * Real.sqrt C₀ * Real.log ((r₁ : ℝ) / (r₀ : ℝ)) ≤
      ((diffCount A 0 + diffCount B 0 : ℕ) : ℝ) := by
  classical
  by_cases hC₀ : C₀ ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hC₀, mul_zero, zero_mul]
    positivity
  push Not at hC₀
  rcases le_or_gt r₁ r₀ with hr₁₀ | hr₀₁
  · rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁_pos
    · simp only [Nat.cast_zero, zero_div, Real.log_zero, mul_zero]
      positivity
    · have hlog_le0 : Real.log ((r₁ : ℝ) / (r₀ : ℝ)) ≤ 0 := by
        have hpos : 0 < (r₁ : ℝ) / (r₀ : ℝ) := by
          have : 0 < r₀ := by omega
          positivity
        have hle1 : (r₁ : ℝ) / (r₀ : ℝ) ≤ 1 :=
          (div_le_one (by exact_mod_cast (by omega : 0 < r₀))).mpr (by exact_mod_cast hr₁₀)
        exact Real.log_nonpos hpos.le hle1
      have hmul_le0 : 2 * Real.sqrt C₀ * Real.log ((r₁ : ℝ) / (r₀ : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_le0
      exact hmul_le0.trans (Nat.cast_nonneg _)
  let u (m : Fin M) : ℕ := #(univ.filter fun i : Fin N => A i m ≠ 0)
  let v (m : Fin M) : ℕ := #(univ.filter fun j : Fin N => B m j ≠ 0)
  let area (m : Fin M) : ℕ := u m * v m
  have hdiffA : diffCount A 0 = ∑ m : Fin M, u m := by
    have htr : diffCount A 0 = diffCount Aᵀ 0 := by
      rw [diffCount_eq_card_filter, diffCount_eq_card_filter]
      refine card_bij (fun p _ => (p.2, p.1))
        (fun p hp => mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hp).2⟩)
        (fun p₁ _ p₂ _ h => Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
        (fun p hp => ⟨(p.2, p.1),
          mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hp).2⟩, rfl⟩)
    rw [htr, diffCount_eq_sum]
    rfl
  have hdiffB : diffCount B 0 = ∑ m : Fin M, v m := by
    rw [diffCount_eq_sum]
    rfl
  -- Sort middle indices in descending order of `area`.
  let σ : Equiv.Perm (Fin M) := Fin.revPerm.trans (Tuple.sort area)
  have hrev_anti : Antitone (Fin.revPerm : Fin M → Fin M) := fun _ _ h => Fin.rev_anti h
  have hσ_anti : Antitone (area ∘ σ) :=
    (Tuple.monotone_sort area).comp_antitone hrev_anti
  let w (k : ℕ) : ℝ := if hk : k < M then Real.sqrt ((area (σ ⟨k, hk⟩) : ℕ) : ℝ) else 0
  have hw_nn (k : ℕ) : 0 ≤ w k := by
    dsimp only [w]
    split_ifs <;> positivity
  have hw_zero (k : ℕ) (hk : M ≤ k) : w k = 0 := dite_eq_right (not_lt.mpr hk)
  have hw_anti : Antitone w := by
    intro a b hab
    dsimp only [w]
    split_ifs with hb ha ha
    · exact Real.sqrt_le_sqrt (by exact_mod_cast hσ_anti (Fin.mk_le_mk.mpr hab))
    · exact absurd (hab.trans_lt hb) ha
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  -- Relate `2 * ∑ k ∈ range M, w k` to `diffCount A 0 + diffCount B 0` via AM-GM.
  have hw_sum_le : 2 * ∑ k ∈ range M, w k ≤ ((diffCount A 0 + diffCount B 0 : ℕ) : ℝ) := by
    have hrange : ∑ k ∈ range M, w k = ∑ t : Fin M, Real.sqrt ((area (σ t) : ℕ) : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range w]
      exact sum_congr rfl fun t _ => dite_eq_left t.isLt
    rw [hrange, Equiv.sum_comp σ (fun m => Real.sqrt ((area m : ℕ) : ℝ)), mul_sum, hdiffA, hdiffB,
      Nat.cast_add, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
    refine sum_le_sum fun m _ => ?_
    dsimp only [area]
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    have hsq : 0 ≤ (Real.sqrt (u m : ℝ) - Real.sqrt (v m : ℝ)) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    linarith
  -- Bound tail square sums of `w` from `spikyApproxRigidity`.
  have htail : ∀ r ∈ Ico r₀ r₁, C₀ / (r : ℝ) ≤ ∑ k ∈ Ico r M, (w k) ^ 2 := by
    intro r hr
    refine (hrig r hr).trans ?_
    let term (t : Fin M) : Matrix (Fin N) (Fin N) K :=
      vecMulVec (fun i => A i (σ t)) (fun j => B (σ t) j)
    have hAB_eq : A * B = ∑ t : Fin M, term t := by
      have h1 : A * B = ∑ m : Fin M, vecMulVec (fun i => A i m) (fun j => B m j) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
      rw [h1, ← Equiv.sum_comp σ (fun m => vecMulVec (fun i => A i m) (fun j => B m j))]
    let Head : Finset (Fin M) := univ.filter fun t : Fin M => t.val < r
    let Tail : Finset (Fin M) := univ.filter fun t : Fin M => ¬t.val < r
    let Lr : Matrix (Fin N) (Fin N) K := ∑ t ∈ Head, term t
    let Er : Matrix (Fin N) (Fin N) K := ∑ t ∈ Tail, term t
    have hsplit : A * B = Lr + Er := by
      rw [hAB_eq, ← sum_filter_add_sum_filter_not univ (fun t : Fin M => t.val < r)]
    have hLr_rank : Lr.rank ≤ r := by
      calc Lr.rank
          ≤ ∑ t ∈ Head, (term t).rank := Matrix.rank_finset_sum_le Head term
        _ ≤ ∑ _t ∈ Head, 1 := sum_le_sum fun t _ => Matrix.rank_vecMulVec_le _ _
        _ = Head.card := by simp only [sum_const, smul_eq_mul, mul_one]
        _ = min M r := Fin.card_filter_val_lt
        _ ≤ r := min_le_right M r
    have herr_le_tail : spikyApproxErrorCount H Lr θ ≤ ∑ t ∈ Tail, area (σ t) := by
      let Sbad : Finset (Fin N × Fin N) := univ.filter fun p => θ < ‖H p.1 p.2 - Lr p.1 p.2‖
      let Supp (t : Fin M) : Finset (Fin N × Fin N) :=
        (univ.filter fun i : Fin N => A i (σ t) ≠ 0) ×ˢ
          (univ.filter fun j : Fin N => B (σ t) j ≠ 0)
      have hSbad_sub : Sbad ⊆ Tail.biUnion Supp := by
        intro p hp
        have hgt : θ < ‖H p.1 p.2 - Lr p.1 p.2‖ := (mem_filter.mp hp).2
        have hEr_ne : Er p.1 p.2 ≠ 0 := by
          intro h0
          have heq : Lr p.1 p.2 = (A * B) p.1 p.2 := by
            rw [hsplit, Matrix.add_apply, h0, add_zero]
          rw [heq] at hgt
          exact not_le.mpr hgt (happrox p.1 p.2)
        have hsum_ne : ∑ t ∈ Tail, term t p.1 p.2 ≠ 0 := by
          simpa only [Er, Matrix.sum_apply] using hEr_ne
        obtain ⟨t, ht, ht_ne⟩ := exists_ne_zero_of_sum_ne_zero hsum_ne
        simp only [term, vecMulVec_apply, mul_ne_zero_iff] at ht_ne
        exact mem_biUnion.mpr ⟨t, ht,
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht_ne.1⟩,
            mem_filter.mpr ⟨mem_univ _, ht_ne.2⟩⟩⟩
      calc spikyApproxErrorCount H Lr θ
          = Sbad.card := rfl
        _ ≤ (Tail.biUnion Supp).card := card_le_card hSbad_sub
        _ ≤ ∑ t ∈ Tail, (Supp t).card := card_biUnion_le
        _ = ∑ t ∈ Tail, area (σ t) := sum_congr rfl fun t _ => card_product _ _
    have hrig_le : spikyApproxRigidity H r θ ≤ ∑ t ∈ Tail, area (σ t) :=
      (spikyApproxRigidity_le hLr_rank).trans herr_le_tail
    have hsum_eq : ((∑ t ∈ Tail, area (σ t) : ℕ) : ℝ) = ∑ k ∈ Ico r M, (w k) ^ 2 := by
      rw [Nat.cast_sum]
      by_cases hrM : r < M
      · refine sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
        · intro t ht
          exact mem_Ico.mpr ⟨not_lt.mp (mem_filter.mp ht).2, t.isLt⟩
        · intro t₁ _ t₂ _ h
          exact Fin.ext h
        · intro k hk
          exact ⟨⟨k, (mem_Ico.mp hk).2⟩,
            mem_filter.mpr ⟨mem_univ _, not_lt.mpr (mem_Ico.mp hk).1⟩, rfl⟩
        · intro t _
          dsimp only [w]
          rw [dite_eq_left t.isLt, Real.sq_sqrt (Nat.cast_nonneg _)]
      · have hTail_emp : Tail = ∅ := by
          ext t
          simp only [Tail, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_not]
          exact t.isLt.trans_le (not_lt.mp hrM)
        rw [hTail_emp, Ico_eq_empty hrM, sum_empty, sum_empty]
    rw [← hsum_eq]
    exact_mod_cast hrig_le
  have hlog_bound := antitone_tail_sq_sum_log_le_sum hr₀ hr₀₁ hC₀ w hw_nn hw_anti hw_zero htail
  linarith

/-- Unbounded-weight `θ`-approximate depth-`2` factorization `A * B + S` (with direct skip wires
`S`) wire lower bound from inverse-rank `spikyApproxRigidity` lower bounds on `[r₀, r₁)`. -/
theorem approx_depthTwo_skip_wires_ge_of_spikyApproxRigidity {K : Type*} [RCLike K]
    {N M r₀ r₁ : ℕ} (hr₀ : 1 ≤ r₀) (hr : r₀ ≤ r₁) {C₀ θ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (H S : Matrix (Fin N) (Fin N) K)
    (A : Matrix (Fin N) (Fin M) K) (B : Matrix (Fin M) (Fin N) K)
    (happrox : ∀ i j, ‖H i j - (A * B + S) i j‖ ≤ θ)
    (hrig : ∀ r ∈ Ico r₀ r₁, C₀ / (r : ℝ) ≤ (spikyApproxRigidity H r θ : ℝ)) :
    min (ε * C₀ / (r₁ : ℝ))
      (2 * Real.sqrt (1 - ε) * Real.sqrt C₀ * Real.log ((r₁ : ℝ) / (r₀ : ℝ))) ≤
      ((diffCount S 0 + diffCount A 0 + diffCount B 0 : ℕ) : ℝ) := by
  classical
  by_cases hskip : ε * C₀ / (r₁ : ℝ) ≤ (diffCount S 0 : ℝ)
  · have hle_nat : diffCount S 0 ≤ diffCount S 0 + diffCount A 0 + diffCount B 0 := by omega
    exact (min_le_left _ _).trans (hskip.trans (by exact_mod_cast hle_nat))
  · push Not at hskip
    have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast (hr₀.trans hr)
    have hC₀_pos : 0 < C₀ := by
      have hpos : 0 < ε * C₀ / (r₁ : ℝ) := (Nat.cast_nonneg (diffCount S 0)).trans_lt hskip
      have hmul_pos : 0 < ε * C₀ := (div_pos_iff_of_pos_right hr₁_pos).mp hpos
      exact pos_of_mul_pos_right hmul_pos hε0.le
    let H' : Matrix (Fin N) (Fin N) K := H - S
    have happrox' (i j : Fin N) : ‖H' i j - (A * B) i j‖ ≤ θ := by
      have heq : H' i j - (A * B) i j = H i j - (A * B + S) i j := by
        simp only [H', Matrix.sub_apply, Matrix.add_apply]; ring
      rw [heq]
      exact happrox i j
    have hrig' : ∀ r ∈ Ico r₀ r₁,
        ((1 - ε) * C₀) / (r : ℝ) ≤ (spikyApproxRigidity H' r θ : ℝ) := by
      intro r hr_mem
      obtain ⟨L, hL, hLs⟩ := exists_spikyApproxRigidity_eq H' r θ
      have hsub_spikes :
          spikyApproxErrorCount H L θ ≤ spikyApproxErrorCount H' L θ + diffCount S 0 := by
        rw [diffCount_eq_card_filter]
        let E_H := univ.filter fun p : Fin N × Fin N => θ < ‖H p.1 p.2 - L p.1 p.2‖
        let E_H' := univ.filter fun p : Fin N × Fin N => θ < ‖H' p.1 p.2 - L p.1 p.2‖
        let E_S := univ.filter fun p : Fin N × Fin N => S p.1 p.2 ≠ (0 : Matrix _ _ K) p.1 p.2
        have hsub : E_H ⊆ E_H' ∪ E_S := by
          intro p hp
          by_cases hSp : S p.1 p.2 = 0
          · refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ p, ?_⟩))
            simpa only [H', Matrix.sub_apply, hSp, sub_zero] using (mem_filter.mp hp).2
          · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ p, by simpa using hSp⟩))
        exact (card_le_card hsub).trans (card_union_le E_H' E_S)
      have hrig_add : spikyApproxRigidity H r θ ≤ spikyApproxRigidity H' r θ + diffCount S 0 := by
        rw [← hLs]
        exact (spikyApproxRigidity_le hL).trans hsub_spikes
      have hrig_addR :
          (spikyApproxRigidity H r θ : ℝ) ≤
            (spikyApproxRigidity H' r θ : ℝ) + (diffCount S 0 : ℝ) := by
        exact_mod_cast hrig_add
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (hr₀.trans (mem_Ico.mp hr_mem).1)
      have hr_le_r₁ : (r : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (mem_Ico.mp hr_mem).2.le
      have hskip_r : (diffCount S 0 : ℝ) ≤ ε * C₀ / (r : ℝ) :=
        hskip.le.trans (div_le_div_of_nonneg_left (by positivity) hr_pos hr_le_r₁)
      have hH_lb := hrig r hr_mem
      have hdiff_div : (1 - ε) * C₀ / (r : ℝ) = C₀ / (r : ℝ) - ε * C₀ / (r : ℝ) := by ring
      linarith
    have hfac := approx_depthTwo_factor_wires_ge_of_spikyApproxRigidity hr₀ H' A B happrox' hrig'
    rw [Real.sqrt_mul (by linarith : 0 ≤ 1 - ε) C₀, ← mul_assoc] at hfac
    refine (min_le_right _ _).trans (hfac.trans ?_)
    have hle_nat :
        diffCount A 0 + diffCount B 0 ≤ diffCount S 0 + diffCount A 0 + diffCount B 0 := by
      omega
    exact_mod_cast hle_nat

/-- Unconditional `Ω(√(1 - θ²) N log N)` wire lower bound for unbounded-weight `θ`-approximate
depth-`2` decompositions `A * B + S` of any flat scaled-unitary `N × N` matrix over `[RCLike K]`. -/
theorem unitaryFlat_approx_depthTwo_wires_ge {K : Type*} [RCLike K] {N M : ℕ}
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {H S : Matrix (Fin N) (Fin N) K}
    (hunit : H.conjTranspose * H = (N : K) • 1) (hflat : ∀ i j, ‖H i j‖ = 1)
    (A : Matrix (Fin N) (Fin M) K) (B : Matrix (Fin M) (Fin N) K)
    (happrox : ∀ i j, ‖H i j - (A * B + S) i j‖ ≤ θ) :
    (1 / 2 : ℝ) * Real.sqrt (1 - θ ^ 2) * (N : ℝ) *
      Real.log ((⌊(1 - θ ^ 2) * (N : ℝ) / (8 * max 1 (Real.log (N : ℝ)))⌋₊ : ℕ) : ℝ) ≤
      ((diffCount S 0 + diffCount A 0 + diffCount B 0 : ℕ) : ℝ) := by
  set δ : ℝ := 1 - θ ^ 2
  have hθsq : θ ^ 2 < 1 := by nlinarith
  have hδ_pos : 0 < δ := by linarith
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; nlinarith [sq_nonneg θ]
  set r₁ : ℕ := ⌊δ * (N : ℝ) / (8 * max 1 (Real.log (N : ℝ)))⌋₊
  by_cases hr₁_lt2 : r₁ < 2
  · have hr₁_cases : r₁ = 0 ∨ r₁ = 1 := by omega
    rcases hr₁_cases with h0 | h1
    · rw [h0, Nat.cast_zero, Real.log_zero, mul_zero]; positivity
    · rw [h1, Nat.cast_one, Real.log_one, mul_zero]; positivity
  push Not at hr₁_lt2
  have hmax_ge1 : 1 ≤ max 1 (Real.log (N : ℝ)) := le_max_left 1 _
  have hr₁_le_frac : (r₁ : ℝ) ≤ δ * (N : ℝ) / (8 * max 1 (Real.log (N : ℝ))) :=
    Nat.floor_le (by positivity)
  have hr₁_le_δN8 : (r₁ : ℝ) ≤ δ * (N : ℝ) / 8 := by
    refine hr₁_le_frac.trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hδN_ge16 : 16 ≤ δ * (N : ℝ) := by
    have hr₁_ge2 : (2 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁_lt2
    linarith
  let C₀ : ℝ := (N : ℝ) ^ 2 * δ / 8
  have hrig_Ico : ∀ r ∈ Ico 1 r₁, C₀ / (r : ℝ) ≤ (spikyApproxRigidity H r θ : ℝ) := by
    intro r hr_mem
    have hr1 : 1 ≤ r := (mem_Ico.mp hr_mem).1
    have hrr₁ : r ≤ r₁ := (mem_Ico.mp hr_mem).2.le
    have hr_cond : 2 * (r : ℝ) + δ ≤ δ * (N : ℝ) := by
      have hrR : (r : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hrr₁
      linarith
    have hge := (unitaryFlat_spikyApproxRigidity_ge hθ0 hθ1 hunit hflat hr_cond).1
    refine le_trans ?_ hge
    have hrR_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hden : 4 * ((r : ℝ) + δ) ≤ 8 * (r : ℝ) := by linarith
    calc C₀ / (r : ℝ) = (N : ℝ) ^ 2 * δ / (8 * (r : ℝ)) := by dsimp only [C₀]; ring
      _ ≤ (N : ℝ) ^ 2 * δ / (4 * ((r : ℝ) + δ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hskip := approx_depthTwo_skip_wires_ge_of_spikyApproxRigidity le_rfl (by omega : 1 ≤ r₁)
    (ε := 1 / 2) (by norm_num) (by norm_num) H S A B happrox hrig_Ico
  refine le_trans ?_ hskip
  refine le_min ?_ ?_
  · -- First branch: `(1 / 2) * C₀ / r₁ ≥ (1 / 2) * N * max 1 (log N) ≥ target`.
    have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast (by omega : 0 < r₁)
    have hmax_pos : 0 < max 1 (Real.log (N : ℝ)) := by positivity
    have hmul_r₁ : 8 * max 1 (Real.log (N : ℝ)) * (r₁ : ℝ) ≤ δ * (N : ℝ) := by
      have h := (le_div_iff₀ (by positivity : 0 < 8 * max 1 (Real.log (N : ℝ)))).mp hr₁_le_frac
      linarith
    have hbranch1_ge : (1 / 2 : ℝ) * (N : ℝ) * max 1 (Real.log (N : ℝ)) ≤
        (1 / 2 : ℝ) * C₀ / (r₁ : ℝ) := by
      rw [le_div_iff₀ hr₁_pos]
      dsimp only [C₀]
      have hcoeff_nn : 0 ≤ (1 / 16 : ℝ) * (N : ℝ) := by positivity
      have hmulN := mul_le_mul_of_nonneg_left hmul_r₁ hcoeff_nn
      linarith
    have hr₁_le_N : (r₁ : ℝ) ≤ (N : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hlog_r₁_le : Real.log (r₁ : ℝ) ≤ max 1 (Real.log (N : ℝ)) :=
      (Real.log_le_log hr₁_pos hr₁_le_N).trans (le_max_right 1 _)
    have hlog_r₁_nn : 0 ≤ Real.log (r₁ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r₁))
    have hsqrt_le1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ_le1
    have htarget_le :
        (1 / 2 : ℝ) * Real.sqrt δ * (N : ℝ) * Real.log (r₁ : ℝ) ≤
          (1 / 2 : ℝ) * (N : ℝ) * max 1 (Real.log (N : ℝ)) := by
      calc (1 / 2 : ℝ) * Real.sqrt δ * (N : ℝ) * Real.log (r₁ : ℝ)
          ≤ (1 / 2 : ℝ) * 1 * (N : ℝ) * Real.log (r₁ : ℝ) := by
            gcongr
        _ = (1 / 2 : ℝ) * (N : ℝ) * Real.log (r₁ : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (N : ℝ) * max 1 (Real.log (N : ℝ)) := by gcongr
    exact htarget_le.trans hbranch1_ge
  · -- Second branch equals target identically.
    have hsqrt_eq : 2 * Real.sqrt (1 - 1 / 2) * Real.sqrt C₀ =
        (1 / 2 : ℝ) * Real.sqrt δ * (N : ℝ) := by
      dsimp only [C₀]
      rw [mul_assoc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_mul (by norm_num),
        show (1 / 2 : ℝ) * ((N : ℝ) ^ 2 * δ / 8) = ((N : ℝ) / 4) ^ 2 * δ by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    rw [hsqrt_eq, Nat.cast_one, div_one]

end Matrix
end
