/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.JohnsonLindenstrauss.Packing
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Larsen–Nelson optimal nonlinear Johnson–Lindenstrauss lower bound

This module proves the **Larsen–Nelson (FOCS 2017)** unconditional nonlinear lower bound for
Euclidean dimensionality reduction [LarsenNelson2017], matching the `O(ε⁻² log n)` upper bound in
`CslibFrontier/Probability/JohnsonLindenstrauss.lean` (`exists_linearMap_forall_norm_sq_mem_Icc`)
up to an explicit universal constant factor.

## Proof overview

1. **Hard point-set family (`hardPointSet`):**
   Fix `d₀ ≤ d`, sparsity `s = ⌊1 / (144 * ε ^ 2)⌋₊` (so `1 / √s ≥ 12 ε`), and query count
   `m = n / 2` with `1 + d₀ + m ≤ n`. Each tuple `S : Fin m → Finset (Fin d₀)` of `s`-subsets
   defines an `n`-point configuration in `EuclideanSpace ℝ (Fin d)` consisting of `0`, the first
   `d₀` standard basis vectors `eᵢ`, and the `m` unit sparse averages
   `yⱼ = (1 / √s) • ∑ i ∈ S j, eᵢ` (padded with `0` beyond index `1 + d₀ + m`).
2. **Polarization and internal-net rounding (`exists_net_separated_of_jl_embed`):**
   Given any (possibly nonlinear) map `f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k₀)`
   preserving all pairwise squared distances of `hardPointSet` within `[1 - ε, 1 + ε]`, translating
   by `f 0` yields vectors `aᵢ, vⱼ ∈ closedBall 0 √2` with `⟪aᵢ, vⱼ⟫ ≥ 10 ε` for `i ∈ S j` and
   `⟪aᵢ, vⱼ⟫ ≤ 2 ε` for `i ∉ S j`. Rounding each `aᵢ` to an internal `(ε / 2)`-net `T` of
   `closedBall 0 √2` (`exists_closedBall_internalNet`, size `≤ (10 / ε) ^ k₀`) yields
   `A : Fin d₀ → T` such that every `S j` is `(A, √2, 9 ε, 3 ε)`-separated (`IsSeparatedSubset`).
3. **Volume-packing vs. tuple counting (`exists_tuple_not_jl_embeddable`):**
   Choosing `r = (3 / 2) * ε * √(k₀ / log (16 * d₀ / s))` makes the ball-cap tail at margin `3 ε`
   equal `s / (16 * d₀)`, so `card_isSeparatedSubset_le` bounds the number of separated `s`-subsets
   for any fixed `A : Fin d₀ → T`. Comparing `|T| ^ d₀ * M ^ m` against `(d₀.choose s) ^ m` via
   `Cslib.div_pow_le_choose` and `Real.log (1 + y) ≤ y` yields a contradiction whenever
   `k₀ ≤ s * log (d₀ / s) / 10000` and `d₀ ≤ n / (100 * log (10 / ε))`, producing a single tuple
   `S` (hence a single `n`-point set `p`) with no `(1 ± ε)`-embedding into `ℝ ^ k₀`.
4. **Universal dimension lower bound via isometric padding:**
   Isometric zero-padding (`padEuclidean`, `norm_padEuclidean_sub`) rules out all `k ≤ k₀`
   simultaneously for the same point set `p`, giving `k₀ < k` for every (possibly nonlinear) map
   `f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)`.

## Main results

* `Cslib.Probability.exists_points_le_dim_of_forall_norm_sq_mem_Icc_param`: general parameterized
  Larsen–Nelson lower bound in arbitrary ambient dimension `d`.
* `Cslib.Probability.exists_points_le_dim_of_forall_norm_sq_mem_Icc`: optimal
  `Ω(ε⁻² log (ε² n))` nonlinear lower bound in `EuclideanSpace ℝ (Fin n)`.
* `Cslib.Probability.exists_points_le_dim_log_of_forall_norm_sq_mem_Icc`: optimal
  `Ω(ε⁻² log n)` nonlinear lower bound for `n ^ (-1 / 3) ≤ ε ≤ 1 / 24` and `exp 72 ≤ n`, directly
  matching `exists_linearMap_forall_norm_sq_mem_Icc`.

## References

* [K. G. Larsen and J. Nelson, *Optimality of the Johnson–Lindenstrauss
  Lemma*][LarsenNelson2017]
* [W. B. Johnson and J. Lindenstrauss, *Extensions of Lipschitz mappings into a Hilbert
  space*][JohnsonLindenstrauss1984]
-/

public section

namespace Cslib.Probability

open Finset Real
open scoped BigOperators RealInnerProductSpace

/-! ### Section 1: Hard point set and exact Euclidean distances -/

/-- Standard basis vector `e_i` embedded into `EuclideanSpace ℝ (Fin d)` for `i : Fin d₀`
(`d₀ ≤ d`). -/
private noncomputable def basisVec {d₀ d : ℕ} (_hd : d₀ ≤ d) (i : Fin d₀) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r : Fin d => if r.val = i.val then (1 : ℝ) else 0

/-- Sparse unit vector `(1 / √s) • ∑ i ∈ S, e_i` in `EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def sparseVec {d₀ d : ℕ} (_hd : d₀ ≤ d) (s : ℕ) (S : Finset (Fin d₀)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r : Fin d =>
    if hr : r.val < d₀ then if (⟨r.val, hr⟩ : Fin d₀) ∈ S then (Real.sqrt s)⁻¹ else 0 else 0

/-- The `n`-point hard configuration for a tuple `S : Fin m → Finset (Fin d₀)` (`1 + d₀ + m ≤ n`):
index `0` is `0`, indices `1, ..., d₀` are `basisVec hd i`, indices `1 + d₀, ..., d₀ + m` are
`sparseVec hd s (S j)`, and any remaining indices are `0`. -/
private noncomputable def hardPointSet {d₀ d m n : ℕ} (hd : d₀ ≤ d) (s : ℕ)
    (S : Fin m → Finset (Fin d₀)) (idx : Fin n) : EuclideanSpace ℝ (Fin d) :=
  if idx.val = 0 then 0
  else if h1 : idx.val - 1 < d₀ then basisVec hd ⟨idx.val - 1, h1⟩
  else if h2 : idx.val - 1 - d₀ < m then sparseVec hd s (S ⟨idx.val - 1 - d₀, h2⟩)
  else 0

private theorem norm_basisVec_sq {d₀ d : ℕ} (hd : d₀ ≤ d) (i : Fin d₀) :
    ‖basisVec hd i‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hi : (⟨i.val, lt_of_lt_of_le i.isLt hd⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) :=
    Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt hd⟩]
  · simp [basisVec]
  · intro r _ hr
    have hne : r.val ≠ i.val := fun h => hr (Fin.ext h)
    simp [basisVec, hne]
  · intro h
    exact (h hi).elim

private theorem norm_sparseVec_sq {d₀ d s : ℕ} (hd : d₀ ≤ d) (hs : 1 ≤ s)
    {S : Finset (Fin d₀)} (hS : S.card = s) :
    ‖sparseVec hd s S‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  let emb : Fin d₀ ↪ Fin d := Fin.castLEEmb hd
  have hsub : S.map emb ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    have hterm : ∀ i ∈ S, (sparseVec hd s S (emb i)) ^ 2 = ((s : ℝ))⁻¹ := by
      intro i hi
      simp only [sparseVec, emb, Fin.castLEEmb_apply, Fin.val_castLE, WithLp.ofLp_toLp,
        i.isLt, ↓reduceDIte, Fin.eta, hi, ↓reduceIte, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg s)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hS]
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_inv_cancel₀ hs0
  · intro r _ hr
    by_cases hlt : r.val < d₀
    · have hnot : (⟨r.val, hlt⟩ : Fin d₀) ∉ S := fun hmem =>
        hr (Finset.mem_map.mpr ⟨⟨r.val, hlt⟩, hmem, Fin.ext rfl⟩)
      simp [sparseVec, hlt, hnot]
    · simp [sparseVec, hlt]

private theorem inner_basisVec_sparseVec {d₀ d s : ℕ} (hd : d₀ ≤ d)
    (i : Fin d₀) (S : Finset (Fin d₀)) :
    ⟪basisVec hd i, sparseVec hd s S⟫ = if i ∈ S then (Real.sqrt s)⁻¹ else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  have hi : (⟨i.val, lt_of_lt_of_le i.isLt hd⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) :=
    Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt hd⟩]
  · simp [basisVec, sparseVec, i.isLt]
  · intro r _ hr
    have hne : r.val ≠ i.val := fun h => hr (Fin.ext h)
    simp [basisVec, hne]
  · intro h
    exact (h hi).elim

private theorem norm_basisVec_sub_sparseVec_sq {d₀ d s : ℕ} (hd : d₀ ≤ d) (hs : 1 ≤ s)
    (i : Fin d₀) {S : Finset (Fin d₀)} (hS : S.card = s) :
    ‖basisVec hd i - sparseVec hd s S‖ ^ 2 =
      if i ∈ S then 2 - 2 / Real.sqrt s else 2 := by
  rw [norm_sub_sq_real, norm_basisVec_sq hd i, norm_sparseVec_sq hd hs hS,
    inner_basisVec_sparseVec hd i S]
  by_cases hi : i ∈ S <;> simp [hi, div_eq_mul_inv] <;> ring

private theorem hardPointSet_zero {d₀ d m n : ℕ} (hd : d₀ ≤ d) (s : ℕ)
    (S : Fin m → Finset (Fin d₀)) (hn : 0 < n) :
    hardPointSet (n := n) hd s S ⟨0, hn⟩ = 0 := by
  simp [hardPointSet]

private theorem hardPointSet_basis {d₀ d m n : ℕ} (hd : d₀ ≤ d) (s : ℕ)
    (S : Fin m → Finset (Fin d₀)) (hn : 1 + d₀ + m ≤ n) (i : Fin d₀) :
    hardPointSet (n := n) hd s S ⟨1 + i.val, by omega⟩ = basisVec hd i := by
  simp [hardPointSet]

private theorem hardPointSet_sparse {d₀ d m n : ℕ} (hd : d₀ ≤ d) (s : ℕ)
    (S : Fin m → Finset (Fin d₀)) (hn : 1 + d₀ + m ≤ n) (j : Fin m) :
    hardPointSet (n := n) hd s S ⟨1 + d₀ + j.val, by omega⟩ = sparseVec hd s (S j) := by
  have h2 : ¬ (1 + d₀ + j.val - 1 < d₀) := by omega
  have h3 : 1 + d₀ + j.val - 1 - d₀ < m := by omega
  have hj : (⟨1 + d₀ + j.val - 1 - d₀, h3⟩ : Fin m) = j :=
    Fin.ext (show 1 + d₀ + j.val - 1 - d₀ = j.val by omega)
  simp [hardPointSet, h2, h3, hj]

/-! ### Section 2: Polarization and internal-net rounding -/

/-- If `hardPointSet hd s S` admits a `(1 ± ε)`-embedding into `EuclideanSpace ℝ (Fin k)`
(`0 < ε ≤ 1 / 24`, `s = ⌊1 / (144 * ε ^ 2)⌋₊`) and `T` is an internal `(ε / 2)`-net of
`closedBall 0 √2`, then some tuple `A : Fin d₀ → EuclideanSpace ℝ (Fin k)` taking values in `T`
separates every `S j` with parameters `(√2, 9 * ε, 3 * ε)`. -/
private theorem exists_net_separated_of_jl_embed {d₀ d m n k s : ℕ}
    (hd : d₀ ≤ d) (hn : 1 + d₀ + m ≤ n) (hs : 1 ≤ s)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24) (hseps : (s : ℝ) ≤ 1 / (144 * ε ^ 2))
    {S : Fin m → Finset (Fin d₀)} (hScard : ∀ j, (S j).card = s)
    {T : Finset (EuclideanSpace ℝ (Fin k))}
    (hTcov : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ Real.sqrt 2 → ∃ y ∈ T, ‖x - y‖ ≤ ε / 2)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (hf : ∀ p₁ p₂ : Fin n,
      ‖f (hardPointSet hd s S p₁) - f (hardPointSet hd s S p₂)‖ ^ 2 ∈
        Set.Icc ((1 - ε) * ‖hardPointSet hd s S p₁ - hardPointSet hd s S p₂‖ ^ 2)
          ((1 + ε) * ‖hardPointSet hd s S p₁ - hardPointSet hd s S p₂‖ ^ 2)) :
    ∃ A : Fin d₀ → EuclideanSpace ℝ (Fin k),
      (∀ i, A i ∈ T) ∧ ∀ j, IsSeparatedSubset A (Real.sqrt 2) (9 * ε) (3 * ε) (S j) := by
  have hn0 : 0 < n := by omega
  let p0 : Fin n := ⟨0, hn0⟩
  let pi : Fin d₀ → Fin n := fun i => ⟨1 + i.val, by omega⟩
  let pj : Fin m → Fin n := fun j => ⟨1 + d₀ + j.val, by omega⟩
  let a : Fin d₀ → EuclideanSpace ℝ (Fin k) :=
    fun i => f (hardPointSet hd s S (pi i)) - f (hardPointSet hd s S p0)
  let v : Fin m → EuclideanSpace ℝ (Fin k) :=
    fun j => f (hardPointSet hd s S (pj j)) - f (hardPointSet hd s S p0)
  have hunit (u : EuclideanSpace ℝ (Fin k)) (q : Fin n)
      (hu : u = f (hardPointSet hd s S q) - f (hardPointSet hd s S p0))
      (hq : ‖hardPointSet hd s S q‖ ^ 2 = 1) :
      (1 - ε ≤ ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ 1 + ε) ∧ ‖u‖ ≤ Real.sqrt 2 := by
    have hmem : 1 - ε ≤ ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ 1 + ε := by
      have h := hf q p0
      rw [hardPointSet_zero hd s S hn0, sub_zero, hq, mul_one, mul_one, Set.mem_Icc] at h
      rw [hu, hardPointSet_zero hd s S hn0]
      exact h
    refine ⟨hmem, ?_⟩
    rw [Real.le_sqrt (norm_nonneg _) (by norm_num)]
    linarith [hmem.2]
  have ha_unit (i : Fin d₀) :=
    hunit (a i) (pi i) rfl (by rw [hardPointSet_basis hd s S hn i, norm_basisVec_sq])
  have hv_unit (j : Fin m) :=
    hunit (v j) (pj j) rfl
      (by rw [hardPointSet_sparse hd s S hn j, norm_sparseVec_sq hd hs (hScard j)])
  have hsqrt_inv : 12 * ε ≤ 1 / Real.sqrt s := by
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hsqrt_le : Real.sqrt s ≤ 1 / (12 * ε) := by
      rw [Real.sqrt_le_left (by positivity)]
      calc (s : ℝ) ≤ 1 / (144 * ε ^ 2) := hseps
        _ = (1 / (12 * ε)) ^ 2 := by
          field_simp
          ring
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hs_pos)]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ 12 * ε)
    have hcancel : 12 * ε * (1 / (12 * ε)) = 1 := by field_simp
    linarith
  have hinner_diff (i : Fin d₀) (j : Fin m) :
      ‖a i‖ ^ 2 - 2 * ⟪a i, v j⟫ + ‖v j‖ ^ 2 ∈
        Set.Icc ((1 - ε) * if i ∈ S j then 2 - 2 / Real.sqrt s else 2)
          ((1 + ε) * if i ∈ S j then 2 - 2 / Real.sqrt s else 2) := by
    have hsub_eq : a i - v j =
        f (hardPointSet hd s S (pi i)) - f (hardPointSet hd s S (pj j)) := by
      simp only [a, v]
      abel
    have h := hf (pi i) (pj j)
    rw [← hsub_eq, hardPointSet_basis hd s S hn i, hardPointSet_sparse hd s S hn j,
      norm_basisVec_sub_sparseVec_sq hd hs i (hScard j), norm_sub_sq_real] at h
    exact h
  have hav_in (i : Fin d₀) (j : Fin m) (hi : i ∈ S j) : 10 * ε ≤ ⟪a i, v j⟫ := by
    have hdiff := (hinner_diff i j).2
    simp only [hi, ↓reduceIte] at hdiff
    have hdiv_eq : 2 / Real.sqrt s = 2 * (1 / Real.sqrt s) := by ring
    nlinarith [(ha_unit i).1.1, (hv_unit j).1.1, hdiff, hsqrt_inv, hdiv_eq]
  have hav_out (i : Fin d₀) (j : Fin m) (hi : i ∉ S j) : ⟪a i, v j⟫ ≤ 2 * ε := by
    have hdiff := (hinner_diff i j).1
    simp only [hi, ↓reduceIte] at hdiff
    linarith [(ha_unit i).1.2, (hv_unit j).1.2, hdiff]
  choose A hAT hAdist using fun i : Fin d₀ => hTcov (a i) (ha_unit i).2
  have hround (i : Fin d₀) (j : Fin m) : |⟪A i, v j⟫ - ⟪a i, v j⟫| ≤ ε := by
    rw [← inner_sub_left]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hdist : ‖A i - a i‖ ≤ ε / 2 := by simpa only [norm_sub_rev] using hAdist i
    have hmul : ‖A i - a i‖ * ‖v j‖ ≤ (ε / 2) * 2 :=
      mul_le_mul hdist ((hv_unit j).2.trans hsqrt2) (norm_nonneg _) (by positivity)
    exact (abs_real_inner_le_norm (A i - a i) (v j)).trans (by linarith)
  refine ⟨A, hAT, fun j => ⟨v j, (hv_unit j).2, fun i hi => ?_, fun i hi => ?_⟩⟩
  · linarith [(abs_le.mp (hround i j)).1, hav_in i j hi]
  · linarith [(abs_le.mp (hround i j)).2, hav_out i j hi]

/-! ### Section 3: Algebraic log-budget and tuple-counting contradiction -/

/-- Auxiliary bound on the net-size base: for `0 < ε ≤ 1 / 24`,
`1 + 2 * √2 / (ε / 2) ≤ 10 / ε`. -/
private theorem net_base_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24) :
    1 + 2 * Real.sqrt 2 / (ε / 2) ≤ 10 / ε := by
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1 : 1 + 2 * Real.sqrt 2 / (ε / 2) = (ε + 4 * Real.sqrt 2) / ε := by
    field_simp
    ring
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) hε0.le

/-- Positivity of `log (16 * d₀ / s)` when `exp 12 * s ≤ d₀`. -/
private theorem log_sixteen_mul_div_pos {d₀ s : ℕ} (hs : 0 < (s : ℝ))
    (hd₀ : Real.exp 12 * (s : ℝ) ≤ (d₀ : ℝ)) :
    0 < Real.log (16 * (d₀ : ℝ) / s) := by
  have hge : (1 : ℝ) < 16 * (d₀ : ℝ) / s := by
    have h1 : (1 : ℝ) ≤ (d₀ : ℝ) / s :=
      (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)).trans ((le_div_iff₀ hs).mpr hd₀)
    have hrew : 16 * (d₀ : ℝ) / s = 16 * ((d₀ : ℝ) / s) := by ring
    linarith
  exact Real.log_pos hge

/-- From `4 ≤ s` and `1 / (144 * ε ^ 2) < s + 1`, we get `1 < 180 * s * ε ^ 2`. -/
private theorem one_lt_one_eighty_mul_sq {s : ℕ} {ε : ℝ} (hs4 : 4 ≤ s) (hε0 : 0 < ε)
    (hseps_hi : 1 / (144 * ε ^ 2) < (s : ℝ) + 1) :
    1 < 180 * (s : ℝ) * ε ^ 2 := by
  have h54 : 1 / (144 * ε ^ 2) < (5 / 4 : ℝ) * s := by cast_linarith only [hs4, hseps_hi]
  have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 144 * ε ^ 2)).mp h54
  linarith

/-- Elementary logarithm bound for the volume-packing factor:
for `1 ≤ k`, `4 ≤ s`, `exp 12 * s ≤ d₀`, `0 < ε ≤ 1 / 24`,
`s = ⌊1 / (144 * ε ^ 2)⌋₊`, and `k ≤ s * log (d₀ / s) / 10000`,
with `r = (3 / 2) * ε * √(k / log (16 * d₀ / s))`, the log of the packing upper bound in
`card_isSeparatedSubset_le` is at most `(68 / 80) * s * log (d₀ / s)`. -/
private theorem log_packing_bound_le {d₀ k s : ℕ} {ε r : ℝ}
    (hk : 1 ≤ k) (hs4 : 4 ≤ s) (hε0 : 0 < ε) (hseps_hi : 1 / (144 * ε ^ 2) < (s : ℝ) + 1)
    (hd₀ : Real.exp 12 * (s : ℝ) ≤ (d₀ : ℝ))
    (hk_le : (k : ℝ) ≤ (s : ℝ) * Real.log ((d₀ : ℝ) / s) / 10000)
    (hr_def : r = (3 / 2) * ε * Real.sqrt ((k : ℝ) / Real.log (16 * (d₀ : ℝ) / s))) :
    Real.log (2 * (2 : ℝ) ^ (s + s / 4) * Real.exp ((s : ℝ) / 4) *
      (4 * (d₀ : ℝ) / s) ^ (s / 4) * ((Real.sqrt 2 + r) / r) ^ k) ≤
      (68 / 80 : ℝ) * (s : ℝ) * Real.log ((d₀ : ℝ) / s) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hd₀_rpos : (0 : ℝ) < d₀ := lt_of_lt_of_le (by positivity) hd₀
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hratio_ge : Real.exp 12 ≤ (d₀ : ℝ) / s := (le_div_iff₀ hs_pos).mpr hd₀
  set L : ℝ := Real.log ((d₀ : ℝ) / s) with hL_def
  have hL_ge : (12 : ℝ) ≤ L := by real_log [L, hratio_ge]
  have hL_pos : 0 < L := by linarith
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog16d : Real.log (16 * (d₀ : ℝ) / s) ≤ 2 * L := by real_log [L, hlog2, hL_ge]
  have hlog16d_pos : 0 < Real.log (16 * (d₀ : ℝ) / s) := log_sixteen_mul_div_pos hs_pos hd₀
  have hr_pos : 0 < r := by
    rw [hr_def]
    positivity
  -- Lower bound `ε` from `1 < 180 * s * ε ^ 2`: `1 / (14 * √s) ≤ ε`.
  have hε_lb : 1 / (14 * Real.sqrt s) ≤ ε := by
    have hsq : (1 / (14 * Real.sqrt s)) ^ 2 ≤ ε ^ 2 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hs_pos.le, div_le_iff₀ (by positivity)]
      nlinarith [one_lt_one_eighty_mul_sq hs4 hε0 hseps_hi]
    exact le_of_sq_le_sq hsq hε0.le
  -- Bound `k * log ((√2 + r) / r) ≤ k * (√2 / r) ≤ (1 / 5) * s * L`.
  have hk_term : (k : ℝ) * Real.log ((Real.sqrt 2 + r) / r) ≤ (1 / 5 : ℝ) * s * L := by
    have hlog_le : Real.log ((Real.sqrt 2 + r) / r) ≤ Real.sqrt 2 / r := by
      have h1 : (Real.sqrt 2 + r) / r = 1 + Real.sqrt 2 / r := by
        field_simp
        ring
      rw [h1]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.sqrt 2 / r)]
    have hr_lb : (3 / 28 : ℝ) * Real.sqrt ((k : ℝ) / (2 * s * L)) ≤ r := by
      rw [hr_def]
      have hsqrt_div : Real.sqrt ((k : ℝ) / (2 * L)) ≤
          Real.sqrt ((k : ℝ) / Real.log (16 * (d₀ : ℝ) / s)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hk_pos.le hlog16d_pos hlog16d)
      have hsqrt_split : Real.sqrt ((k : ℝ) / (2 * s * L)) =
          (1 / Real.sqrt s) * Real.sqrt ((k : ℝ) / (2 * L)) := by real_log
      rw [hsqrt_split]
      calc (3 / 28 : ℝ) * ((1 / Real.sqrt s) * Real.sqrt ((k : ℝ) / (2 * L)))
          = (3 / 2 : ℝ) * (1 / (14 * Real.sqrt s)) * Real.sqrt ((k : ℝ) / (2 * L)) := by
              field_simp
              ring
        _ ≤ (3 / 2 : ℝ) * ε * Real.sqrt ((k : ℝ) / Real.log (16 * (d₀ : ℝ) / s)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hε_lb (by norm_num)) hsqrt_div
              (Real.sqrt_nonneg _) (by positivity)
    have hdiv_ub : Real.sqrt 2 / r ≤ 20 * Real.sqrt ((s : ℝ) * L / k) := by
      calc Real.sqrt 2 / r
          ≤ Real.sqrt 2 / ((3 / 28 : ℝ) * Real.sqrt ((k : ℝ) / (2 * s * L))) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hr_lb
        _ = (56 / 3 : ℝ) * Real.sqrt ((s : ℝ) * L / k) := by real_log
        _ ≤ 20 * Real.sqrt ((s : ℝ) * L / k) := by
            nlinarith [Real.sqrt_nonneg ((s : ℝ) * L / k)]
    have hk_sqrt : (k : ℝ) * Real.sqrt ((s : ℝ) * L / k) ≤ (s : ℝ) * L / 100 := by
      real_log [hk_le]
    calc (k : ℝ) * Real.log ((Real.sqrt 2 + r) / r)
        ≤ (k : ℝ) * (Real.sqrt 2 / r) := mul_le_mul_of_nonneg_left hlog_le hk_pos.le
      _ ≤ (k : ℝ) * (20 * Real.sqrt ((s : ℝ) * L / k)) :=
          mul_le_mul_of_nonneg_left hdiv_ub hk_pos.le
      _ = 20 * ((k : ℝ) * Real.sqrt ((s : ℝ) * L / k)) := by ring
      _ ≤ 20 * ((s : ℝ) * L / 100) := by linarith
      _ = (1 / 5 : ℝ) * s * L := by ring
  -- Expand `Real.log` of the product and sum the bounds.
  have h4d_pos : 0 < 4 * (d₀ : ℝ) / s := by positivity
  have hRr_pos : 0 < (Real.sqrt 2 + r) / r := by positivity
  rw [Real.log_mul (by positivity) (pow_pos hRr_pos k).ne',
    Real.log_mul (by positivity) (pow_pos h4d_pos (s / 4)).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by norm_num) (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne',
    Real.log_pow, Real.log_exp, Real.log_pow, Real.log_pow]
  have hsdiv4_le : ((s / 4 : ℕ) : ℝ) ≤ (s : ℝ) / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast Nat.div_mul_le_self s 4
  have hlog4d : Real.log (4 * (d₀ : ℝ) / s) ≤ 2 + L := by real_log [L, hlog2]
  have h1 : (((s + s / 4 : ℕ) : ℝ)) * Real.log 2 ≤ (5 / 4 : ℝ) * s := by
    cast_nlinarith only [hsdiv4_le, hlog2]
  have h2 : ((s / 4 : ℕ) : ℝ) * Real.log (4 * (d₀ : ℝ) / s) ≤ (s : ℝ) / 4 * (2 + L) := by
    have hnn : 0 ≤ Real.log (4 * (d₀ : ℝ) / s) := Real.log_nonneg (by
      rw [mul_div_assoc]
      linarith [(Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)).trans hratio_ge])
    exact mul_le_mul hsdiv4_le hlog4d hnn (by positivity)
  have h3 : (s : ℝ) ≤ (s : ℝ) * L / 12 := by
    nlinarith [mul_le_mul_of_nonneg_left hL_ge hs_pos.le]
  cast_linarith only [hs4, hlog2, h1, h2, h3, hk_term]

/-- Core tuple-counting theorem: under the parameter conditions of Larsen–Nelson, there exists a
tuple `S : Fin m → Finset (Fin d₀)` of `s`-subsets whose `hardPointSet` admits **no**
`(1 ± ε)`-embedding into `EuclideanSpace ℝ (Fin k₀)`. -/
private theorem exists_tuple_not_jl_embeddable {d₀ d m n k₀ s : ℕ}
    (hd : d₀ ≤ d) (hn : 1 + d₀ + m ≤ n) (hm_pos : 0 < m)
    (hk₀ : 1 ≤ k₀) (hs4 : 4 ≤ s)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24)
    (hseps_lo : (s : ℝ) ≤ 1 / (144 * ε ^ 2))
    (hseps_hi : 1 / (144 * ε ^ 2) < (s : ℝ) + 1)
    (hd₀ : Real.exp 12 * (s : ℝ) ≤ (d₀ : ℝ))
    (hd₀_m : (d₀ : ℝ) * Real.log (10 / ε) ≤ (m : ℝ))
    (hk₀_le : (k₀ : ℝ) ≤ (s : ℝ) * Real.log ((d₀ : ℝ) / s) / 10000) :
    ∃ S : Fin m → Finset (Fin d₀),
      (∀ j, (S j).card = s) ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k₀),
        ¬ ∀ p₁ p₂ : Fin n,
          ‖f (hardPointSet hd s S p₁) - f (hardPointSet hd s S p₂)‖ ^ 2 ∈
            Set.Icc ((1 - ε) * ‖hardPointSet hd s S p₁ - hardPointSet hd s S p₂‖ ^ 2)
              ((1 + ε) * ‖hardPointSet hd s S p₁ - hardPointSet hd s S p₂‖ ^ 2) := by
  classical
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hsd : s ≤ d₀ := by
    exact_mod_cast (by nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)] : (s : ℝ) ≤ d₀)
  have hd₀_rpos : (0 : ℝ) < d₀ := lt_of_lt_of_le hs_pos (Nat.cast_le.mpr hsd)
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hk_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀
  set L : ℝ := Real.log ((d₀ : ℝ) / s) with hL_def
  have hL_ge : (12 : ℝ) ≤ L := by real_log [L, (le_div_iff₀ hs_pos).mpr hd₀]
  have hL_pos : 0 < L := by linarith
  -- Construct an internal `(ε / 2)`-net `T` of `closedBall 0 √2` in `ℝ ^ k₀`.
  obtain ⟨T, hTcard, hTnorm, hTcov⟩ :=
    exists_closedBall_internalNet k₀ (R := Real.sqrt 2) (δ := ε / 2)
      (Real.sqrt_nonneg 2) (by positivity)
  have hTcard_le : (T.card : ℝ) ≤ (10 / ε) ^ k₀ :=
    hTcard.trans (pow_le_pow_left₀ (by positivity) (net_base_le hε0 hε1) k₀)
  -- Suppose for contradiction that every tuple `S` of `s`-subsets admits a `(1 ± ε)`-embedding.
  by_contra hAll
  push Not at hAll
  set P : Finset (Finset (Fin d₀)) := Finset.powersetCard s (Finset.univ : Finset (Fin d₀))
  -- Total number of tuples `S : Fin m → Finset (Fin d₀)` with `S j ∈ P`.
  let Ω : Finset (Fin m → Finset (Fin d₀)) := Fintype.piFinset fun _ : Fin m => P
  have hΩ_card : Ω.card = (d₀.choose s) ^ m := by
    simp [Ω, P, Fintype.card_piFinset]
  -- Index set of all `A : Fin d₀ → EuclideanSpace ℝ (Fin k₀)` taking values in `T`.
  let Nets : Finset (Fin d₀ → EuclideanSpace ℝ (Fin k₀)) := Fintype.piFinset fun _ : Fin d₀ => T
  have hNets_card : Nets.card = T.card ^ d₀ := by simp [Nets, Fintype.card_piFinset]
  -- For each `A ∈ Nets`, let `Sep A` be the `Finset` of separated `s`-subsets.
  let Sep : (Fin d₀ → EuclideanSpace ℝ (Fin k₀)) → Finset (Finset (Fin d₀)) :=
    fun A => P.filter fun S₀ => IsSeparatedSubset A (Real.sqrt 2) (9 * ε) (3 * ε) S₀
  -- Every tuple `S ∈ Ω` lies in `Fintype.piFinset (fun _ => Sep A)` for some `A ∈ Nets`.
  have hΩ_sub : Ω ⊆ Nets.biUnion fun A => Fintype.piFinset fun _ : Fin m => Sep A := by
    intro S hS
    have hScard : ∀ j, (S j).card = s := fun j =>
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS j)).2
    obtain ⟨f, hf⟩ := hAll S hScard
    obtain ⟨A, hAT, hAsep⟩ :=
      exists_net_separated_of_jl_embed hd hn hs1 hε0 hε1 hseps_lo hScard hTcov f hf
    refine Finset.mem_biUnion.mpr ⟨A, Fintype.mem_piFinset.mpr hAT,
      Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mp hS j, hAsep j⟩⟩
  -- Apply `card_isSeparatedSubset_le` to every `A ∈ Nets`.
  set r : ℝ := (3 / 2) * ε * Real.sqrt ((k₀ : ℝ) / Real.log (16 * (d₀ : ℝ) / s)) with hr_def
  have hlog16d_pos : 0 < Real.log (16 * (d₀ : ℝ) / s) := log_sixteen_mul_div_pos hs_pos hd₀
  have hr_pos : 0 < r := by
    rw [hr_def]
    positivity
  set B : ℝ := 2 * (2 : ℝ) ^ (s + s / 4) * Real.exp ((s : ℝ) / 4) *
    (4 * (d₀ : ℝ) / s) ^ (s / 4) * ((Real.sqrt 2 + r) / r) ^ k₀ with hB_def
  have hB_pos : 0 < B := by positivity
  have hSep_le (A : Fin d₀ → EuclideanSpace ℝ (Fin k₀)) (hA : A ∈ Nets) :
      ((Sep A).card : ℝ) ≤ B := by
    have htail : Real.exp (-(k₀ : ℝ) * ((9 * ε - 3 * ε) / 2) ^ 2 /
        (2 * (Real.sqrt 2) ^ 2 * r ^ 2)) ≤ (s : ℝ) / (16 * d₀) := by
      have hexp_eq : -(k₀ : ℝ) * ((9 * ε - 3 * ε) / 2) ^ 2 /
          (2 * (Real.sqrt 2) ^ 2 * r ^ 2) = -Real.log (16 * (d₀ : ℝ) / s) := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hr_def, mul_pow, mul_pow,
          Real.sq_sqrt (by positivity)]
        field_simp
        ring
      rw [hexp_eq, Real.exp_neg,
        Real.exp_log (by positivity : (0 : ℝ) < 16 * (d₀ : ℝ) / s), inv_div]
    refine card_isSeparatedSubset_le hs1 hsd A (Real.sqrt_pos.mpr zero_lt_two)
      (fun i => hTnorm (A i) (Fintype.mem_piFinset.mp hA i))
      (Real.sqrt_nonneg 2) (by linarith) hr_pos htail fun S₀ hS₀ => ?_
    exact ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₀).1).2,
      (Finset.mem_filter.mp hS₀).2⟩
  -- Combine cardinality bounds: `(d₀.choose s) ^ m ≤ |Nets| * B ^ m`.
  have hcard_ineq : ((d₀.choose s : ℝ)) ^ m ≤ ((10 / ε) ^ k₀) ^ d₀ * B ^ m := by
    have h1 : (Ω.card : ℝ) ≤ ∑ A ∈ Nets, ((Sep A).card : ℝ) ^ m := by
      simpa only [Nat.cast_sum, Nat.cast_pow, Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] using
        (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hΩ_sub).trans Finset.card_biUnion_le)
    have h2 : ∑ A ∈ Nets, ((Sep A).card : ℝ) ^ m ≤ (Nets.card : ℝ) * B ^ m :=
      (Finset.sum_le_sum fun A hA =>
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hSep_le A hA) m).trans
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have h3 : (Nets.card : ℝ) ≤ ((10 / ε) ^ k₀) ^ d₀ := by
      simpa [hNets_card] using pow_le_pow_left₀ (Nat.cast_nonneg _) hTcard_le d₀
    rw [← Nat.cast_pow, ← hΩ_card]
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  -- Compare logarithms to obtain `m * s * L < m * s * L`.
  have hcomb : (((d₀ : ℝ) / s) ^ s) ^ m ≤ ((10 / ε) ^ k₀) ^ d₀ * B ^ m :=
    (pow_le_pow_left₀ (by positivity) (Cslib.div_pow_le_choose hsd) m).trans hcard_ineq
  have hlog_ineq := Real.log_le_log (by positivity) hcomb
  rw [Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (pow_pos hB_pos m).ne',
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_ineq
  have hlogB : Real.log B ≤ (68 / 80 : ℝ) * s * L :=
    log_packing_bound_le hk₀ hs4 hε0 hseps_hi hd₀ hk₀_le hr_def
  have hnet_term : (d₀ : ℝ) * ((k₀ : ℝ) * Real.log (10 / ε)) ≤ (1 / 10000 : ℝ) * m * s * L := by
    rw [mul_left_comm]
    linarith [mul_le_mul_of_nonneg_left hd₀_m hk_pos.le,
      mul_le_mul_of_nonneg_right hk₀_le hm_rpos.le]
  have hpack_term : (m : ℝ) * Real.log B ≤ (68 / 80 : ℝ) * m * s * L := by
    linarith [mul_le_mul_of_nonneg_left hlogB hm_rpos.le]
  have hmsL_pos : 0 < (m : ℝ) * ((s : ℝ) * L) := by positivity
  linarith

/-! ### Section 4: Public Larsen–Nelson nonlinear lower bounds -/

private theorem jl_sparsity_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24) :
    4 ≤ ⌊1 / (144 * ε ^ 2)⌋₊ ∧
      (⌊1 / (144 * ε ^ 2)⌋₊ : ℝ) ≤ 1 / (144 * ε ^ 2) ∧
      1 / (144 * ε ^ 2) < (⌊1 / (144 * ε ^ 2)⌋₊ : ℝ) + 1 := by
  have hs4 : (4 : ℝ) ≤ 1 / (144 * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact ⟨Nat.le_floor hs4, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

private theorem one_le_log_ten_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24) :
    1 ≤ Real.log (10 / ε) := by
  have h10_ge : (240 : ℝ) ≤ 10 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  real_log [(by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 10 / ε)]

/-- **Larsen–Nelson optimal nonlinear Johnson–Lindenstrauss lower bound (parameterized form)**
[LarsenNelson2017]: given ambient dimension `d`, point count `n`, and distortion `0 < ε ≤ 1 / 24`,
let `s = ⌊1 / (144 * ε ^ 2)⌋₊` and `d₀ = min d ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊`.
Whenever `1 + d₀ + n / 2 ≤ n` and `exp 12 * s ≤ d₀`, there exists a single `n`-point set
`p : Fin n → EuclideanSpace ℝ (Fin d)` such that **every** (possibly nonlinear) map
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)` preserving all pairwise squared
distances within `[1 - ε, 1 + ε]` satisfies
`Real.log ((d₀ : ℝ) / s) / (2 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ)`. -/
theorem exists_points_le_dim_of_forall_norm_sq_mem_Icc_param
    {d n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24)
    (hn : 1 + min d ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ + n / 2 ≤ n)
    (hd₀ : Real.exp 12 * (⌊1 / (144 * ε ^ 2)⌋₊ : ℝ) ≤
      ((min d ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ : ℕ) : ℝ)) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
      ∀ {k : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)),
        (∀ i j, ‖f (p i) - f (p j)‖ ^ 2 ∈
          Set.Icc ((1 - ε) * ‖p i - p j‖ ^ 2) ((1 + ε) * ‖p i - p j‖ ^ 2)) →
        Real.log (((min d ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ : ℕ) : ℝ) /
            (⌊1 / (144 * ε ^ 2)⌋₊ : ℝ)) /
          (2 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ) := by
  set s : ℕ := ⌊1 / (144 * ε ^ 2)⌋₊ with hs_def
  set d₀ : ℕ := min d ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ with hd₀_def
  set m : ℕ := n / 2 with hm_def
  have hd₀_le_d : d₀ ≤ d := Nat.min_le_left _ _
  obtain ⟨hs4, hseps_lo, hseps_hi⟩ := jl_sparsity_bounds hε0 hε1
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hlog10_pos : 0 < Real.log (10 / ε) := by linarith [one_le_log_ten_div hε0 hε1]
  have hd₀_ge4 : 4 ≤ d₀ := by
    have : (4 : ℝ) ≤ (d₀ : ℝ) := by
      cast_nlinarith only [hs4, hd₀, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)]
    exact_mod_cast this
  have hd₀_pos : 0 < d₀ := by omega
  have hn_ge4 : 4 ≤ n := by omega
  have hm_pos : 0 < m := by omega
  -- `d₀ * log (10 / ε) ≤ m`.
  have hd₀_m : (d₀ : ℝ) * Real.log (10 / ε) ≤ (m : ℝ) := by
    have hd₀_fl : (d₀ : ℝ) ≤ (n : ℝ) / (100 * Real.log (10 / ε)) :=
      (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le (by positivity))
    have hprod : (d₀ : ℝ) * Real.log (10 / ε) ≤ (n : ℝ) / 100 := by
      have hmul := mul_le_mul_of_nonneg_right hd₀_fl hlog10_pos.le
      have hrew : (n : ℝ) / (100 * Real.log (10 / ε)) * Real.log (10 / ε) = (n : ℝ) / 100 := by
        field_simp
      linarith
    have hm_lb : (n : ℝ) / 100 ≤ (m : ℝ) := by
      cast_linarith only [show n ≤ 3 * m by omega]
    exact hprod.trans hm_lb
  set L : ℝ := Real.log ((d₀ : ℝ) / s) with hL_def
  have hL_ge : (12 : ℝ) ≤ L := by real_log [L, hd₀]
  have hL_pos : 0 < L := by linarith
  -- Threshold bound: `L / (2 * 10^6 * ε^2) ≤ s * L / 10000`.
  have hthresh : L / (2 * 10 ^ 6 * ε ^ 2) ≤ (s : ℝ) * L / 10000 := by
    have hs_lb : 1 / (200 * ε ^ 2) ≤ (s : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [one_lt_one_eighty_mul_sq hs4 hε0 hseps_hi]
    calc L / (2 * 10 ^ 6 * ε ^ 2) = (1 / (200 * ε ^ 2)) * L / 10000 := by ring
      _ ≤ (s : ℝ) * L / 10000 := by gcongr
  set k₀ : ℕ := ⌊(s : ℝ) * L / 10000⌋₊ with hk₀_def
  by_cases hk₀_zero : k₀ = 0
  · -- When `k₀ = 0`, `s * L / 10000 < 1`, and any two distinct points rule out `k = 0`.
    have hlt1 : (s : ℝ) * L / 10000 < 1 := by
      have := Nat.lt_floor_add_one ((s : ℝ) * L / 10000)
      rw [← hk₀_def, hk₀_zero, Nat.cast_zero, zero_add] at this
      exact this
    let S₀ : Fin m → Finset (Fin d₀) := fun _ => ∅
    refine ⟨hardPointSet hd₀_le_d s S₀, fun {k} f hf => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exfalso
      let i1 : Fin n := ⟨1, by omega⟩
      let i0 : Fin n := ⟨0, by omega⟩
      have h01 := (hf i1 i0).1
      have hdist0 :
          ‖f (hardPointSet hd₀_le_d s S₀ i1) - f (hardPointSet hd₀_le_d s S₀ i0)‖ = 0 := by
        rw [Subsingleton.elim (f (hardPointSet hd₀_le_d s S₀ i1))
          (f (hardPointSet hd₀_le_d s S₀ i0)), sub_self, norm_zero]
      have h1eq : hardPointSet (n := n) hd₀_le_d s S₀ i1 = basisVec hd₀_le_d ⟨0, hd₀_pos⟩ :=
        hardPointSet_basis hd₀_le_d s S₀ hn ⟨0, hd₀_pos⟩
      have h0eq : hardPointSet (n := n) hd₀_le_d s S₀ i0 = 0 :=
        hardPointSet_zero hd₀_le_d s S₀ (by omega)
      rw [hdist0, zero_pow (by norm_num), h1eq, h0eq, sub_zero,
        norm_basisVec_sq hd₀_le_d ⟨0, hd₀_pos⟩, mul_one] at h01
      linarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      exact hthresh.trans (hlt1.le.trans hk1)
  · -- Main case `1 ≤ k₀`: `exists_tuple_not_jl_embeddable` produces `S`; isometric padding rules
    -- out every `k ≤ k₀`.
    have hk₀_pos : 1 ≤ k₀ := Nat.one_le_iff_ne_zero.mpr hk₀_zero
    have hk₀_le : (k₀ : ℝ) ≤ (s : ℝ) * L / 10000 := Nat.floor_le (by positivity)
    obtain ⟨S, _, hno⟩ := exists_tuple_not_jl_embeddable hd₀_le_d hn hm_pos hk₀_pos hs4 hε0 hε1
      hseps_lo hseps_hi hd₀ hd₀_m hk₀_le
    refine ⟨hardPointSet hd₀_le_d s S, fun {k} f hf => ?_⟩
    have hk_gt : k₀ < k := by
      by_contra hle
      push Not at hle
      refine hno (fun x => padEuclidean k₀ (f x)) fun p₁ p₂ => ?_
      simpa only [norm_padEuclidean_sub hle] using hf p₁ p₂
    have hk_ge : (s : ℝ) * L / 10000 ≤ (k : ℝ) := by
      cast_linarith only [Nat.lt_floor_add_one ((s : ℝ) * L / 10000), hk_gt]
    exact hthresh.trans hk_ge

/-- **Larsen–Nelson optimal nonlinear Johnson–Lindenstrauss lower bound (`Ω(ε⁻² log (ε² n))` form)**
[LarsenNelson2017]: for `0 < ε ≤ 1 / 24` and `n` satisfying `exp 24 ≤ ε² n` and
`4 (log (10 / ε))² ≤ ε² n`, there exists a single `n`-point set
`p : Fin n → EuclideanSpace ℝ (Fin n)` such that **every** (possibly nonlinear) map
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)` preserving all pairwise squared
distances within `[1 - ε, 1 + ε]` satisfies
`Real.log (ε ^ 2 * n) / (4 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ)`. -/
theorem exists_points_le_dim_of_forall_norm_sq_mem_Icc
    {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24)
    (hn₁ : Real.exp 24 ≤ ε ^ 2 * (n : ℝ))
    (hn₂ : 4 * (Real.log (10 / ε)) ^ 2 ≤ ε ^ 2 * (n : ℝ)) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin n),
      ∀ {k : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)),
        (∀ i j, ‖f (p i) - f (p j)‖ ^ 2 ∈
          Set.Icc ((1 - ε) * ‖p i - p j‖ ^ 2) ((1 + ε) * ‖p i - p j‖ ^ 2)) →
        Real.log (ε ^ 2 * (n : ℝ)) / (4 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ) := by
  set s : ℕ := ⌊1 / (144 * ε ^ 2)⌋₊ with hs_def
  set d₀ : ℕ := min n ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ with hd₀_def
  have hlog10_ge1 : (1 : ℝ) ≤ Real.log (10 / ε) := one_le_log_ten_div hε0 hε1
  have hlog10_pos : 0 < Real.log (10 / ε) := by linarith
  have he2_n_pos : 0 < ε ^ 2 * (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 24) hn₁
  have hn_pos : (0 : ℝ) < n := pos_of_mul_pos_right he2_n_pos (sq_nonneg ε)
  -- Lower bound `n`: since `ε ≤ 1 / 24` and `exp 24 ≤ ε^2 n`, we have `n ≥ 576 * exp 24 ≥ 576`.
  have hn_ge : (576 : ℝ) ≤ n := by
    have he2 : ε ^ 2 ≤ 1 / 576 := by nlinarith
    have h1 : (1 : ℝ) ≤ Real.exp 24 := Real.one_le_exp (by norm_num)
    have h2 : (1 : ℝ) ≤ (1 / 576) * (n : ℝ) := by nlinarith
    linarith
  -- Show `⌊n / (100 * log (10 / ε))⌋₊ ≤ n / 4` so `d₀ = ⌊...⌋₊` and `1 + d₀ + n / 2 ≤ n`.
  have hfl_le_div4 : ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ ≤ n / 4 := by
    have h1 : (n : ℝ) / (100 * Real.log (10 / ε)) ≤ (n : ℝ) / 100 :=
      div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith)
    have hnat : (⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ : ℝ) ≤ (n : ℝ) / 100 :=
      (Nat.floor_le (by positivity)).trans h1
    have h4 : (4 : ℝ) * (⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ : ℝ) ≤ (n : ℝ) := by linarith
    have h4n : 4 * ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ ≤ n := by exact_mod_cast h4
    omega
  have hd₀_eq : d₀ = ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ :=
    Nat.min_eq_right (hfl_le_div4.trans (Nat.div_le_self n 4))
  have hn_cond : 1 + d₀ + n / 2 ≤ n := by
    have hn576 : 576 ≤ n := by exact_mod_cast hn_ge
    omega
  -- Show `√(ε² n) ≤ d₀ / s` and `exp 12 ≤ √(ε² n)`.
  have hsqrt_ge_exp12 : Real.exp 12 ≤ Real.sqrt (ε ^ 2 * (n : ℝ)) := by
    rw [Real.le_sqrt (Real.exp_pos 12).le he2_n_pos.le, ← Real.exp_natCast_mul]
    rw [show ((2 : ℕ) : ℝ) * 12 = 24 by norm_num]
    exact hn₁
  have hsqrt_ge_2log : 2 * Real.log (10 / ε) ≤ Real.sqrt (ε ^ 2 * (n : ℝ)) := by
    rw [Real.le_sqrt (by positivity) he2_n_pos.le]
    nlinarith
  have hx_ge2 : (2 : ℝ) ≤ (n : ℝ) / (100 * Real.log (10 / ε)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 4 * (Real.log (10 / ε)) ^ 2 ≤ (1 / 576) * (n : ℝ) := by
      have : ε ^ 2 ≤ 1 / 576 := by nlinarith
      nlinarith
    nlinarith
  have hd₀_lb : (n : ℝ) / (200 * Real.log (10 / ε)) ≤ (d₀ : ℝ) := by
    rw [hd₀_eq]
    have hlt := Nat.lt_floor_add_one ((n : ℝ) / (100 * Real.log (10 / ε)))
    have hhalf : (n : ℝ) / (200 * Real.log (10 / ε)) =
        ((n : ℝ) / (100 * Real.log (10 / ε))) / 2 := by ring
    linarith
  obtain ⟨hs4, hs_le, _⟩ := jl_sparsity_bounds hε0 hε1
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hsqrt_le_div : Real.sqrt (ε ^ 2 * (n : ℝ)) ≤ (d₀ : ℝ) / s := by
    rw [le_div_iff₀ hs_pos]
    calc Real.sqrt (ε ^ 2 * (n : ℝ)) * (s : ℝ)
        ≤ Real.sqrt (ε ^ 2 * (n : ℝ)) * (1 / (144 * ε ^ 2)) :=
          mul_le_mul_of_nonneg_left hs_le (Real.sqrt_nonneg _)
      _ ≤ (n : ℝ) / (200 * Real.log (10 / ε)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq_eq : Real.sqrt (ε ^ 2 * (n : ℝ)) * Real.sqrt (ε ^ 2 * (n : ℝ)) =
              ε ^ 2 * (n : ℝ) := Real.mul_self_sqrt he2_n_pos.le
          have h1 : Real.sqrt (ε ^ 2 * (n : ℝ)) * (2 * Real.log (10 / ε)) ≤ ε ^ 2 * (n : ℝ) := by
            nlinarith [Real.sqrt_nonneg (ε ^ 2 * (n : ℝ))]
          nlinarith [Real.sqrt_nonneg (ε ^ 2 * (n : ℝ))]
      _ ≤ (d₀ : ℝ) := hd₀_lb
  have hd₀_cond : Real.exp 12 * (s : ℝ) ≤ (d₀ : ℝ) :=
    (le_div_iff₀ hs_pos).mp (hsqrt_ge_exp12.trans hsqrt_le_div)
  obtain ⟨p, hp⟩ := exists_points_le_dim_of_forall_norm_sq_mem_Icc_param hε0 hε1 hn_cond hd₀_cond
  refine ⟨p, fun {k} f hf => ?_⟩
  have hk_param := hp f hf
  have hlog_lb : Real.log (ε ^ 2 * (n : ℝ)) / 2 ≤ Real.log ((d₀ : ℝ) / s) := by
    real_log [hsqrt_le_div]
  calc Real.log (ε ^ 2 * (n : ℝ)) / (4 * 10 ^ 6 * ε ^ 2)
      = (Real.log (ε ^ 2 * (n : ℝ)) / 2) / (2 * 10 ^ 6 * ε ^ 2) := by ring
    _ ≤ Real.log ((d₀ : ℝ) / s) / (2 * 10 ^ 6 * ε ^ 2) :=
        div_le_div_of_nonneg_right hlog_lb (by positivity)
    _ ≤ (k : ℝ) := hk_param

/-- **Larsen–Nelson optimal nonlinear Johnson–Lindenstrauss lower bound (`Ω(ε⁻² log n)` form)**
[LarsenNelson2017]: for every `n ≥ exp 72` and `n ^ (-1 / 3) ≤ ε ≤ 1 / 24`, there exists a single
`n`-point set `p : Fin n → EuclideanSpace ℝ (Fin n)` such that **every** (possibly nonlinear) map
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)` preserving all pairwise squared
distances within `[1 - ε, 1 + ε]` satisfies
`Real.log n / (12 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ)`, matching the `24 / ε ^ 2 * Real.log n` upper bound
in `exists_linearMap_forall_norm_sq_mem_Icc` up to a universal constant factor. -/
theorem exists_points_le_dim_log_of_forall_norm_sq_mem_Icc
    {n : ℕ} {ε : ℝ} (hε1 : ε ≤ 1 / 24)
    (hεn : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ε)
    (hn : Real.exp 72 ≤ (n : ℝ)) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin n),
      ∀ {k : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)),
        (∀ i j, ‖f (p i) - f (p j)‖ ^ 2 ∈
          Set.Icc ((1 - ε) * ‖p i - p j‖ ^ 2) ((1 + ε) * ‖p i - p j‖ ^ 2)) →
        Real.log (n : ℝ) / (12 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ) := by
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 72) hn
  have hε0 : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hεn
  have hlogn_ge : (72 : ℝ) ≤ Real.log n := by real_log [hn]
  have hrpow_third : (n : ℝ) ^ (1 / 3 : ℝ) ≤ ε ^ 2 * (n : ℝ) := by real_log [hεn]
  have hn₁ : Real.exp 24 ≤ ε ^ 2 * (n : ℝ) := by real_log [hrpow_third]
  have hn₂ : 4 * (Real.log (10 / ε)) ^ 2 ≤ ε ^ 2 * (n : ℝ) := by
    have h10_exp : (10 : ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
    have hlog10_le : Real.log (10 / ε) ≤ Real.log n / 2 := by real_log [h10_exp, hεn]
    have hlog10_nn : 0 ≤ Real.log (10 / ε) :=
      Real.log_nonneg ((le_div_iff₀ hε0).mpr (by linarith))
    have hsq_le : 4 * (Real.log (10 / ε)) ^ 2 ≤ (Real.log n) ^ 2 := by
      have := pow_le_pow_left₀ hlog10_nn hlog10_le 2
      linarith
    have hlogsq_le : (Real.log n) ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      set u : ℝ := Real.log n / 6 with hu_def
      have hu12 : (12 : ℝ) ≤ u := by linarith
      have hexpu : u ^ 2 / 2 ≤ Real.exp u := by
        have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ u) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h
        linarith
      have hexp2u : (u ^ 2 / 2) ^ 2 ≤ Real.exp (2 * u) := by real_log [hexpu]
      have hrpow_eq : (n : ℝ) ^ (1 / 3 : ℝ) = Real.exp (2 * u) := by real_log [u]
      rw [hrpow_eq]
      have h36 : (Real.log n) ^ 2 = 36 * u ^ 2 := by
        rw [hu_def]
        ring
      rw [h36]
      have hu4 : 36 * u ^ 2 ≤ (u ^ 2 / 2) ^ 2 := by
        have hu2 : (144 : ℝ) ≤ u ^ 2 := by nlinarith
        nlinarith [sq_nonneg u]
      exact hu4.trans hexp2u
    exact hsq_le.trans (hlogsq_le.trans hrpow_third)
  obtain ⟨p, hp⟩ := exists_points_le_dim_of_forall_norm_sq_mem_Icc hε0 hε1 hn₁ hn₂
  refine ⟨p, fun {k} f hf => ?_⟩
  have hlog_third : Real.log n / 3 ≤ Real.log (ε ^ 2 * (n : ℝ)) := by real_log [hrpow_third]
  calc Real.log (n : ℝ) / (12 * 10 ^ 6 * ε ^ 2)
      = (Real.log n / 3) / (4 * 10 ^ 6 * ε ^ 2) := by ring
    _ ≤ Real.log (ε ^ 2 * (n : ℝ)) / (4 * 10 ^ 6 * ε ^ 2) :=
        div_le_div_of_nonneg_right hlog_third (by positivity)
    _ ≤ (k : ℝ) := hp f hf

end Cslib.Probability
