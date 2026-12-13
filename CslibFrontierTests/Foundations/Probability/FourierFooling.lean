/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.FourierFooling
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.NormNum

/-!
# Plain-`import` client tests for `Foundations/Probability/FourierFooling`

Exercises the `FourierFooling` API via plain `import` (no `import all`):
* Even-parity hash family on `Fin 3 → Bool`: concrete `IsKWiseIndependentHash 2` bridged via
  `isKWiseSmallBias_hashPMF` to `IsKWiseSmallBias 2 0`, exact `0` fooling error on `AND₂(x₀, x₁)`
  (degree `2`), and sharp error `1` on `PARITY₃` (`chi ℝ univ`, degree `3`) showing it is NOT
  `3`-wise independent.
* Concrete `1 / 2`-biased distribution on `Fin 2 → Bool` and `xorPowPMF` demonstrating strict
  bias drop `1 / 2 → 1 / 4`, plus hybrid `xorPMF` with the `2`-wise independent distribution on
  `Fin 3 → Bool`.
* Concrete CHRT geometric Fourier-growth instantiation (`C = 1, t = 1 / 2, δ = 1 / 2`) on
  `Fin 2 → Bool` with independent biased coins and `AND₂`.
* `ι = Empty` boundary test.
-/

public section

namespace CslibFrontierTests.Foundations.Probability.FourierFooling

open Finset Cslib.BitString Cslib.Probability
open scoped BigOperators

/-! ### 1. Even-parity `2`-wise independent hash family on `Fin 3 → Bool` -/

/-- Additive map sending a `2`-bit seed `s` to the `3`-bit even-parity codeword
`(s 0, s 1, s 0 + s 1)`. -/
private def evenParity3Hom : (Fin 2 → Bool) →+ (Fin 3 → Bool) where
  toFun s := ![s 0, s 1, s 0 + s 1]
  map_zero' := by
    funext i
    fin_cases i <;> rfl
  map_add' s t := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · simp only [Pi.add_apply, Bool.add_eq_xor]
      cases s 0 <;> cases s 1 <;> cases t 0 <;> cases t 1 <;> decide

/-- The concrete even-parity hash family on `Fin 3 → Bool`. -/
def evenParity3 (s : Fin 2 → Bool) : Fin 3 → Bool :=
  evenParity3Hom s

/-- The induced uniform-seed distribution on `Fin 3 → Bool`. -/
noncomputable def evenParity3Dist : PMF (Fin 3 → Bool) :=
  hashPMF evenParity3

private theorem evenParity3_restrict_surjective (T : Finset (Fin 3)) (hT : #T ≤ 2) :
    Function.Surjective fun s => T.restrict (evenParity3Hom s) := by
  intro y
  have hnot : ∃ k : Fin 3, k ∉ T := by
    by_contra hall
    push Not at hall
    have hcard : #T = 3 := by
      rw [eq_univ_iff_forall.2 hall, card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk⟩ := hnot
  let val (i : Fin 3) : Bool := if hi : i ∈ T then y ⟨i, hi⟩ else false
  have hmem (i : Fin 3) (hi : i ∈ T) : val i = y ⟨i, hi⟩ := dite_eq_left hi
  fin_cases k
  · refine ⟨![val 1 + val 2, val 1], funext fun ⟨i, hi⟩ => ?_⟩
    fin_cases i
    · exact absurd hi hk
    · exact hmem 1 hi
    · have hxor : (val 1 + val 2) + val 1 = val 2 := by
        cases val 1 <;> cases val 2 <;> decide
      exact hxor.trans (hmem 2 hi)
  · refine ⟨![val 0, val 0 + val 2], funext fun ⟨i, hi⟩ => ?_⟩
    fin_cases i
    · exact hmem 0 hi
    · exact absurd hi hk
    · have hxor : val 0 + (val 0 + val 2) = val 2 := by
        cases val 0 <;> cases val 2 <;> decide
      exact hxor.trans (hmem 2 hi)
  · refine ⟨![val 0, val 1], funext fun ⟨i, hi⟩ => ?_⟩
    fin_cases i
    · exact hmem 0 hi
    · exact hmem 1 hi
    · exact absurd hi hk

private theorem isKWiseIndependentHash_evenParity3 : IsKWiseIndependentHash 2 evenParity3 :=
  isKWiseIndependentHash_of_surjective evenParity3Hom evenParity3_restrict_surjective

/-- Bridging `IsKWiseIndependentHash 2 evenParity3` via `isKWiseSmallBias_hashPMF` gives
`IsKWiseSmallBias 2 0 evenParity3Dist`. -/
theorem isKWiseSmallBias_evenParity3Dist : IsKWiseSmallBias 2 0 evenParity3Dist :=
  isKWiseSmallBias_hashPMF isKWiseIndependentHash_evenParity3

/-- On `S = univ` (degree 3), every even-parity codeword has character `1`, so
`bias evenParity3Dist univ = 1`. -/
theorem bias_evenParity3Dist_univ : bias evenParity3Dist (univ : Finset (Fin 3)) = 1 := by
  rw [evenParity3Dist, bias_hashPMF]
  have hchi (s : Fin 2 → Bool) : chi ℝ (univ : Finset (Fin 3)) (evenParity3 s) = 1 := by
    simp only [chi, Fin.prod_univ_three, evenParity3, evenParity3Hom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Bool.add_eq_xor]
    cases s 0 <;> cases s 1 <;> norm_num
  rw [expect_congr rfl fun s _ => hchi s, expect_const univ_nonempty]

/-- Sharpness: `evenParity3Dist` is `2`-wise independent but NOT `3`-wise independent. -/
theorem not_isKWiseSmallBias_three_evenParity3Dist :
    ¬ IsKWiseSmallBias 3 0 evenParity3Dist := by
  intro h3
  have h := h3 univ univ_nonempty (by decide)
  rw [bias_evenParity3Dist_univ, abs_one] at h
  norm_num at h

/-- Degree-`2` test function `AND₂(x₀, x₁)` on `Fin 3 → Bool`. -/
def and2Of3 (x : Fin 3 → Bool) : ℝ :=
  if x 0 && x 1 then 1 else 0

private theorem and2Of3_eq_fourier (x : Fin 3 → Bool) :
    and2Of3 x = (1 - chi ℝ ({0} : Finset (Fin 3)) x - chi ℝ ({1} : Finset (Fin 3)) x +
      chi ℝ ({0, 1} : Finset (Fin 3)) x) / 4 := by
  simp only [and2Of3, chi, prod_singleton,
    prod_pair (show (0 : Fin 3) ≠ 1 by decide)]
  cases x 0 <;> cases x 1 <;> norm_num

private theorem fourierCoeff_and2Of3_eq_zero {S : Finset (Fin 3)} (hS : 2 < #S) :
    fourierCoeff and2Of3 S = 0 := by
  have hfun : and2Of3 = fun x =>
      (1 / 4 : ℝ) * chi ℝ (∅ : Finset (Fin 3)) x +
      (-1 / 4 : ℝ) * chi ℝ ({0} : Finset (Fin 3)) x +
      (-1 / 4 : ℝ) * chi ℝ ({1} : Finset (Fin 3)) x +
      (1 / 4 : ℝ) * chi ℝ ({0, 1} : Finset (Fin 3)) x := by
    funext x
    rw [and2Of3_eq_fourier, chi_empty]
    ring
  have hne0 : (∅ : Finset (Fin 3)) ≠ S := fun h => by subst h; simp at hS
  have hne1 : ({0} : Finset (Fin 3)) ≠ S := fun h => by subst h; simp at hS
  have hne2 : ({1} : Finset (Fin 3)) ≠ S := fun h => by subst h; simp at hS
  have hne12 : ({0, 1} : Finset (Fin 3)) ≠ S := fun h => by
    subst h
    have : #({0, 1} : Finset (Fin 3)) = 2 := by decide
    omega
  rw [hfun, fourierCoeff_add, fourierCoeff_add, fourierCoeff_add,
    fourierCoeff_const_mul, fourierCoeff_const_mul, fourierCoeff_const_mul,
    fourierCoeff_const_mul, fourierCoeff_chi, fourierCoeff_chi, fourierCoeff_chi,
    fourierCoeff_chi, ite_eq_right hne0, ite_eq_right hne1, ite_eq_right hne2,
    ite_eq_right hne12]
  norm_num

/-- `evenParity3Dist` fools degree-`2` `AND₂(x₀, x₁)` with exact `0` error. -/
theorem evenParity3Dist_fools_and2Of3_exact :
    ∑ x, (evenParity3Dist x).toReal * and2Of3 x = 𝔼 x, and2Of3 x :=
  sum_mul_eq_expect_of_isKWiseIndependent_of_fourierCoeff_eq_zero
    isKWiseSmallBias_evenParity3Dist (fun _ hS => fourierCoeff_and2Of3_eq_zero hS)

/-- Seed-average version via `expect_comp_hash_eq_expect_of_fourierCoeff_eq_zero`. -/
theorem evenParity3_hash_fools_and2Of3_exact :
    𝔼 s, and2Of3 (evenParity3 s) = 𝔼 x, and2Of3 x :=
  expect_comp_hash_eq_expect_of_fourierCoeff_eq_zero
    isKWiseIndependentHash_evenParity3 (fun _ hS => fourierCoeff_and2Of3_eq_zero hS)

/-- Sharpness on degree-`3` `PARITY₃` (`chi ℝ univ`): fooling error is `1 ≠ 0`, attaining
`highDegreeL1 (chi ℝ univ) 2 = 1`. -/
theorem evenParity3Dist_parity3_error :
    (∑ x, (evenParity3Dist x).toReal * chi ℝ (univ : Finset (Fin 3)) x) -
      𝔼 x, chi ℝ (univ : Finset (Fin 3)) x = 1 := by
  have hsum : ∑ x, (evenParity3Dist x).toReal * chi ℝ (univ : Finset (Fin 3)) x = 1 :=
    bias_evenParity3Dist_univ
  have hexp : 𝔼 x : Fin 3 → Bool, chi ℝ (univ : Finset (Fin 3)) x = 0 := by
    rw [expect_chi, ite_eq_right (by decide)]
  rw [hsum, hexp, sub_zero]

/-! ### 2. Concrete small-bias distribution, `xorPowPMF` bias drop `1/2 → 1/4`, and hybrid XOR -/

/-- A `1 / 2`-biased distribution on `ι → Bool`: with probability `1 / 2` output `0`, and with
probability `1 / 2` output a uniformly random string. -/
noncomputable def halfBiased {ι : Type*} [Fintype ι] [DecidableEq ι] :
    PMF (ι → Bool) :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    if b then PMF.pure 0 else PMF.uniformOfFintype (ι → Bool)

private theorem bias_halfBiased {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} (hS : S.Nonempty) : bias (halfBiased (ι := ι)) S = 1 / 2 := by
  rw [bias, halfBiased, PMF.sum_bind_mul]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  change ((PMF.uniformOfFintype Bool) true).toReal * bias (PMF.pure 0) S +
      ((PMF.uniformOfFintype Bool) false).toReal * bias (PMF.uniformOfFintype (ι → Bool)) S =
    1 / 2
  rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, bias_pure, chi_zero, bias_uniformOfFintype,
    ite_eq_right hS.ne_empty]
  norm_num

theorem isSmallBias_halfBiased_fin2 : IsSmallBias (1 / 2) (halfBiased (ι := Fin 2)) :=
  fun _ hS => by rw [bias_halfBiased hS]; norm_num

/-- `2`-fold independent XOR strictly drops the bias of `halfBiased` on `Fin 2 → Bool` from
`1 / 2` to `1 / 4`. -/
theorem bias_xorPowPMF_two_halfBiased_fin2 {S : Finset (Fin 2)} (hS : S.Nonempty) :
    bias (xorPowPMF (halfBiased (ι := Fin 2)) 2) S = 1 / 4 ∧
      |bias (xorPowPMF (halfBiased (ι := Fin 2)) 2) S| < |bias (halfBiased (ι := Fin 2)) S| := by
  rw [bias_xorPowPMF, bias_halfBiased hS]
  norm_num

theorem isSmallBias_xorPowPMF_two_halfBiased_fin2 :
    IsSmallBias (1 / 4) (xorPowPMF (halfBiased (ι := Fin 2)) 2) := by
  simpa only [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] using
    isSmallBias_xorPowPMF isSmallBias_halfBiased_fin2 2

/-- Hybrid XOR of `1 / 2`-biased `halfBiased` with `2`-wise independent `evenParity3Dist` fools
`PARITY₃` (`chi ℝ univ`) within `1 / 2` (since `highDegreeL1 (chi ℝ univ) 2 = 1`). -/
theorem hybrid_xor_fools_parity3 :
    Fools (xorPMF (halfBiased (ι := Fin 3)) evenParity3Dist) (1 / 2)
      (chi ℝ (univ : Finset (Fin 3))) := by
  have hsb : IsSmallBias (1 / 2) (halfBiased (ι := Fin 3)) :=
    fun _ hS => by rw [bias_halfBiased hS]; norm_num
  have hfools := fools_xorPMF_of_isSmallBias_isKWiseIndependent hsb
    isKWiseSmallBias_evenParity3Dist (chi ℝ (univ : Finset (Fin 3)))
  have htail : highDegreeL1 (chi ℝ (univ : Finset (Fin 3))) 2 = 1 := by
    rw [highDegreeL1_eq_sum_filter, sum_eq_single (univ : Finset (Fin 3))]
    · simp [fourierCoeff_chi]
    · intro S _ hne
      simp [fourierCoeff_chi, hne.symm]
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ _, by decide⟩) h
  rwa [htail, mul_one] at hfools

/-! ### 3. Concrete CHRT geometric Fourier-growth instantiation on `Fin 2 → Bool` -/

/-- Two independent `1 / 4`-true (`1 / 2`-biased) coins on `Fin 2 → Bool`. -/
noncomputable def biasedCoins2 : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype (Fin 4 × Fin 4)).map fun p => ![decide (p.1 = 0), decide (p.2 = 0)]

private theorem bias_biasedCoins2_singleton (i : Fin 2) :
    bias biasedCoins2 {i} = 1 / 2 := by
  rw [biasedCoins2, bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card]
  fin_cases i <;>
    simp only [chi, prod_singleton, Fintype.sum_prod_type, Fin.sum_univ_four,
      Fintype.card_prod, Fintype.card_fin] <;>
    norm_num

private theorem bias_biasedCoins2_univ : bias biasedCoins2 (univ : Finset (Fin 2)) = 1 / 4 := by
  rw [biasedCoins2, bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card]
  simp only [chi, Fin.prod_univ_two, Fintype.sum_prod_type, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_prod, Fintype.card_fin]
  norm_num

private theorem maxLevelBias_biasedCoins2_le (k : ℕ) (hk : k ∈ Icc 1 (Fintype.card (Fin 2))) :
    maxLevelBias biasedCoins2 k ≤ (1 / 2 : ℝ) ^ k := by
  rw [Fintype.card_fin] at hk
  have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
  have hk2 : k ≤ 2 := (mem_Icc.1 hk).2
  refine (maxLevelBias_le_iff (by positivity)).2 fun S hS => ?_
  interval_cases k
  · obtain ⟨i, rfl⟩ := card_eq_one.1 hS
    rw [bias_biasedCoins2_singleton]
    norm_num
  · have hSu : S = univ := eq_univ_of_card S (by simpa using hS)
    rw [hSu, bias_biasedCoins2_univ]
    norm_num

/-- `AND₂(x₀, x₁)` on `Fin 2 → Bool`, satisfying exact geometric Fourier growth
`levelL1Norm and2 k ≤ 1 · (1 / 2) ^ k` (`levelL1Norm = 1 / 2` at `k = 1` and `1 / 4` at `k = 2`). -/
def and2 (x : Fin 2 → Bool) : ℝ :=
  if x 0 && x 1 then 1 else 0

private theorem fourierCoeff_and2 (S : Finset (Fin 2)) :
    fourierCoeff and2 S =
      if S = ∅ then 1 / 4 else if S = {0} then -1 / 4 else if S = {1} then -1 / 4 else 1 / 4 := by
  have hfun : and2 = fun x =>
      (1 / 4 : ℝ) * chi ℝ (∅ : Finset (Fin 2)) x +
      (-1 / 4 : ℝ) * chi ℝ ({0} : Finset (Fin 2)) x +
      (-1 / 4 : ℝ) * chi ℝ ({1} : Finset (Fin 2)) x +
      (1 / 4 : ℝ) * chi ℝ (univ : Finset (Fin 2)) x := by
    funext x
    simp only [and2, chi, prod_empty, prod_singleton, Fin.prod_univ_two]
    cases x 0 <;> cases x 1 <;> norm_num
  rw [hfun, fourierCoeff_add, fourierCoeff_add, fourierCoeff_add,
    fourierCoeff_const_mul, fourierCoeff_const_mul, fourierCoeff_const_mul,
    fourierCoeff_const_mul, fourierCoeff_chi, fourierCoeff_chi, fourierCoeff_chi,
    fourierCoeff_chi]
  have hcases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = univ := by
    revert S
    decide
  have h01 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
  have h02 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
  have h0u : (∅ : Finset (Fin 2)) ≠ univ := by decide
  have h12 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have h1u : ({0} : Finset (Fin 2)) ≠ univ := by decide
  have h2u : ({1} : Finset (Fin 2)) ≠ univ := by decide
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [h01, h01.symm, h02, h02.symm, h0u, h0u.symm, h12, h12.symm, h1u, h1u.symm,
      h2u, h2u.symm, ↓reduceIte] <;>
    norm_num

private theorem levelL1Norm_and2_le (k : ℕ) (hk : k ∈ Icc 1 (Fintype.card (Fin 2))) :
    levelL1Norm and2 k ≤ (1 : ℝ) * (1 / 2 : ℝ) ^ k := by
  rw [Fintype.card_fin] at hk
  have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
  have hk2 : k ≤ 2 := (mem_Icc.1 hk).2
  rw [levelL1Norm_eq]
  interval_cases k
  · have hp : (univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    rw [hp, sum_pair (by decide), fourierCoeff_and2, fourierCoeff_and2]
    norm_num
  · have hp : (univ : Finset (Fin 2)).powersetCard 2 = {univ} := by decide
    rw [hp, sum_singleton, fourierCoeff_and2]
    have h1 : (univ : Finset (Fin 2)) ≠ ∅ := by decide
    have h2 : (univ : Finset (Fin 2)) ≠ {0} := by decide
    have h3 : (univ : Finset (Fin 2)) ≠ {1} := by decide
    simp only [h1, h2, h3, ↓reduceIte]
    norm_num

/-- Concrete CHRT geometric Fourier-growth bound (`C = 1, t = 1 / 2, δ = 1 / 2`, error `≤ 1 / 3`)
and tighter finite-sum bound (`≤ 5 / 16`). -/
theorem biasedCoins2_fools_and2_chrt :
    Fools biasedCoins2 (1 / 3) and2 ∧ Fools biasedCoins2 (5 / 16) and2 := by
  have h1 := fools_of_fourierGrowth (C := 1) (t := 1 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) levelL1Norm_and2_le maxLevelBias_biasedCoins2_le
  have h2 := fools_of_fourierGrowth_finSum levelL1Norm_and2_le maxLevelBias_biasedCoins2_le
  have hc1 : (1 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 / 3 := by
    norm_num
  have hc2 : (1 : ℝ) * ∑ k ∈ Icc 1 (Fintype.card (Fin 2)), ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ k =
      5 / 16 := by
    rw [Fintype.card_fin, show (Icc 1 2 : Finset ℕ) = {1, 2} by decide, sum_pair (by decide)]
    norm_num
  exact ⟨hc1 ▸ h1, hc2 ▸ h2⟩

/-! ### 4. `ι = Empty` boundary test -/

theorem empty_cube_boundary (X : PMF (Empty → Bool)) (f : (Empty → Bool) → ℝ) :
    (∑ x, (X x).toReal * f x = f Empty.elim) ∧
      bias X ∅ = 1 ∧ maxLevelBias X 0 = 1 ∧ maxLevelBias X 1 = 0 ∧
      highDegreeL1 f 0 = 0 ∧ Fools X 0 f := by
  have huniq : (univ : Finset (Empty → Bool)) = {Empty.elim} := by
    ext x
    simp only [mem_univ, mem_singleton, true_iff]
    exact funext fun e => e.elim
  have hsum : ∑ x, (X x).toReal * f x = f Empty.elim := by
    have hmass : (X Empty.elim).toReal = 1 := by
      have ht := PMF.sum_toReal X
      rwa [huniq, sum_singleton] at ht
    rw [huniq, sum_singleton, hmass, one_mul]
  have hfools := fools_sum_maxLevelBias_mul_levelL1Norm X f
  simp only [Fintype.card_empty, show (Icc 1 0 : Finset ℕ) = ∅ by decide, sum_empty] at hfools
  exact ⟨hsum, bias_empty X, maxLevelBias_zero X,
    maxLevelBias_eq_zero_of_card_lt X (by simp),
    highDegreeL1_eq_zero_of_card_le f (by simp), hfools⟩

-- `meanAbsDiffAt_bind_le` works over infinite discrete mixing distributions (`ℕ`, no `Finite ℕ`).
example (ν : PMF ℕ) :
    let μ : PMF Bool := PMF.uniformOfFintype Bool
    let p : ℕ → Bool → PMF Bool := fun j y =>
      if j % 2 = 0 then PMF.pure y else PMF.uniformOfFintype Bool
    let q : ℕ → Bool → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
    PMF.meanAbsDiffAt μ true (fun y => ν.bind fun j => p j y)
      (fun y => ν.bind fun j => q j y) ≤ 1 / 2 := by
  intro μ p q
  refine PMF.meanAbsDiffAt_bind_le μ ν true p q fun j => ?_
  by_cases hj : j % 2 = 0
  · simp only [PMF.meanAbsDiffAt, p, q, hj, ↓reduceIte, μ, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Fintype.sum_bool, PMF.pure_apply]
    norm_num
  · simp [PMF.meanAbsDiffAt, p, q, hj]

end CslibFrontierTests.Foundations.Probability.FourierFooling
