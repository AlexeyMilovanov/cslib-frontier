/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.GaussJacobiAndWeil.CharacterSums
public import Mathlib.NumberTheory.GaussSum

import CslibFrontier.Foundations.Algebra.Group.AddChar
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Finite-Field Gauss Sums and Multi-Variable Jacobi Sums

Purely algebraic theory of finite-field Gauss sums (using Mathlib's `gaussSum`) and multi-variable
`k`-ary Jacobi sums valued in an arbitrary field `L` (zero `ℝ` or `ℂ` appear in any statement or
proof term):

* Gauss's exact norm identity `gaussSum χ ψ * gaussSum χ⁻¹ ψ = χ (-1) * q`, uniqueness of the
  nontrivial quadratic character, and the odd-characteristic quadratic Gauss-sum square law
  `gaussSum η ψ ^ 2 = (-1) ^ ((q - 1) / 2) * q`.
* Multi-variable Jacobi sums `finJacobiSumAt`, `finJacobiSum`, `finJacobiSumZero`, unit scaling,
  universal Gauss–Jacobi master identity `∏ G(χᵢ, ψ) = J₀(χ) + J(χ) G(∏ χᵢ, ψ)`, non-degenerate
  and homogeneous Gauss factorizations, and exact algebraic norms `J(χ) J(χ⁻¹) = q^(k - 1)`.

## Main definitions

* `Cslib.NumberTheory.GaussJacobiAndWeil.finJacobiSumAt`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finJacobiSum`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finJacobiSumZero`: affine, unit, and homogeneous
  `k`-variable Jacobi sums.

## Main results

* `Cslib.NumberTheory.GaussJacobiAndWeil.finGaussSum_mul_inv_left`: Gauss's exact norm identity
  for a shared additive character.
* `Cslib.NumberTheory.GaussJacobiAndWeil.existsUnique_finMulChar_quadratic`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finMulChar_quadratic_neg_one`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finGaussSum_quadratic_sq`: quadratic Gauss-sum square law.
* `Cslib.NumberTheory.GaussJacobiAndWeil.prod_finGaussSum_eq_jacobi_master`: universal master
  identity relating products of Gauss sums to `finJacobiSumZero` and `finJacobiSum`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.prod_finGaussSum_eq_mul_finJacobiSum`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finJacobiSum_mul_inv_nondeg`: non-degenerate Jacobi
  factorization and exact algebraic norm.
* `Cslib.NumberTheory.GaussJacobiAndWeil.finJacobiSum_eq_neg_mul_init`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.prod_finGaussSum_eq_neg_card_mul_finJacobiSum`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finJacobiSum_mul_inv_homog`: homogeneous Jacobi reduction,
  factorization, and exact algebraic norm.

## References

* C. F. Gauss, *Disquisitiones Arithmeticae*, G. Fleischer, Leipzig, 1801, §§IV, VII.
* C. F. Gauss, *Summatio quarumdam serierum singularium*, Comment. Soc. Reg. Sci. Gottingensis
  Recentiores 1 (1811; presented 1808), 1–40.
* C. G. J. Jacobi, *De residuis cubicis commentatio numerosa*, J. Reine Angew. Math. 2 (1827),
  66–69; *Über die Kreistheilung und ihre Anwendung auf die Zahlentheorie*, J. Reine Angew. Math.
  30 (1846), 166–182.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, New York, 1990, Ch. 8.
-/

public section

namespace Cslib.NumberTheory.GaussJacobiAndWeil

open scoped BigOperators

universe u v

/-! ### Finite-field Gauss sums and quadratic law -/

/-- **C. F. Gauss's Norm Identity (same additive character):** for every finite field `F`
(including characteristic `2`), every target field `L`, and nontrivial `χ`, `ψ`,
`gaussSum χ ψ * gaussSum χ⁻¹ ψ = χ (-1) * q`. -/
theorem finGaussSum_mul_inv_left {F : Type u} {L : Type v} [Field F] [Fintype F]
    [Field L] {χ : MulChar F L} {ψ : AddChar F L} (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    gaussSum χ ψ * gaussSum χ⁻¹ ψ = χ (-1) * (Fintype.card F : L) := by
  rw [← mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ, MulChar.inv_apply', inv_neg_one, mul_left_comm,
    gaussSum_mul_gaussSum_eq_card hχ (AddChar.IsPrimitive.of_ne_one hψ)]

private theorem mulChar_quadratic_eq_quadraticChar {F : Type u} {L : Type v}
    [Field F] [Fintype F] [DecidableEq F] [Field L]
    (hF2 : ringChar F ≠ 2) {η : MulChar F L} (hη1 : η ≠ 1) (hη2 : η ^ 2 = 1) :
    η = (quadraticChar F).ringHomComp (Int.castRingHom L) := by
  obtain ⟨g₀, _, hgen_g₀⟩ := exists_cyclic_gen_units F
  have hval : ∀ χ : MulChar F L, χ ≠ 1 → χ ^ 2 = 1 → χ g₀ = -1 := fun χ h1 h2 => by
    have hsq : χ g₀ ^ 2 = 1 := by
      rw [← MulChar.pow_apply_coe, h2, MulChar.one_apply_coe]
    exact (sq_eq_one_iff.mp hsq).resolve_left fun hg1 =>
      h1 ((MulChar.eq_iff hgen_g₀ χ 1).mpr (by rw [hg1, MulChar.one_apply_coe]))
  have hL2 : (-1 : L) ≠ 1 := fun h =>
    hη1 ((MulChar.eq_iff hgen_g₀ η 1).mpr (by rw [hval η hη1 hη2, h, MulChar.one_apply_coe]))
  let η₀ : MulChar F L := (quadraticChar F).ringHomComp (Int.castRingHom L)
  have hη₀1 : η₀ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hF2
    intro h1
    have := congrArg (fun f : MulChar F L => f a) h1
    simp only [η₀, MulChar.ringHomComp_apply, ha, map_neg, map_one, MulChar.one_apply_coe] at this
    exact hL2 this
  have hη₀2 : η₀ ^ 2 = 1 := ((quadraticChar_isQuadratic F).comp _).sq_eq_one
  exact (MulChar.eq_iff hgen_g₀ η η₀).mpr (by rw [hval η hη1 hη2, hval η₀ hη₀1 hη₀2])

/-- Existence and uniqueness of the nontrivial quadratic character `η : MulChar F L` when
`ringChar F ≠ 2` and `(2 : L) ≠ 0`. -/
theorem existsUnique_finMulChar_quadratic (F : Type u) (L : Type v) [Field F] [Finite F]
    [Field L] (hF2 : ringChar F ≠ 2) (hL2 : (2 : L) ≠ 0) :
    ∃! η : MulChar F L, η ≠ 1 ∧ η ^ 2 = 1 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let η₀ : MulChar F L := (quadraticChar F).ringHomComp (Int.castRingHom L)
  have hη₀1 : η₀ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hF2
    intro h1
    have := congrArg (fun f : MulChar F L => f a) h1
    simp only [η₀, MulChar.ringHomComp_apply, ha, map_neg, map_one, MulChar.one_apply_coe] at this
    exact hL2 (by linear_combination -this)
  exact ⟨η₀, ⟨hη₀1, ((quadraticChar_isQuadratic F).comp _).sq_eq_one⟩,
    fun η ⟨h1, h2⟩ => mulChar_quadratic_eq_quadraticChar hF2 h1 h2⟩

/-- Value at `-1` of any nontrivial quadratic character `η : MulChar F L` in odd characteristic. -/
theorem finMulChar_quadratic_neg_one {F : Type u} {L : Type v} [Field F] [Fintype F] [Field L]
    (hF2 : ringChar F ≠ 2) {η : MulChar F L} (hη1 : η ≠ 1) (hη2 : η ^ 2 = 1) :
    η (-1) = (-1 : L) ^ ((Fintype.card F - 1) / 2) := by
  classical
  rw [mulChar_quadratic_eq_quadraticChar hF2 hη1 hη2, MulChar.ringHomComp_apply,
    quadraticChar_neg_one hF2, ZMod.χ₄_eq_neg_one_pow (FiniteField.odd_card_of_char_ne_two hF2)]
  have hodd := FiniteField.odd_card_of_char_ne_two hF2
  have hdiv : Fintype.card F / 2 = (Fintype.card F - 1) / 2 := by omega
  simp only [hdiv, Int.coe_castRingHom, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- **Quadratic Gauss Sum Law (Gauss 1801/1811):** for any odd-characteristic finite field `F`,
any nontrivial quadratic character `η : MulChar F L`, and any nontrivial additive character `ψ`,
`gaussSum η ψ ^ 2 = (-1) ^ ((q - 1) / 2) * q`. -/
theorem finGaussSum_quadratic_sq {F : Type u} {L : Type v} [Field F] [Fintype F]
    [Field L] (hF2 : ringChar F ≠ 2) {η : MulChar F L} (hη1 : η ≠ 1) (hη2 : η ^ 2 = 1)
    {ψ : AddChar F L} (hψ : ψ ≠ 1) :
    gaussSum η ψ ^ 2 = (-1 : L) ^ ((Fintype.card F - 1) / 2) * (Fintype.card F : L) := by
  rw [gaussSum_sq hη1 (MulChar.isQuadratic_iff_sq_eq_one.mpr hη2)
    (AddChar.IsPrimitive.of_ne_one hψ), finMulChar_quadratic_neg_one hF2 hη1 hη2]

/-! ### Multi-variable Jacobi sums -/

/-- Multi-variable Jacobi sum on the affine hyperplane `∑ i : Fin k, x i = c` in `F ^ k`. -/
@[expose] def finJacobiSumAt {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {k : ℕ} (c : F) (χ : Fin k → MulChar F L) : L :=
  ∑ x : Fin k → F, if ∑ i : Fin k, x i = c then ∏ i : Fin k, χ i (x i) else 0

/-- Standard `k`-variable Jacobi sum `J(χ₀, …, χ_{k-1}) = ∑_{x₀ + ⋯ + x_{k-1} = 1} ∏ χ_i(x_i)`. -/
@[expose] def finJacobiSum {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {k : ℕ} (χ : Fin k → MulChar F L) : L :=
  finJacobiSumAt (1 : F) χ

/-- Homogeneous `k`-variable Jacobi sum
`J₀(χ₀, …, χ_{k-1}) = ∑_{x₀ + ⋯ + x_{k-1} = 0} ∏ χ_i(x_i)`. -/
@[expose] def finJacobiSumZero {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {k : ℕ} (χ : Fin k → MulChar F L) : L :=
  finJacobiSumAt (0 : F) χ

theorem finJacobiSum_fin0 {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] (χ₀ : Fin 0 → MulChar F L) : finJacobiSum χ₀ = 0 := by
  unfold finJacobiSum finJacobiSumAt
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one, ↓reduceIte, Finset.sum_const_zero]

theorem finJacobiSumZero_fin0 {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] (χ₀ : Fin 0 → MulChar F L) : finJacobiSumZero χ₀ = 1 := by
  unfold finJacobiSumZero finJacobiSumAt
  simp only [Finset.univ_eq_empty, Finset.sum_empty, ↓reduceIte, Finset.prod_empty,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_smul]

theorem finJacobiSum_fin1 {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] (χ₁ : Fin 1 → MulChar F L) : finJacobiSum χ₁ = 1 := by
  unfold finJacobiSum finJacobiSumAt
  rw [Fintype.sum_eq_single (fun _ => (1 : F))]
  · simp only [Fin.sum_univ_one, ↓reduceIte, Fin.prod_univ_one, map_one]
  · intro x hx
    apply ite_eq_right
    intro hs
    apply hx
    funext i
    rw [Fin.eq_zero i]
    simpa only [Fin.sum_univ_one] using hs

theorem finJacobiSumZero_fin1 {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] (χ₁ : Fin 1 → MulChar F L) : finJacobiSumZero χ₁ = 0 := by
  unfold finJacobiSumZero finJacobiSumAt
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with hs
  · rw [Fin.sum_univ_one] at hs
    rw [Fin.prod_univ_one, hs, MulChar.map_zero]
  · rfl

/-- Pointwise evaluation of a finite product of multiplicative characters at a unit. -/
theorem mulChar_prod_apply_unit {F : Type u} {L : Type v} {ι : Type*}
    [CommMonoid F] [CommMonoidWithZero L] (s : Finset ι) (χ : ι → MulChar F L) (a : Fˣ) :
    (∏ i ∈ s, χ i) (a : F) = ∏ i ∈ s, χ i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, MulChar.one_apply_coe]
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.prod_insert his, MulChar.mul_apply, ih]

/-- Unit scaling law `J_a(χ) = (∏ i, χ i)(a) * J(χ)` for `a : Fˣ`. -/
theorem finJacobiSumAt_unit_smul {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {k : ℕ} (χ : Fin k → MulChar F L) (a : Fˣ) :
    finJacobiSumAt a.val χ = (∏ i : Fin k, χ i) a * finJacobiSum χ := by
  unfold finJacobiSum finJacobiSumAt
  rw [Finset.mul_sum]
  let e : (Fin k → F) ≃ (Fin k → F) :=
    { toFun := fun y i => a.val * y i
      invFun := fun x i => a⁻¹.val * x i
      left_inv := fun y => funext fun i => by simp only [← mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun x => funext fun i => by simp only [← mul_assoc, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_mul] }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsum_iff : (∑ i : Fin k, e y i = a.val) ↔ (∑ i : Fin k, y i = 1) := by
    simp only [e, Equiv.coe_fn_mk, ← Finset.mul_sum]
    exact ⟨fun h => mul_left_cancel₀ a.ne_zero (h.trans (mul_one a.val).symm),
      fun h => by rw [h, mul_one]⟩
  by_cases hy : ∑ i : Fin k, y i = 1
  · rw [ite_eq_left (hsum_iff.mpr hy), ite_eq_left hy, mulChar_prod_apply_unit,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => map_mul (χ i) a.val (y i)
  · rw [ite_eq_right (mt hsum_iff.mp hy), ite_eq_right hy, mul_zero]

/-- **Universal Gauss–Jacobi Master Identity** (valid for ALL `k : ℕ`, ALL `χ`, and ALL `ψ`):
`∏ i, gaussSum (χ i) ψ = J₀(χ) + J(χ) * gaussSum (∏ i, χ i) ψ`. -/
theorem prod_finGaussSum_eq_jacobi_master {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] {k : ℕ} (χ : Fin k → MulChar F L) (ψ : AddChar F L) :
    ∏ i : Fin k, gaussSum (χ i) ψ =
      finJacobiSumZero χ + finJacobiSum χ * gaussSum (∏ i : Fin k, χ i) ψ := by
  have hexp : ∏ i : Fin k, gaussSum (χ i) ψ =
      ∑ x : Fin k → F, (∏ i : Fin k, χ i (x i)) * ψ (∑ i : Fin k, x i) := by
    simp_rw [gaussSum]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, Cslib.ForMathlib.AddChar.map_sum_eq_prod]
  have hgroup : ∑ x : Fin k → F, (∏ i : Fin k, χ i (x i)) * ψ (∑ i : Fin k, x i) =
      ∑ c : F, finJacobiSumAt c χ * ψ c := by
    unfold finJacobiSumAt
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (∑ i : Fin k, x i)]
    · simp only [↓reduceIte]
    · intro c _ hc
      simp only [hc.symm, ↓reduceIte, zero_mul]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  rw [hexp, hgroup, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)), add_comm]
  congr 1
  · rw [AddChar.map_zero_eq_one, mul_one]; rfl
  · rw [gaussSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)),
      MulChar.map_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    let a : Fˣ := Units.mk0 c (Finset.ne_of_mem_erase hc)
    change finJacobiSumAt a.val χ * ψ a.val = finJacobiSum χ * ((∏ i : Fin k, χ i) a.val * ψ a.val)
    rw [finJacobiSumAt_unit_smul χ a]
    ring

private theorem sum_finJacobiSumAt_eq_zero {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] {k : ℕ} (hk : 1 ≤ k) {χ : Fin k → MulChar F L}
    (hnt : ∀ i : Fin k, χ i ≠ 1) :
    finJacobiSumZero χ + finJacobiSum χ * ∑ a : F, (∏ i : Fin k, χ i) a = 0 := by
  have hm := prod_finGaussSum_eq_jacobi_master χ (1 : AddChar F L)
  have hlhs : ∏ i : Fin k, gaussSum (χ i) (1 : AddChar F L) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (gaussSum_one_right (hnt ⟨0, hk⟩))
  have hrhs : gaussSum (∏ i : Fin k, χ i) (1 : AddChar F L) = ∑ a : F, (∏ i : Fin k, χ i) a := by
    simp only [gaussSum, one_apply, mul_one]
  rw [hlhs, hrhs] at hm
  exact hm.symm

theorem fin_init_mulChar_nondeg {M : Type*} [CommGroup M]
    {n : ℕ} {χ : Fin (n + 1) → M}
    (hnt : ∀ i : Fin (n + 1), χ i ≠ 1) (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    (∀ i : Fin n, Fin.init χ i ≠ 1) ∧
      (∏ i : Fin n, Fin.init χ i = (χ (Fin.last n))⁻¹) ∧
      (∏ i : Fin n, Fin.init χ i ≠ 1) := by
  have hp : ∏ i : Fin n, Fin.init χ i = (χ (Fin.last n))⁻¹ :=
    eq_inv_of_mul_eq_one_left <| by
      change (∏ i : Fin n, χ i.castSucc) * χ (Fin.last n) = 1
      rwa [← Fin.prod_univ_castSucc]
  exact ⟨fun i => hnt i.castSucc, hp, hp ▸ inv_ne_one.mpr (hnt (Fin.last n))⟩

theorem map_finJacobiSumAt {F : Type u} {L : Type v} {K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [Field K] (φ : L →+* K) {k : ℕ} (c : F)
    (χ : Fin k → MulChar F L) :
    φ (finJacobiSumAt c χ) = finJacobiSumAt c (fun i => (χ i).ringHomComp φ) := by
  simp only [finJacobiSumAt, map_sum, apply_ite φ, map_prod, map_zero, MulChar.ringHomComp_apply]

/-- Vanishing of the homogeneous Jacobi sum when `∏ χ i ≠ 1`. -/
theorem finJacobiSumZero_eq_zero_of_prod_ne_one {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] {k : ℕ} (hk : 1 ≤ k) {χ : Fin k → MulChar F L}
    (hnt : ∀ i : Fin k, χ i ≠ 1) (hprod : ∏ i : Fin k, χ i ≠ 1) :
    finJacobiSumZero χ = 0 := by
  have hsum := sum_finJacobiSumAt_eq_zero hk hnt
  rw [MulChar.sum_eq_zero_of_ne_one hprod, mul_zero, add_zero] at hsum
  exact hsum

/-- Non-degenerate multi-variable Gauss–Jacobi factorization (`∏ χ i ≠ 1`). -/
theorem prod_finGaussSum_eq_mul_finJacobiSum {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] {k : ℕ} (hk : 1 ≤ k) {χ : Fin k → MulChar F L}
    (hnt : ∀ i : Fin k, χ i ≠ 1) (hprod : ∏ i : Fin k, χ i ≠ 1) (ψ : AddChar F L) :
    ∏ i : Fin k, gaussSum (χ i) ψ = gaussSum (∏ i : Fin k, χ i) ψ * finJacobiSum χ := by
  rw [prod_finGaussSum_eq_jacobi_master χ ψ, finJacobiSumZero_eq_zero_of_prod_ne_one hk hnt hprod,
    zero_add, mul_comm]

theorem ringHomComp_tuple_nondeg {F : Type u} {L : Type v} {K : Type*} [Field F]
    [Field L] [Field K] (φ : L →+* K) {k : ℕ} {χ : Fin k → MulChar F L}
    (hnt : ∀ i : Fin k, χ i ≠ 1) (hprod : ∏ i : Fin k, χ i ≠ 1) :
    (∀ i : Fin k, (χ i).ringHomComp φ ≠ 1) ∧
      (∏ i : Fin k, (χ i).ringHomComp φ) ≠ 1 := by
  refine ⟨fun i => (MulChar.ringHomComp_ne_one_iff φ.injective).mpr (hnt i), ?_⟩
  have hmp : (∏ i : Fin k, (χ i).ringHomComp φ) = (∏ i : Fin k, χ i).ringHomComp φ :=
    (map_prod (MulChar.ringHomCompHom φ) χ Finset.univ).symm
  rw [hmp]
  exact (MulChar.ringHomComp_ne_one_iff φ.injective).mpr hprod

/-- Exact algebraic norm `J(χ) * J(χ⁻¹) = q ^ (k - 1)` for non-degenerate `χ` over any `CharZero`
field `L`. -/
theorem finJacobiSum_mul_inv_nondeg {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [CharZero L] {k : ℕ} (hk : 1 ≤ k)
    {χ : Fin k → MulChar F L} (hnt : ∀ i : Fin k, χ i ≠ 1) (hprod : ∏ i : Fin k, χ i ≠ 1) :
    finJacobiSum χ * finJacobiSum (fun i => (χ i)⁻¹) = (Fintype.card F : L) ^ (k - 1) := by
  let K := AlgebraicClosure L
  let φ : L →+* K := algebraMap L K
  let χK : Fin k → MulChar F K := fun i => (χ i).ringHomComp φ
  obtain ⟨hntK, hprodK⟩ := ringHomComp_tuple_nondeg φ hnt hprod
  have hntK_inv : ∀ i : Fin k, (χK i)⁻¹ ≠ 1 := fun i => inv_ne_one.mpr (hntK i)
  have hprodK_inv : ∏ i : Fin k, (χK i)⁻¹ ≠ 1 := by
    rw [Finset.prod_inv_distrib]; exact inv_ne_one.mpr hprodK
  obtain ⟨ψ, hψ⟩ := exists_finAddChar_ne_one F K
  have hψp : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hf1 := prod_finGaussSum_eq_mul_finJacobiSum hk hntK hprodK ψ
  have hf2 := prod_finGaussSum_eq_mul_finJacobiSum hk hntK_inv hprodK_inv ψ⁻¹
  have hlhs_prod : (∏ i : Fin k, gaussSum (χK i) ψ) *
      (∏ i : Fin k, gaussSum (χK i)⁻¹ ψ⁻¹) = (Fintype.card F : K) ^ k := by
    rw [← Finset.prod_mul_distrib]
    have hcongr : (∏ i : Fin k, gaussSum (χK i) ψ * gaussSum (χK i)⁻¹ ψ⁻¹) =
        ∏ _i : Fin k, (Fintype.card F : K) :=
      Finset.prod_congr rfl fun i _ => gaussSum_mul_gaussSum_eq_card (hntK i) hψp
    rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrhs_prod : (gaussSum (∏ i : Fin k, χK i) ψ * finJacobiSum χK) *
      (gaussSum (∏ i : Fin k, (χK i)⁻¹) ψ⁻¹ * finJacobiSum (fun i => (χK i)⁻¹)) =
      (Fintype.card F : K) * (finJacobiSum χK * finJacobiSum (fun i => (χK i)⁻¹)) := by
    rw [Finset.prod_inv_distrib]
    have hgnorm := gaussSum_mul_gaussSum_eq_card hprodK hψp
    linear_combination (finJacobiSum χK * finJacobiSum (fun i => (χK i)⁻¹)) * hgnorm
  have hq_ne0 : (Fintype.card F : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero Fintype.card_ne_zero).ne'
  have hpow_split :
      (Fintype.card F : K) ^ k = (Fintype.card F : K) * (Fintype.card F : K) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hK_eq : finJacobiSum χK * finJacobiSum (fun i => (χK i)⁻¹) =
      (Fintype.card F : K) ^ (k - 1) :=
    mul_left_cancel₀ hq_ne0 (by rw [← hrhs_prod, ← hf1, ← hf2, hlhs_prod, hpow_split])
  apply φ.injective
  unfold finJacobiSum at hK_eq ⊢
  rw [map_mul, map_pow, map_natCast, map_finJacobiSumAt φ 1 χ,
    map_finJacobiSumAt φ 1 (fun i => (χ i)⁻¹)]
  simpa only [← MulChar.ringHomComp_inv] using hK_eq

/-- Reduction of the homogeneous Jacobi sum `J₀(χ)` to the `n`-variable `J(Fin.init χ)`. -/
theorem finJacobiSumZero_eq_pred_mul_init {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] {n : ℕ} {χ : Fin (n + 1) → MulChar F L}
    (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    finJacobiSumZero χ =
      ((Fintype.card F : L) - 1) * χ (Fin.last n) (-1) * finJacobiSum (Fin.init χ) := by
  have hinit_prod : ∏ i : Fin n, Fin.init χ i = (χ (Fin.last n))⁻¹ :=
    eq_inv_of_mul_eq_one_left <| by
      change (∏ i : Fin n, χ i.castSucc) * χ (Fin.last n) = 1
      rwa [← Fin.prod_univ_castSucc]
  unfold finJacobiSumZero finJacobiSumAt
  let eqv : (Fin n → F) × F ≃ (Fin (n + 1) → F) :=
    { toFun := fun p => Fin.snoc p.fst p.snd
      invFun := fun x => (Fin.init x, x (Fin.last n))
      left_inv := fun p => Prod.ext (by simp only [Fin.init_snoc]) (by simp only [Fin.snoc_last])
      right_inv := fun x => Fin.snoc_init_self x }
  rw [← Equiv.sum_comp eqv]
  trans ∑ z : F, ∑ y : Fin n → F,
      if (∑ i : Fin n, y i) + z = 0 then
        (∏ i : Fin n, Fin.init χ i (y i)) * χ (Fin.last n) z else 0
  · refine ((Fintype.sum_prod_type' fun y z =>
        if ∑ i : Fin (n + 1), eqv (y, z) i = 0 then
          ∏ i : Fin (n + 1), χ i (eqv (y, z) i) else 0).trans
        Finset.sum_comm).trans ?_
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by
      simp only [eqv, Equiv.coe_fn_mk, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)),
    Finset.sum_eq_zero (s := Finset.univ)
      (fun y _ => by rw [MulChar.map_zero, mul_zero, ite_self]),
    add_zero]
  have hunits : (∑ z ∈ Finset.univ.erase (0 : F), ∑ y : Fin n → F,
      if (∑ i : Fin n, y i) + z = 0 then
        (∏ i : Fin n, Fin.init χ i (y i)) * χ (Fin.last n) z else 0) =
      ∑ _a : Fˣ, χ (Fin.last n) (-1) * finJacobiSum (Fin.init χ) := by
    refine Finset.sum_bij (fun z hz => -Units.mk0 z (Finset.ne_of_mem_erase hz))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Units.val (neg_inj.mp h))
      (fun a _ => ⟨(-a).val, Finset.mem_erase.mpr ⟨(-a).ne_zero, Finset.mem_univ _⟩,
        Units.ext (by change -(Units.mk0 (-a).val _) = a.val; rw [Units.mk0_val, Units.val_neg,
          neg_neg])⟩)
      (fun z hz => ?_)
    set a : Fˣ := -Units.mk0 z (Finset.ne_of_mem_erase hz)
    have hz_eq : z = (-a).val := by
      change z = (- -Units.mk0 z (Finset.ne_of_mem_erase hz)).val; rw [neg_neg]; rfl
    have hterm : ∀ y : Fin n → F,
        (if (∑ i : Fin n, y i) + z = 0 then
          (∏ i : Fin n, Fin.init χ i (y i)) * χ (Fin.last n) z else 0) =
        (if ∑ i : Fin n, y i = a.val then
          ∏ i : Fin n, Fin.init χ i (y i) else 0) *
          χ (Fin.last n) (-a).val := fun y => by
      have hcond : ((∑ i : Fin n, y i) + z = 0) ↔ (∑ i : Fin n, y i = a.val) := by
        rw [hz_eq, Units.val_neg]; constructor <;> intro h <;> linear_combination h
      by_cases hy : ∑ i : Fin n, y i = a.val
      · rw [ite_eq_left (hcond.mpr hy), ite_eq_left hy, hz_eq]
      · rw [ite_eq_right (mt hcond.mp hy), ite_eq_right hy, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul]
    change finJacobiSumAt a.val (Fin.init χ) * χ (Fin.last n) (-a).val = _
    rw [finJacobiSumAt_unit_smul (Fin.init χ) a, hinit_prod, Units.val_neg a, ← neg_one_mul,
      map_mul (χ (Fin.last n))]
    have hcancel : (χ (Fin.last n))⁻¹ a * χ (Fin.last n) a = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply_coe]
    linear_combination χ (Fin.last n) (-1) * finJacobiSum (Fin.init χ) * hcancel
  rw [hunits, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_units,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one, mul_assoc]

/-- Homogeneous relation `J₀(χ) = -(q - 1) * J(χ)` when `∏ χ i = 1` and each `χ i ≠ 1`. -/
theorem finJacobiSumZero_eq_neg_pred_mul_finJacobiSum {F : Type u} {L : Type v} [Field F]
    [Fintype F] [DecidableEq F] [Field L] {n : ℕ} {χ : Fin (n + 1) → MulChar F L}
    (hnt : ∀ i : Fin (n + 1), χ i ≠ 1) (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    finJacobiSumZero χ = -((Fintype.card F : L) - 1) * finJacobiSum χ := by
  have hs := sum_finJacobiSumAt_eq_zero (Nat.le_add_left 1 n) hnt
  rw [hprod, MulChar.sum_one_eq_card_units, Fintype.card_units, Nat.cast_sub Fintype.card_pos,
    Nat.cast_one] at hs
  linear_combination hs

/-- Homogeneous reduction `J(χ) = -χ_n(-1) * J(Fin.init χ)` when `∏ χ i = 1`. -/
theorem finJacobiSum_eq_neg_mul_init {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [CharZero L] {n : ℕ} {χ : Fin (n + 1) → MulChar F L}
    (hnt : ∀ i : Fin (n + 1), χ i ≠ 1) (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    finJacobiSum χ = -χ (Fin.last n) (-1) * finJacobiSum (Fin.init χ) := by
  have hj0_1 := finJacobiSumZero_eq_neg_pred_mul_finJacobiSum hnt hprod
  have hj0_2 := finJacobiSumZero_eq_pred_mul_init hprod
  have hqm1_ne0 : ((Fintype.card F : L) - 1) ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_sub Fintype.card_pos]
    exact Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  apply mul_left_cancel₀ hqm1_ne0
  linear_combination hj0_1 - hj0_2

/-- Homogeneous Gauss–Jacobi factorization `∏ G(χ i, ψ) = -q * J(χ)` for `∏ χ i = 1`, `ψ ≠ 1`. -/
theorem prod_finGaussSum_eq_neg_card_mul_finJacobiSum {F : Type u} {L : Type v} [Field F]
    [Fintype F] [DecidableEq F] [Field L] {n : ℕ} {χ : Fin (n + 1) → MulChar F L}
    (hnt : ∀ i : Fin (n + 1), χ i ≠ 1) (hprod : ∏ i : Fin (n + 1), χ i = 1)
    {ψ : AddChar F L} (hψ : ψ ≠ 1) :
    ∏ i : Fin (n + 1), gaussSum (χ i) ψ = -(Fintype.card F : L) * finJacobiSum χ := by
  have hm := prod_finGaussSum_eq_jacobi_master χ ψ
  rw [hprod, gaussSum_one_left hψ, finJacobiSumZero_eq_neg_pred_mul_finJacobiSum hnt hprod] at hm
  linear_combination hm

/-- Homogeneous Gauss–Jacobi factorization `∏ G(χ i, ψ) = q * χ_n(-1) * J(Fin.init χ)`. -/
theorem prod_finGaussSum_eq_card_mul_init {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [CharZero L] {n : ℕ} {χ : Fin (n + 1) → MulChar F L}
    (hnt : ∀ i : Fin (n + 1), χ i ≠ 1) (hprod : ∏ i : Fin (n + 1), χ i = 1)
    {ψ : AddChar F L} (hψ : ψ ≠ 1) :
    ∏ i : Fin (n + 1), gaussSum (χ i) ψ =
      (Fintype.card F : L) * χ (Fin.last n) (-1) * finJacobiSum (Fin.init χ) := by
  rw [prod_finGaussSum_eq_neg_card_mul_finJacobiSum hnt hprod hψ,
    finJacobiSum_eq_neg_mul_init hnt hprod]
  ring

/-- Exact algebraic norm `J(Fin.init χ) * J((Fin.init χ)⁻¹) = q ^ (n - 1)` in the homogeneous
case. -/
theorem finJacobiSum_init_mul_inv_homog {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [CharZero L] {n : ℕ} (hn : 1 ≤ n)
    {χ : Fin (n + 1) → MulChar F L} (hnt : ∀ i : Fin (n + 1), χ i ≠ 1)
    (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    finJacobiSum (Fin.init χ) * finJacobiSum (fun i => (Fin.init χ i)⁻¹) =
      (Fintype.card F : L) ^ (n - 1) := by
  obtain ⟨hinit_nt, _, hinit_prod_ne⟩ := fin_init_mulChar_nondeg hnt hprod
  exact finJacobiSum_mul_inv_nondeg hn hinit_nt hinit_prod_ne

/-- Exact algebraic norm `J(χ) * J(χ⁻¹) = q ^ (n - 1)` for homogeneous `χ` (`∏ χ i = 1`). -/
theorem finJacobiSum_mul_inv_homog {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [CharZero L] {n : ℕ} (hn : 1 ≤ n)
    {χ : Fin (n + 1) → MulChar F L} (hnt : ∀ i : Fin (n + 1), χ i ≠ 1)
    (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    finJacobiSum χ * finJacobiSum (fun i => (χ i)⁻¹) = (Fintype.card F : L) ^ (n - 1) := by
  have hprod_inv : ∏ i : Fin (n + 1), (χ i)⁻¹ = 1 := by
    rw [Finset.prod_inv_distrib, hprod, inv_one]
  have hnt_inv : ∀ i : Fin (n + 1), (χ i)⁻¹ ≠ 1 := fun i => inv_ne_one.mpr (hnt i)
  have hj_rel := finJacobiSum_eq_neg_mul_init hnt hprod
  have hj_rel_inv := finJacobiSum_eq_neg_mul_init hnt_inv hprod_inv
  have hnorm_init := finJacobiSum_init_mul_inv_homog hn hnt hprod
  have hsign_cancel : (-χ (Fin.last n) (-1)) * (-(χ (Fin.last n))⁻¹ (-1)) = 1 := by
    rw [neg_mul_neg, ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply isUnit_neg_one]
  rw [hj_rel, hj_rel_inv]
  change (-χ (Fin.last n) (-1) * finJacobiSum (Fin.init χ)) *
      (-(χ (Fin.last n))⁻¹ (-1) * finJacobiSum (fun i => (Fin.init χ i)⁻¹)) = _
  linear_combination finJacobiSum (Fin.init χ) * finJacobiSum (fun i => (Fin.init χ i)⁻¹) *
    hsign_cancel + hnorm_init

end Cslib.NumberTheory.GaussJacobiAndWeil

end
