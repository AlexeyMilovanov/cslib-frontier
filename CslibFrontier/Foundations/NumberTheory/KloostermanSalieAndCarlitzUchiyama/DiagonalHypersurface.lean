/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.TraceAndGaussSums

import CslibFrontier.Foundations.NumberTheory.GaussJacobiAndWeil.WeilDiagonalCount

/-!
# Weil (1949) Diagonal Hypersurface Point-Count Bounds

This module proves Weil's (1949) exponential-sum bound for the number of solutions to a diagonal
equation `∑ i : Fin n, a i * x i ^ d i = b` over an arbitrary finite field `F`, covering both the
inhomogeneous case `b ≠ 0` and the homogeneous case `b = 0`.

## Main results

* `Cslib.NumberTheory.abs_card_diagonal_hypersurface_sub_le`: combined inhomogeneous (`b ≠ 0`) and
  homogeneous (`b = 0`) Weil (1949) diagonal hypersurface point-count bound.

## Implementation notes

The cyclic generator `GaussJacobiAndWeil.exists_finMulChar_generator` and the `d`-th power fiber
formula `GaussJacobiAndWeil.card_pow_eq_char_sum` yield the `e = gcd(d, |F| - 1)` characters
trivial on `d`-th powers directly inside `MulChar F ℂ` (`exists_pow_char_gauss_expansion`, kept
`private`). Character orthogonality reduces both `b ≠ 0` and `b = 0` to `Fintype.piFinset` sums of
products of `n` Gauss sums, where `b = 0` additionally forces the product of the `n` characters to
be trivial (eliminating one coordinate `j`).

## References

* A. Weil, *Numbers of solutions of equations in finite fields*, Bull. Amer. Math. Soc. 55 (1949),
  497–508.
-/

public section

namespace Cslib.NumberTheory

open Finset
open scoped BigOperators

universe u

section DiagonalHypersurface

variable (F : Type u) [Field F] [Fintype F]

private theorem exists_pow_char_gauss_expansion {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ S : Finset (MulChar F ℂ),
      #S = Nat.gcd d (Fintype.card F - 1) - 1 ∧
      (∀ χ ∈ S, χ ≠ 1) ∧
      ∀ {c : F}, c ≠ 0 →
        (∑ x : F, ψ (c * x ^ d)) = ∑ χ ∈ S, χ⁻¹ c * gaussSum χ ψ := by
  classical
  let e := Nat.gcd d (Fintype.card F - 1)
  have hM_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have he_dvd_M : e ∣ Fintype.card F - 1 := Nat.gcd_dvd_right d (Fintype.card F - 1)
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_right d hM_pos
  have : NeZero e := ⟨he_pos.ne'⟩
  obtain ⟨χ₁, hχ₁_ord, _⟩ := GaussJacobiAndWeil.exists_finMulChar_generator F ℂ
  let χ_e : MulChar F ℂ := χ₁ ^ ((Fintype.card F - 1) / e)
  have hχe_ord : orderOf χ_e = e := by
    have : Finite (MulChar F ℂ) :=
      Nat.finite_of_card_ne_zero (by rw [GaussJacobiAndWeil.card_finMulChar]; omega)
    dsimp only [χ_e]
    rw [orderOf_pow, hχ₁_ord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd he_dvd_M),
      Nat.div_div_self he_dvd_M hM_pos.ne']
  have hpow_inj : Function.Injective (fun k : ZMod e => χ_e ^ ZMod.val k) := by
    intro k₁ k₂ hk
    exact ZMod.val_injective e (pow_injOn_Iio_orderOf
      (hχe_ord.symm ▸ ZMod.val_lt k₁) (hχe_ord.symm ▸ ZMod.val_lt k₂) hk)
  let S : Finset (MulChar F ℂ) := (univ.erase (0 : ZMod e)).image (fun k : ZMod e => χ_e ^ k.val)
  have hS_card : #S = e - 1 := by
    rw [card_image_of_injective _ hpow_inj, card_erase_of_mem (mem_univ (0 : ZMod e)),
      card_univ, ZMod.card]
  have hS_ne1 : ∀ χ ∈ S, χ ≠ 1 := by
    intro χ hχ h1
    obtain ⟨k, hk_mem, rfl⟩ := mem_image.mp hχ
    exact (mem_erase.mp hk_mem).1 (hpow_inj (h1.trans (by simp)))
  refine ⟨S, hS_card, hS_ne1, fun {c} hc => ?_⟩
  have hgroup : (∑ x : F, ψ (c * x ^ d)) =
      ∑ y : F, ((#{x : F | x ^ d = y} : ℕ) : ℂ) * ψ (c * y) := by
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset F)) (t := (univ : Finset F))
      (g := fun x : F => x ^ d) (f := fun x : F => ψ (c * x ^ d)) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
  rw [hgroup]
  simp_rw [GaussJacobiAndWeil.card_pow_eq_char_sum (L := ℂ) hd rfl hχe_ord, sum_mul]
  rw [sum_comm, ← add_sum_erase univ _ (mem_univ (0 : ZMod e))]
  have hk0 : (∑ y : F,
      (if (0 : ZMod e) = 0 ∧ y = 0 then (1 : ℂ) else (χ_e ^ (0 : ZMod e).val) y) * ψ (c * y)) =
      0 := by
    have h1 : ∀ y : F,
        (if (0 : ZMod e) = 0 ∧ y = 0 then (1 : ℂ) else (χ_e ^ (0 : ZMod e).val) y) * ψ (c * y) =
          ψ (c * y) := fun y => by
      by_cases hy : y = 0
      · simp [hy]
      · simp [hy, MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)]
    rw [sum_congr rfl fun y _ => h1 y]
    exact sum_addChar_mul_left_eq_zero hψ hc
  rw [hk0, zero_add, sum_image (fun _ _ _ _ h => hpow_inj h)]
  refine sum_congr rfl fun k hk => ?_
  have hk0' : k ≠ 0 := (mem_erase.mp hk).1
  simp_rw [ite_eq_right (fun h : k = 0 ∧ _ => hk0' h.1)]
  rw [gaussSum, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ fun y => ?_
  change (χ_e ^ k.val) y * ψ (c * y) =
    (χ_e ^ k.val)⁻¹ c * ((χ_e ^ k.val) (c * y) * ψ (c * y))
  rw [map_mul (χ_e ^ k.val), ← mul_assoc, ← mul_assoc]
  have hinv_c : (χ_e ^ k.val)⁻¹ c * (χ_e ^ k.val) c = 1 := by
    rw [← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply (IsUnit.mk0 c hc)]
  rw [hinv_c, one_mul]

private theorem norm_prod_inv_mul_gaussSum_eq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ}
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) (χv : Fin n → MulChar F ℂ)
    (hχ : ∀ i, χv i ≠ 1) :
    ‖(∏ i : Fin n, (χv i)⁻¹ (a i)) * ∏ i : Fin n, gaussSum (χv i) ψ‖ =
      (Real.sqrt (Fintype.card F)) ^ n := by
  rw [norm_mul, norm_prod, norm_prod]
  have h1 : ∀ i ∈ (univ : Finset (Fin n)), ‖(χv i)⁻¹ (a i)‖ = 1 :=
    fun i _ => mulChar_unit_norm_one (χv i)⁻¹ (Units.mk0 (a i) (ha i))
  have h2 : ∀ i ∈ (univ : Finset (Fin n)), ‖gaussSum (χv i) ψ‖ = Real.sqrt (Fintype.card F) :=
    fun i _ => ((gaussSum_norm_sq hψ (χv i)).2 (hχ i)).2
  rw [prod_congr rfl h1, prod_const_one, one_mul, prod_congr rfl h2, prod_const, card_univ,
    Fintype.card_fin]

section DiagonalHelpers

variable [DecidableEq F]

private theorem sum_units_diag_factor (ψ : AddChar F ℂ) (b : F) {n : ℕ}
    (a : Fin n → F) (χv : Fin n → MulChar F ℂ) :
    (∑ t : Fˣ, ψ (-b * (t : F)) *
        ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
          ∏ i, gaussSum (χv i) ψ)) =
      ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ) *
        ∑ t : Fˣ, ψ (-b * (t : F)) * ((∏ i, (χv i)⁻¹) (t : F)) := by
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

private theorem diagonal_hypersurface_orthogonality {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ}
    (a : Fin n → F) (d : Fin n → ℕ) (target : F) :
    (Fintype.card F : ℂ) *
        ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) -
        (Fintype.card F : ℂ) ^ n =
      ∑ t : Fˣ, ψ (-target * (t : F)) *
        ∏ i : Fin n, ∑ x : F, ψ ((t : F) * a i * x ^ d i) := by
  let q := Fintype.card F
  have htotal :
      (∑ t : F, ψ (-target * t) * ∏ i : Fin n, ∑ x : F, ψ (t * a i * x ^ d i)) =
        (q : ℂ) * ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) := by
    have hprod_expand : ∀ t : F,
        ψ (-target * t) * (∏ i : Fin n, ∑ x : F, ψ (t * a i * x ^ d i)) =
          ∑ x : Fin n → F, ψ (t * ((∑ i : Fin n, a i * x i ^ d i) - target)) := by
      intro t
      rw [Fintype.prod_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have hprod_psi : (∏ i : Fin n, ψ (t * a i * (x i) ^ d i)) =
          ψ (∑ i : Fin n, t * a i * (x i) ^ d i) := by
        have h := map_prod ψ.toMonoidHom
          (fun i : Fin n => Multiplicative.ofAdd (t * a i * (x i) ^ d i)) univ
        rw [← ofAdd_sum] at h
        exact h.symm
      rw [hprod_psi, ← ψ.map_add_eq_mul]
      congr 1
      rw [mul_sub]
      have htsum : t * ∑ i : Fin n, a i * (x i) ^ d i = ∑ i : Fin n, t * a i * (x i) ^ d i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [htsum]
      ring
    simp_rw [hprod_expand]
    rw [sum_comm]
    have hinner : ∀ x : Fin n → F,
        (∑ t : F, ψ (t * ((∑ i : Fin n, a i * x i ^ d i) - target))) =
          if ∑ i : Fin n, a i * x i ^ d i = target then (q : ℂ) else 0 := by
      intro x
      rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ), Nat.cast_ite, Nat.cast_zero]
      exact if_congr sub_eq_zero rfl rfl
    simp_rw [hinner]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  have ht0 : ψ (-target * 0) * (∏ _i : Fin n, ∑ _x : F, ψ (0 * a _i * _x ^ d _i)) =
      (q : ℂ) ^ n := by
    simp [q, ψ.map_zero_eq_one]
  have hsplit := sum_units_eq_sum_sub_zero
    (fun t : F => ψ (-target * t) * ∏ i : Fin n, ∑ x : F, ψ (t * a i * x ^ d i))
  rw [htotal, ht0] at hsplit
  exact hsplit.symm

omit [DecidableEq F] in
private theorem prod_pow_sum_eq_piFinset {ψ : AddChar F ℂ} {n : ℕ}
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) (d : Fin n → ℕ)
    (S : Fin n → Finset (MulChar F ℂ))
    (hS_exp : ∀ (i : Fin n) {c : F}, c ≠ 0 →
      (∑ x : F, ψ (c * x ^ d i)) = ∑ χ ∈ S i, χ⁻¹ c * gaussSum χ ψ)
    (t : Fˣ) :
    (∏ i : Fin n, ∑ x : F, ψ ((t : F) * a i * x ^ d i)) =
      ∑ χv ∈ Fintype.piFinset S,
        (∏ i : Fin n, (χv i)⁻¹ (a i)) * ((∏ i : Fin n, (χv i)⁻¹) (t : F)) *
          ∏ i : Fin n, gaussSum (χv i) ψ := by
  classical
  have hstep : ∀ i : Fin n,
      (∑ x : F, ψ ((t : F) * a i * x ^ d i)) =
        ∑ χ : ↥(S i), (χ.val)⁻¹ ((t : F) * a i) * gaussSum χ.val ψ := by
    intro i
    rw [hS_exp i (mul_ne_zero t.ne_zero (ha i)), ← sum_coe_sort (S i)]
  simp_rw [hstep]
  rw [Fintype.prod_sum]
  have hbij :
      (∑ χv : ∀ i : Fin n, ↥(S i),
          ∏ i : Fin n, ((χv i).val)⁻¹ ((t : F) * a i) * gaussSum (χv i).val ψ) =
        ∑ χv ∈ Fintype.piFinset S,
          ∏ i : Fin n, (χv i)⁻¹ ((t : F) * a i) * gaussSum (χv i) ψ := by
    refine sum_bij (fun χv _ i => (χv i).val) ?_ ?_ ?_ ?_
    · intro χv _
      rw [Fintype.mem_piFinset]
      exact fun i => (χv i).property
    · intro u₁ _ u₂ _ h
      funext i
      exact Subtype.ext (congrFun h i)
    · intro χv hχv
      exact ⟨fun i => ⟨χv i, Fintype.mem_piFinset.mp hχv i⟩, mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [hbij]
  refine sum_congr rfl fun χv _ => ?_
  have h1 : (∏ i : Fin n, (χv i)⁻¹ ((t : F) * a i) * gaussSum (χv i) ψ) =
      (∏ i : Fin n, (χv i)⁻¹ (a i)) * (∏ i : Fin n, (χv i)⁻¹ (t : F)) *
        ∏ i : Fin n, gaussSum (χv i) ψ := by
    simp_rw [map_mul]
    rw [prod_mul_distrib, prod_mul_distrib]
    ring
  rw [h1, ← GaussJacobiAndWeil.mulChar_prod_apply_unit univ (fun i => (χv i)⁻¹) t]

private theorem norm_diagonal_count_error_eq {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → F) (d : Fin n → ℕ) (target : F) :
    ‖(Fintype.card F : ℂ) *
        ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) -
        (Fintype.card F : ℂ) ^ n‖ =
      (Fintype.card F : ℝ) *
        |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℝ) -
          (Fintype.card F : ℝ) ^ (n - 1)| := by
  let q := Fintype.card F
  have hpow_n : (q : ℂ) ^ n = (q : ℂ) * (q : ℂ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow_n, ← mul_sub, norm_mul, Complex.norm_natCast]
  congr 1
  have hcast_eq :
      ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) - (q : ℂ) ^ (n - 1) =
        (((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℝ) -
          (q : ℝ) ^ (n - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hcast_eq, Complex.norm_real, Real.norm_eq_abs]

private theorem sqrt_pow_eq_mul_rpow {q : ℕ} (hq : 0 < q) (k : ℕ) :
    (Real.sqrt q) ^ k = (q : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  calc (Real.sqrt q) ^ k
      = ((q : ℝ) ^ (1 / 2 : ℝ)) ^ (k : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
    _ = (q : ℝ) ^ ((1 : ℝ) + ((k : ℝ) - 2) / 2) := by
          rw [← Real.rpow_mul hq_pos.le]
          congr 1
          ring
    _ = (q : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := by
          rw [Real.rpow_add hq_pos, Real.rpow_one]

private theorem abs_card_diagonal_hypersurface_ne_zero_sub_le
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) (ha : ∀ i, a i ≠ 0)
    (d : Fin n → ℕ)
    (S : Fin n → Finset (MulChar F ℂ))
    (hS_card : ∀ i, #(S i) = Nat.gcd (d i) (Fintype.card F - 1) - 1)
    (hS_ne1 : ∀ i, ∀ χ ∈ S i, χ ≠ 1)
    (hS_exp : ∀ i {c : F}, c ≠ 0 →
      (∑ x : F, ψ (c * x ^ d i)) = ∑ χ ∈ S i, χ⁻¹ c * gaussSum χ ψ)
    {b : F} (hb : b ≠ 0) :
    |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℝ) -
        (Fintype.card F : ℝ) ^ (n - 1)| ≤
      (∏ i : Fin n, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  classical
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  let TupSet : Finset (Fin n → MulChar F ℂ) := Fintype.piFinset S
  -- Phase 1: bound the inner character sum over `t : Fˣ` by `√q` for every tuple `χv`.
  have hsum_t_bound : ∀ χv ∈ TupSet,
      ‖∑ t : Fˣ, ψ (-b * (t : F)) * ((∏ i : Fin n, (χv i)⁻¹) (t : F))‖ ≤ Real.sqrt q := by
    intro χv _
    let χ_tot : MulChar F ℂ := ∏ i : Fin n, (χv i)⁻¹
    have hrew : (∑ t : Fˣ, ψ (-b * (t : F)) * χ_tot (t : F)) =
        gaussSum χ_tot (ψ.mulShift (-b)) := by
      dsimp only [gaussSum]
      have hu := sum_units_eq_sum_sub_zero (fun x => χ_tot x * (ψ.mulShift (-b)) x)
      rw [χ_tot.map_zero, zero_mul, sub_zero] at hu
      rw [← hu]
      exact sum_congr rfl fun t _ => by rw [AddChar.mulShift_apply, mul_comm]
    rw [hrew]
    have hψb : ψ.mulShift (-b) ≠ 1 :=
      (AddChar.IsPrimitive.of_ne_one hψ) (neg_ne_zero.mpr hb)
    by_cases hχ1 : χ_tot = 1
    · rw [(gaussSum_norm_sq hψb χ_tot).1 hχ1, norm_neg, norm_one]
      exact Real.one_le_sqrt.mpr (by exact_mod_cast hq_pos)
    · exact le_of_eq (((gaussSum_norm_sq hψb χ_tot).2 hχ1).2)
  -- Phase 2: apply the triangle inequality across all `χv ∈ TupSet` and divide by `q`.
  have hmain_norm :
      ‖(q : ℂ) * ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℕ) : ℂ) -
          (q : ℂ) ^ n‖ ≤
        (#TupSet : ℝ) * (Real.sqrt q) ^ (n + 1) := by
    rw [diagonal_hypersurface_orthogonality F hψ a d b]
    simp_rw [prod_pow_sum_eq_piFinset F a ha d S hS_exp, mul_sum]
    rw [sum_comm]
    calc ‖∑ χv ∈ TupSet, ∑ t : Fˣ,
            ψ (-b * (t : F)) * ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
              ∏ i, gaussSum (χv i) ψ)‖
        ≤ ∑ χv ∈ TupSet, ‖∑ t : Fˣ,
            ψ (-b * (t : F)) * ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
              ∏ i, gaussSum (χv i) ψ)‖ := norm_sum_le _ _
      _ ≤ ∑ _χv ∈ TupSet, (Real.sqrt q) ^ (n + 1) := by
          refine sum_le_sum fun χv hχv => ?_
          rw [sum_units_diag_factor F ψ b a χv, norm_mul,
            norm_prod_inv_mul_gaussSum_eq F hψ a ha χv
              (fun i => hS_ne1 i (χv i) ((Fintype.mem_piFinset.mp hχv) i)),
            pow_succ]
          exact mul_le_mul_of_nonneg_left (hsum_t_bound χv hχv) (by positivity)
      _ = (#TupSet : ℝ) * (Real.sqrt q) ^ (n + 1) := by
          rw [sum_const, nsmul_eq_mul]
  have hcard_Tup : (#TupSet : ℝ) =
      ∏ i : Fin n, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ) := by
    simp only [TupSet, Fintype.card_piFinset, Nat.cast_prod, hS_card]
    rfl
  have hrhs_pow1 : (Real.sqrt q) ^ (n + 1) = (q : ℝ) * (q : ℝ) ^ (((n : ℝ) - 1) / 2) := by
    have hexp : (((n + 1 : ℕ) : ℝ) - 2) / 2 = ((n : ℝ) - 1) / 2 := by
      push_cast
      ring
    rw [sqrt_pow_eq_mul_rpow hq_pos (n + 1), hexp]
  rw [norm_diagonal_count_error_eq F hn a d b, hcard_Tup, hrhs_pow1] at hmain_norm
  rw [mul_left_comm] at hmain_norm
  exact le_of_mul_le_mul_left hmain_norm hq_real_pos

private theorem abs_card_diagonal_hypersurface_zero_sub_le
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) (ha : ∀ i, a i ≠ 0)
    (d : Fin n → ℕ)
    (S : Fin n → Finset (MulChar F ℂ))
    (hS_card : ∀ i, #(S i) = Nat.gcd (d i) (Fintype.card F - 1) - 1)
    (hS_ne1 : ∀ i, ∀ χ ∈ S i, χ ≠ 1)
    (hS_exp : ∀ i {c : F}, c ≠ 0 →
      (∑ x : F, ψ (c * x ^ d i)) = ∑ χ ∈ S i, χ⁻¹ c * gaussSum χ ψ)
    (j : Fin n) :
    |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = 0} : ℝ) -
        (Fintype.card F : ℝ) ^ (n - 1)| ≤
      ((Fintype.card F - 1 : ℕ) : ℝ) *
        (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((n : ℝ) - 2) / 2) := by
  classical
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  let TupSet : Finset (Fin n → MulChar F ℂ) := Fintype.piFinset S
  -- Phase 1: filter to character tuples whose product is trivial and bound `#GoodTup`.
  let GoodTup := TupSet.filter fun χv => (∏ i : Fin n, (χv i)⁻¹) = 1
  have hsum_t_zero : ∀ χv ∈ TupSet,
      (∑ t : Fˣ, ψ (-(0 : F) * (t : F)) * ((∏ i : Fin n, (χv i)⁻¹) (t : F))) =
        if (∏ i : Fin n, (χv i)⁻¹) = 1 then ((q - 1 : ℕ) : ℂ) else 0 := by
    intro χv _
    simp only [neg_zero, zero_mul, ψ.map_zero_eq_one, one_mul]
    split_ifs with h1
    · rw [h1]
      simp only [MulChar.one_apply_coe, sum_const, card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_units]
      rfl
    · let χ_tot : MulChar F ℂ := ∏ i : Fin n, (χv i)⁻¹
      change (∑ t : Fˣ, χ_tot (t : F)) = 0
      rw [sum_units_eq_sum_sub_zero χ_tot, MulChar.sum_eq_zero_of_ne_one h1,
        χ_tot.map_zero, sub_zero]
  have hgood_card : #GoodTup ≤ ∏ i ∈ univ.erase j, (Nat.gcd (d i) (q - 1) - 1) := by
    have hinj : Set.InjOn (fun (χv : ∀ i : Fin n, MulChar F ℂ) (i : Fin n) =>
        if i = j then 1 else χv i) ↑GoodTup := by
      intro χ₁ h₁ χ₂ h₂ heq
      have hp₁ : (∏ i : Fin n, (χ₁ i)⁻¹) = 1 := (mem_filter.mp h₁).2
      have hp₂ : (∏ i : Fin n, (χ₂ i)⁻¹) = 1 := (mem_filter.mp h₂).2
      have hrest_eq : ∀ i ∈ univ.erase j, χ₁ i = χ₂ i := by
        intro i hi
        have hij : i ≠ j := (mem_erase.mp hi).1
        have h := congrFun heq i
        simpa only [hij, ↓reduceIte] using h
      funext i
      by_cases hij : i = j
      · subst hij
        rw [← mul_prod_erase univ (fun k => (χ₁ k)⁻¹) (mem_univ i)] at hp₁
        rw [← mul_prod_erase univ (fun k => (χ₂ k)⁻¹) (mem_univ i)] at hp₂
        have hpr_eq : (∏ k ∈ univ.erase i, (χ₁ k)⁻¹) = ∏ k ∈ univ.erase i, (χ₂ k)⁻¹ :=
          prod_congr rfl fun k hk => by rw [hrest_eq k hk]
        rw [hpr_eq] at hp₁
        have hinv_eq : (χ₁ i)⁻¹ = (χ₂ i)⁻¹ := mul_right_cancel (hp₁.trans hp₂.symm)
        exact inv_injective hinv_eq
      · exact hrest_eq i (mem_erase.mpr ⟨hij, mem_univ i⟩)
    have hmaps : ∀ χv ∈ GoodTup,
        (fun (i : Fin n) => if i = j then (1 : MulChar F ℂ) else χv i) ∈
          Fintype.piFinset (fun i : Fin n =>
            if i = j then ({1} : Finset (MulChar F ℂ)) else S i) := by
      intro χv hχv
      rw [Fintype.mem_piFinset]
      intro i
      split_ifs with hij
      · exact mem_singleton_self 1
      · exact (Fintype.mem_piFinset.mp (mem_filter.mp hχv).1) i
    let updFn : (Fin n → MulChar F ℂ) → (Fin n → MulChar F ℂ) :=
      fun χv i => if i = j then (1 : MulChar F ℂ) else χv i
    have himg_sub : GoodTup.image updFn ⊆
        Fintype.piFinset (fun i : Fin n =>
          if i = j then ({1} : Finset (MulChar F ℂ)) else S i) :=
      image_subset_iff.mpr hmaps
    have hle : #GoodTup ≤ #(Fintype.piFinset fun i : Fin n =>
        if i = j then ({1} : Finset (MulChar F ℂ)) else S i) := by
      rw [← card_image_of_injOn hinj]
      exact card_le_card himg_sub
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ j)] at hle
    simp only [↓reduceIte, card_singleton, one_mul] at hle
    refine hle.trans (le_of_eq ?_)
    refine prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := (mem_erase.mp hi).1
    rw [ite_eq_right hij, hS_card i]
  -- Phase 2: evaluate the filtered sum over `GoodTup` and apply the triangle inequality.
  have hmain_norm :
      ‖(q : ℂ) * ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = 0} : ℕ) : ℂ) -
          (q : ℂ) ^ n‖ ≤
        ((q - 1 : ℕ) : ℝ) *
          (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ)) *
          (Real.sqrt q) ^ n := by
    rw [diagonal_hypersurface_orthogonality F hψ a d 0]
    simp_rw [prod_pow_sum_eq_piFinset F a ha d S hS_exp, mul_sum]
    rw [sum_comm]
    have hfilter_eq :
        (∑ χv ∈ TupSet, ∑ t : Fˣ,
            ψ (-(0 : F) * (t : F)) * ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
              ∏ i, gaussSum (χv i) ψ)) =
          ∑ χv ∈ GoodTup,
            ((q - 1 : ℕ) : ℂ) * ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ) := by
      have hcongr : ∀ χv ∈ TupSet,
          (∑ t : Fˣ, ψ (-(0 : F) * (t : F)) *
              ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
                ∏ i, gaussSum (χv i) ψ)) =
            if (∏ i : Fin n, (χv i)⁻¹) = 1 then
              ((q - 1 : ℕ) : ℂ) * ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ)
            else 0 := by
        intro χv hχv
        rw [sum_units_diag_factor F ψ 0 a χv, hsum_t_zero χv hχv]
        split_ifs <;> ring
      rw [sum_congr rfl hcongr, sum_ite, sum_const_zero, add_zero]
    rw [hfilter_eq]
    calc ‖∑ χv ∈ GoodTup,
            ((q - 1 : ℕ) : ℂ) * ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ)‖
        ≤ ∑ χv ∈ GoodTup,
            ‖((q - 1 : ℕ) : ℂ) * ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ)‖ :=
          norm_sum_le _ _
      _ = (#GoodTup : ℝ) * (((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n) := by
          have hterm : ∀ χv ∈ GoodTup,
              ‖((q - 1 : ℕ) : ℂ) * ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ)‖ =
                ((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n := by
            intro χv hχv
            have hmem : χv ∈ TupSet := (mem_filter.mp hχv).1
            rw [norm_mul, Complex.norm_natCast,
              norm_prod_inv_mul_gaussSum_eq F hψ a ha χv
                (fun i => hS_ne1 i (χv i) ((Fintype.mem_piFinset.mp hmem) i))]
          rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      _ ≤ ((q - 1 : ℕ) : ℝ) *
            (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ)) *
            (Real.sqrt q) ^ n := by
          have hcast_le : (#GoodTup : ℝ) ≤
              ∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ) := by
            exact_mod_cast hgood_card
          have hnn : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n := by positivity
          calc (#GoodTup : ℝ) * (((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n)
              ≤ (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ)) *
                  (((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n) :=
                mul_le_mul_of_nonneg_right hcast_le hnn
            _ = _ := by ring
  rw [norm_diagonal_count_error_eq F hn a d 0, sqrt_pow_eq_mul_rpow hq_pos n] at hmain_norm
  rw [mul_left_comm] at hmain_norm
  exact le_of_mul_le_mul_left hmain_norm hq_real_pos

/-- Weil's (1949) diagonal hypersurface point-count bound over every finite field `F` for both
`b ≠ 0` and `b = 0`. -/
theorem abs_card_diagonal_hypersurface_sub_le
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) (ha : ∀ i, a i ≠ 0)
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (b : F) :
    (b ≠ 0 →
      |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℝ) -
          (Fintype.card F : ℝ) ^ (n - 1)| ≤
        (∏ i : Fin n, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (((n : ℝ) - 1) / 2)) ∧
    (b = 0 → ∀ j : Fin n,
      |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = 0} : ℝ) -
          (Fintype.card F : ℝ) ^ (n - 1)| ≤
        ((Fintype.card F - 1 : ℕ) : ℝ) *
          (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (((n : ℝ) - 2) / 2)) := by
  classical
  obtain ⟨ψ, hψ⟩ := GaussJacobiAndWeil.exists_finAddChar_ne_one F ℂ
  choose S hS_card hS_ne1 hS_exp using
    fun i : Fin n => exists_pow_char_gauss_expansion F hψ (hd i)
  exact
    ⟨fun hb =>
      abs_card_diagonal_hypersurface_ne_zero_sub_le F hψ hn a ha d S hS_card hS_ne1 hS_exp hb,
     fun hb0 j =>
      hb0 ▸ abs_card_diagonal_hypersurface_zero_sub_le F hψ hn a ha d S hS_card hS_ne1 hS_exp j⟩

end DiagonalHelpers

end DiagonalHypersurface

end Cslib.NumberTheory
