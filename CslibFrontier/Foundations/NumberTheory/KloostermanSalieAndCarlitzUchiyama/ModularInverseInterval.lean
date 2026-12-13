/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.KloostermanWeilBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Modular Inverses in Short Intervals via Weil Kloosterman Bounds

This module proves equidistribution of modular inverses `x ↦ c * x⁻¹` between short modular
intervals `modInterval a₀ L, modInterval b₀ M ⊆ ZMod p` for every prime `p` (including `p = 2`),
combining the discrete Fourier `L¹` bound for modular intervals with Weil's `2 √p` Kloosterman
bound from `KloostermanWeilBound`.

## Main results

* `Cslib.NumberTheory.modInterval`: modular interval `(range L).image (fun k => a₀ + k)` in
  `ZMod p`.
* `Cslib.NumberTheory.abs_card_inv_mem_interval_sub_le`: equidistribution bound
  `|#{x ∈ modInterval a₀ L | x ≠ 0 ∧ c * x⁻¹ ∈ modInterval b₀ M} - L * M / p| ≤
    2 * √p * (1 + log p) ^ 2 + 1`.

## Implementation notes

Naming `modInterval` eliminates repeated `let I := ...` bindings from theorem statements while
remaining definitionally equal to `(range L).image fun k : ℕ => a₀ + (k : ZMod p)`. The discrete
Fourier `L¹` bound (`sum_norm_interval_fourier_le`) and Fourier expansion identity
(`card_inv_mem_finset_fourier`) are kept `private` inside this module so the main theorem cleanly
separates the zero-frequency main term, the boundary error `|errZero| ≤ 1`, and the `L¹ × L¹`
Kloosterman tail bound without expanding the public surface.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloq. Publ. 53, 2004, Ch. 11.
-/

public section

namespace Cslib.NumberTheory

open Finset
open scoped BigOperators

/-- Modular interval `{a₀, a₀ + 1, …, a₀ + L - 1}` in `ZMod n`. -/
@[expose] def modInterval {n : ℕ} (a₀ : ZMod n) (L : ℕ) : Finset (ZMod n) :=
  (range L).image fun k : ℕ => a₀ + (k : ZMod n)

section ModInvShortInterval

variable {p : ℕ} [Fact p.Prime]

private theorem injOn_add_natCast_range (c₀ : ZMod p) {K : ℕ}
    (hK : K ≤ p) : Set.InjOn (fun k : ℕ => c₀ + (k : ZMod p)) ↑(range K) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [mem_coe, mem_range] at hk₁ hk₂
  have hcast : (k₁ : ZMod p) = (k₂ : ZMod p) := add_left_cancel heq
  rw [← ZMod.val_natCast_of_lt (hk₁.trans_le hK),
    ← ZMod.val_natCast_of_lt (hk₂.trans_le hK), hcast]

private theorem card_modInterval (a₀ : ZMod p) {L : ℕ} (hL : L ≤ p) :
    #(modInterval a₀ L) = L := by
  dsimp only [modInterval]
  rw [card_image_of_injOn (injOn_add_natCast_range a₀ hL), card_range]

private theorem norm_one_sub_exp_two_mul_I {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    ‖(1 : ℂ) - Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)‖ = 2 * Real.sin θ := by
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (hpi.trans (by linarith only [Real.pi_pos]))
  have hsq : ‖(1 : ℂ) - Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.sin θ) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsub : (1 : ℂ) - ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) =
        ((1 - Real.cos (2 * θ) : ℝ) : ℂ) + ((-Real.sin (2 * θ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsub, Complex.sq_norm, Complex.normSq_add_mul_I]
    have hpyth := Real.cos_sq_add_sin_sq (2 * θ)
    have hdouble := Real.cos_two_mul_eq_one_sub θ
    linear_combination hpyth - 2 * hdouble
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem sum_norm_interval_fourier_le (a₀ : ZMod p) {L : ℕ} (hL : L ≤ p) :
    (1 / (p : ℝ)) * (∑ s ∈ (univ : Finset (ZMod p)).erase 0,
        ‖∑ x ∈ modInterval a₀ L, ZMod.stdAddChar (s * x)‖) ≤
      1 + Real.log p := by
  let I_set := modInterval a₀ L
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hinj_L : Set.InjOn (fun k : ℕ => a₀ + (k : ZMod p)) ↑(range L) :=
    injOn_add_natCast_range a₀ hL
  -- Phase 1: treat `p = 2` directly; for odd `p = 2m + 1`, pair `±r` and sum the harmonic bound.
  rcases hp_prime.eq_two_or_odd' with rfl | hp_odd
  · have herase2 : (univ : Finset (ZMod 2)).erase 0 = {1} := by
      ext z
      simp only [mem_erase, mem_univ, and_true, mem_singleton]
      rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨j, rfl⟩
      · exact iff_of_false (not_not.mpr rfl) zero_ne_one
      · rw [Fin.eq_zero j]
        exact iff_of_true one_ne_zero rfl
    rw [herase2, sum_singleton]
    simp_rw [one_mul]
    have hnorm_le1 : ‖∑ x ∈ I_set, ZMod.stdAddChar x‖ ≤ 1 := by
      dsimp only [I_set, modInterval]
      rw [sum_image hinj_L]
      have hcases_L : L = 0 ∨ L = 1 ∨ L = 2 := by omega
      rcases hcases_L with rfl | rfl | rfl
      · rw [range_zero, sum_empty, norm_zero]
        exact zero_le_one
      · simp only [range_one, sum_singleton, Nat.cast_zero, add_zero]
        rw [ZMod.stdAddChar_apply, Circle.norm_coe]
      · have hr2 : range 2 = insert 0 {1} := rfl
        rw [hr2, sum_insert (by simp), sum_singleton, Nat.cast_zero, add_zero, Nat.cast_one]
        have hstd1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
          simpa [mul_assoc, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0),
            Complex.exp_pi_mul_I] using ZMod.stdAddChar_coe (N := 2) (1 : ℤ)
        have hsum2 : ZMod.stdAddChar a₀ + ZMod.stdAddChar (a₀ + 1) = 0 := by
          rw [ZMod.stdAddChar.map_add_eq_mul, hstd1]
          ring
        rw [hsum2, norm_zero]
        exact zero_le_one
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith only [hnorm_le1, hlog2_nn]
  · obtain ⟨k, hk⟩ := hp_odd
    have hp_ge3 : 3 ≤ p := by
      have := hp_prime.two_le
      omega
    let m : ℕ := (p - 1) / 2
    have hm_eq : 2 * m + 1 = p := by omega
    have hm_pos : 1 ≤ m := by omega
    -- Geometric-series upper bound `2 / ‖1 - stdAddChar s‖` for each nonzero frequency `s`.
    have hgeom_s : ∀ s : ZMod p, s ≠ 0 →
        ‖∑ x ∈ I_set, ZMod.stdAddChar (s * x)‖ ≤ 2 / ‖(1 : ℂ) - ZMod.stdAddChar s‖ := by
      intro s hs0
      dsimp only [I_set, modInterval]
      rw [sum_image hinj_L]
      have hfac : (∑ k ∈ range L, ZMod.stdAddChar (s * (a₀ + (k : ZMod p)))) =
          ZMod.stdAddChar (s * a₀) * ∑ k ∈ range L, (ZMod.stdAddChar s) ^ k := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_add, ZMod.stdAddChar.map_add_eq_mul, ← ZMod.stdAddChar.map_nsmul_eq_pow,
          nsmul_eq_mul, mul_comm (k : ZMod p) s]
      rw [hfac, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
      let ζ : ℂ := ZMod.stdAddChar s
      have hζ_norm : ‖ζ‖ = 1 := by
        dsimp only [ζ]
        rw [ZMod.stdAddChar_apply, Circle.norm_coe]
      have hζ_ne1 : ζ ≠ 1 := fun h1 =>
        hs0 (ZMod.injective_stdAddChar (h1.trans ZMod.stdAddChar.map_zero_eq_one.symm))
      have h1ζ_pos : 0 < ‖(1 : ℂ) - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne1.symm)
      have hprod_le : ‖(1 : ℂ) - ζ‖ * ‖∑ k ∈ range L, ζ ^ k‖ ≤ 2 := by
        rw [← norm_mul, mul_comm, geom_sum_mul_neg]
        calc ‖(1 : ℂ) - ζ ^ L‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ L‖ := norm_sub_le _ _
          _ = 1 + ‖ζ‖ ^ L := by rw [norm_one, norm_pow]
          _ = 2 := by rw [hζ_norm, one_pow, one_add_one_eq_two]
      exact (le_div_iff₀' h1ζ_pos).mpr hprod_le
    let pmMap (rb : ℕ × Bool) : ZMod p :=
      if rb.snd then (rb.fst : ZMod p) else -(rb.fst : ZMod p)
    have hpm_bij : ((Icc 1 m) ×ˢ (univ : Finset Bool)).image pmMap =
        (univ : Finset (ZMod p)).erase 0 := by
      ext s
      rw [mem_image, mem_erase]
      simp only [mem_product, mem_Icc, mem_univ, and_true, Prod.exists, Bool.exists_bool, pmMap,
        Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨r, ⟨hr_mem, rfl⟩ | ⟨hr_mem, rfl⟩⟩
        · refine neg_ne_zero.mpr fun h0 => ?_
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
          omega
        · intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
          omega
      · intro hs0
        have hs_val_pos : 1 ≤ s.val :=
          Nat.pos_of_ne_zero fun h => hs0 ((ZMod.val_eq_zero s).mp h)
        have hs_lt : s.val < p := s.val_lt
        by_cases hle_m : s.val ≤ m
        · exact ⟨s.val, Or.inr ⟨⟨hs_val_pos, hle_m⟩, ZMod.natCast_zmod_val s⟩⟩
        · refine ⟨p - s.val, Or.inl ⟨⟨by omega, by omega⟩, ?_⟩⟩
          rw [Nat.cast_sub hs_lt.le, CharP.cast_eq_zero (ZMod p) p, zero_sub, neg_neg,
            ZMod.natCast_zmod_val s]
    have hsin_bound : ∀ r ∈ Icc 1 m, ∀ b : Bool,
        ‖∑ x ∈ I_set, ZMod.stdAddChar (pmMap (r, b) * x)‖ ≤ (p : ℝ) / (2 * (r : ℝ)) := by
      intro r hr b
      have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
      have hrm : r ≤ m := (mem_Icc.mp hr).2
      have hpm_ne : pmMap (r, b) ≠ 0 := by
        have hpm_in : pmMap (r, b) ∈ (univ : Finset (ZMod p)).erase 0 := by
          rw [← hpm_bij, mem_image]
          exact ⟨(r, b), mem_product.mpr ⟨hr, mem_univ b⟩, rfl⟩
        exact (mem_erase.mp hpm_in).1
      let θ : ℝ := Real.pi * (r : ℝ) / (p : ℝ)
      have hθ_nn : 0 ≤ θ := by positivity
      have hθ_le : θ ≤ Real.pi / 2 := by
        dsimp only [θ]
        rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
        have h2r : (r : ℝ) * 2 ≤ (p : ℝ) := by exact_mod_cast (by omega : r * 2 ≤ p)
        exact mul_le_mul_of_nonneg_left h2r Real.pi_pos.le
      have hnorm_denom : ‖(1 : ℂ) - ZMod.stdAddChar (pmMap (r, b))‖ = 2 * Real.sin θ := by
        have hpos_r : ‖(1 : ℂ) - ZMod.stdAddChar (r : ZMod p)‖ = 2 * Real.sin θ := by
          have hcoe := ZMod.stdAddChar_coe (N := p) (r : ℤ)
          rw [Int.cast_natCast, Int.cast_natCast] at hcoe
          rw [hcoe]
          have hexp_arg : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (p : ℂ) =
              ((2 * θ : ℝ) : ℂ) * Complex.I := by
            dsimp only [θ]
            push_cast
            ring
          rw [hexp_arg]
          exact norm_one_sub_exp_two_mul_I hθ_nn hθ_le
        cases b
        · dsimp only [pmMap]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hconj : star ((1 : ℂ) - ZMod.stdAddChar (r : ZMod p)) =
              (1 : ℂ) - ZMod.stdAddChar (-(r : ZMod p)) := by
            rw [star_sub, star_one, ← starRingEnd_apply, ← AddChar.map_neg_eq_conj]
          rw [← hconj, norm_star, hpos_r]
        · dsimp only [pmMap]
          simpa only [↓reduceIte] using hpos_r
      have hjordan : 2 * (r : ℝ) / (p : ℝ) ≤ Real.sin θ := by
        have hm_sin := Real.mul_le_sin hθ_nn hθ_le
        have hsimp : 2 / Real.pi * θ = 2 * (r : ℝ) / (p : ℝ) := by
          dsimp only [θ]
          rw [div_mul_div_comm, mul_left_comm (2 : ℝ), mul_div_mul_left _ _ Real.pi_pos.ne']
        rwa [hsimp] at hm_sin
      have hr_pos_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdenom_ge : 4 * (r : ℝ) / (p : ℝ) ≤ ‖(1 : ℂ) - ZMod.stdAddChar (pmMap (r, b))‖ := by
        rw [hnorm_denom]
        have hmul2 : 4 * (r : ℝ) / (p : ℝ) = 2 * (2 * (r : ℝ) / (p : ℝ)) := by ring
        linarith only [hmul2, hjordan]
      have h4r_pos : (0 : ℝ) < 4 * (r : ℝ) / (p : ℝ) := by positivity
      calc ‖∑ x ∈ I_set, ZMod.stdAddChar (pmMap (r, b) * x)‖
          ≤ 2 / ‖(1 : ℂ) - ZMod.stdAddChar (pmMap (r, b))‖ := hgeom_s (pmMap (r, b)) hpm_ne
        _ ≤ 2 / (4 * (r : ℝ) / (p : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_two h4r_pos hdenom_ge
        _ = (p : ℝ) / (2 * (r : ℝ)) := by
            rw [div_div_eq_mul_div, show (4 : ℝ) * (r : ℝ) = 2 * (2 * (r : ℝ)) by ring,
              mul_div_mul_left _ _ two_ne_zero]
    rw [← hpm_bij]
    calc (1 / (p : ℝ)) * ∑ s ∈ ((Icc 1 m) ×ˢ (univ : Finset Bool)).image pmMap,
            ‖∑ x ∈ I_set, ZMod.stdAddChar (s * x)‖
        ≤ (1 / (p : ℝ)) * ∑ rb ∈ (Icc 1 m) ×ˢ (univ : Finset Bool),
            ‖∑ x ∈ I_set, ZMod.stdAddChar (pmMap rb * x)‖ :=
          mul_le_mul_of_nonneg_left
            (sum_image_le_of_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ ≤ (1 / (p : ℝ)) * ∑ rb ∈ (Icc 1 m) ×ˢ (univ : Finset Bool),
            ((p : ℝ) / (2 * (rb.fst : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun rb hrb => hsin_bound rb.fst (mem_product.mp hrb).1 rb.snd)
            (by positivity)
      _ = ∑ r ∈ Icc 1 m, ((r : ℝ)⁻¹) := by
          rw [sum_product]
          have hinner : ∀ r ∈ Icc 1 m,
              (∑ _b ∈ (univ : Finset Bool), (p : ℝ) / (2 * (r : ℝ))) = (p : ℝ) * (r : ℝ)⁻¹ := by
            intro r _
            rw [Fintype.sum_bool]
            ring
          rw [sum_congr rfl hinner, ← mul_sum, one_div, inv_mul_cancel_left₀ hp_pos.ne']
      _ = (harmonic m : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]
          exact sum_congr rfl fun r _ => by rw [Rat.cast_inv, Rat.cast_natCast]
      _ ≤ 1 + Real.log m := harmonic_le_one_add_log m
      _ ≤ 1 + Real.log p := add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hm_pos)
            (by exact_mod_cast (by omega : m ≤ p)))

private theorem card_inv_mem_finset_fourier (I J : Finset (ZMod p)) (c : ZMod p) :
    ((p : ℂ) ^ 2) * ((#{x ∈ I | x ≠ 0 ∧ c * x⁻¹ ∈ J} : ℕ) : ℂ) =
      ∑ s : ZMod p, ∑ t : ZMod p,
        (∑ u ∈ I, ZMod.stdAddChar (-s * u)) * (∑ v ∈ J, ZMod.stdAddChar (-t * v)) *
          kloostermanSum ZMod.stdAddChar s (t * c) := by
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have hN_units :
      #{x ∈ I | x ≠ 0 ∧ c * x⁻¹ ∈ J} =
        #{x : (ZMod p)ˣ | (x : ZMod p) ∈ I ∧ c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ J} := by
    refine card_bij
      (fun x hx => Units.mk0 x (mem_filter.mp hx).2.1) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxI, hx0, hcxJ⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_univ _, hxI, ?_⟩
      rw [Units.val_inv_eq_inv_val]
      exact hcxJ
    · intro x₁ _ x₂ _ h
      exact congrArg Units.val h
    · intro u hu
      obtain ⟨_, huI, hcuJ⟩ := mem_filter.mp hu
      refine ⟨(u : ZMod p), mem_filter.mpr ⟨huI, u.ne_zero, ?_⟩, Units.ext rfl⟩
      rw [← Units.val_inv_eq_inv_val]
      exact hcuJ
  symm
  dsimp only [kloostermanSum]
  have hexpand :
      (∑ s : ZMod p, ∑ t : ZMod p,
          (∑ u ∈ I, ψ (-s * u)) * (∑ v ∈ J, ψ (-t * v)) *
            ∑ x : (ZMod p)ˣ, ψ (s * (x : ZMod p) + t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) =
        ∑ x : (ZMod p)ˣ,
          (∑ u ∈ I, ∑ s : ZMod p, ψ (s * ((x : ZMod p) - u))) *
            (∑ v ∈ J, ∑ t : ZMod p, ψ (t * (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) - v))) := by
    calc (∑ s : ZMod p, ∑ t : ZMod p,
            (∑ u ∈ I, ψ (-s * u)) * (∑ v ∈ J, ψ (-t * v)) *
              ∑ x : (ZMod p)ˣ, ψ (s * (x : ZMod p) + t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)))
        = ∑ s : ZMod p, ∑ x : (ZMod p)ˣ, ∑ t : ZMod p,
            ((∑ u ∈ I, ψ (-s * u)) * ψ (s * (x : ZMod p))) *
              ((∑ v ∈ J, ψ (-t * v)) * ψ (t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
          refine sum_congr rfl fun s _ => ?_
          have h1 : ∀ t : ZMod p,
              (∑ u ∈ I, ψ (-s * u)) * (∑ v ∈ J, ψ (-t * v)) *
                  ∑ x : (ZMod p)ˣ,
                    ψ (s * (x : ZMod p) + t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) =
                ∑ x : (ZMod p)ˣ,
                  ((∑ u ∈ I, ψ (-s * u)) * ψ (s * (x : ZMod p))) *
                    ((∑ v ∈ J, ψ (-t * v)) *
                      ψ (t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
            intro t
            rw [mul_sum]
            refine sum_congr rfl fun x _ => ?_
            rw [ψ.map_add_eq_mul]
            ring
          rw [sum_congr rfl fun t _ => h1 t, sum_comm]
      _ = ∑ x : (ZMod p)ˣ,
            (∑ s : ZMod p, (∑ u ∈ I, ψ (-s * u)) * ψ (s * (x : ZMod p))) *
              (∑ t : ZMod p, (∑ v ∈ J, ψ (-t * v)) *
                ψ (t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          simp_rw [← mul_sum]
          rw [← sum_mul]
      _ = _ := by
          refine sum_congr rfl fun x _ => congrArg₂ (· * ·) ?_ ?_
          · simp_rw [sum_mul]
            rw [sum_comm]
            refine sum_congr rfl fun u _ => sum_congr rfl fun s _ => ?_
            rw [← ψ.map_add_eq_mul]
            congr 1
            ring
          · simp_rw [sum_mul]
            rw [sum_comm]
            refine sum_congr rfl fun v _ => sum_congr rfl fun t _ => ?_
            rw [← ψ.map_add_eq_mul]
            congr 1
            ring
  rw [hexpand]
  have hprim : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar p
  simp_rw [AddChar.sum_mulShift _ hprim, Nat.cast_ite,
    Nat.cast_zero, sub_eq_zero, ZMod.card, Finset.sum_ite_eq]
  have hprod_ind : ∀ x : (ZMod p)ˣ,
      (if (x : ZMod p) ∈ I then (p : ℂ) else 0) *
          (if c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ J then (p : ℂ) else 0) =
        if (x : ZMod p) ∈ I ∧ c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ J
        then (p : ℂ) ^ 2 else 0 := by
    intro x
    by_cases h1 : (x : ZMod p) ∈ I <;>
      by_cases h2 : c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ J <;>
      simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, sq]
  simp_rw [hprod_ind]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hN_units, mul_comm]

private theorem sum_erase_zero_fourier_finset (S : Finset (ZMod p)) :
    (∑ s ∈ (univ : Finset (ZMod p)).erase 0, ∑ u ∈ S, ZMod.stdAddChar (-s * u)) =
      (if (0 : ZMod p) ∈ S then (p : ℂ) else 0) - (#S : ℂ) := by
  have h0 : (∑ u ∈ S, ZMod.stdAddChar (-(0 : ZMod p) * u)) = (#S : ℂ) := by
    simp [ZMod.stdAddChar.map_zero_eq_one]
  have htot : (∑ s : ZMod p, ∑ u ∈ S, ZMod.stdAddChar (-s * u)) =
      if (0 : ZMod p) ∈ S then (p : ℂ) else 0 := by
    rw [sum_comm]
    have h1 : ∀ u ∈ S,
        (∑ s : ZMod p, ZMod.stdAddChar (-s * u)) = if u = 0 then (p : ℂ) else 0 := by
      intro u _
      have hneg_eq : (∑ s : ZMod p, ZMod.stdAddChar (-s * u)) =
          ∑ s : ZMod p, ZMod.stdAddChar (s * (-u)) :=
        sum_congr rfl fun s _ => by
          congr 1
          ring
      rw [hneg_eq, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), Nat.cast_ite,
        Nat.cast_zero, ZMod.card]
      exact if_congr neg_eq_zero rfl rfl
    rw [sum_congr rfl h1, Finset.sum_ite_eq']
  have hsplit := add_sum_erase univ
    (fun s : ZMod p => ∑ u ∈ S, ZMod.stdAddChar (-s * u)) (mem_univ (0 : ZMod p))
  rw [h0, htot] at hsplit
  linear_combination hsplit

/-- Weil modular-inverse equidistribution in short intervals: for every prime `p` (including
`p = 2`), every `c ≠ 0`, and all modular intervals `I = modInterval a₀ L`, `J = modInterval b₀ M`
of lengths `L, M ≤ p`,
`|#{x ∈ I | x ≠ 0 ∧ c * x⁻¹ ∈ J} - L * M / p| ≤ 2 * √p * (1 + log p) ^ 2 + 1`. -/
theorem abs_card_inv_mem_interval_sub_le {c : ZMod p} (hc : c ≠ 0)
    (a₀ b₀ : ZMod p) {L M : ℕ} (hL : L ≤ p) (hM : M ≤ p) :
    |(#{x ∈ modInterval a₀ L | x ≠ 0 ∧ c * x⁻¹ ∈ modInterval b₀ M} : ℝ) - (L * M : ℝ) / p| ≤
      2 * Real.sqrt p * (1 + Real.log p) ^ 2 + 1 := by
  let I := modInterval a₀ L
  let J := modInterval b₀ M
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_ne_C : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hcard_I : #I = L := card_modInterval a₀ hL
  have hcard_J : #J = M := card_modInterval b₀ hM
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have hψ : ψ ≠ 1 := fun h =>
    ZMod.isPrimitive_stdAddChar p (one_ne_zero : (1 : ZMod p) ≠ 0) (by rwa [AddChar.mulShift_one])
  -- Phase 1: isolate the zero-frequency main term `L * M / p` and boundary term `|errZero| ≤ 1`.
  let N_cnt : ℕ := #{x ∈ I | x ≠ 0 ∧ c * x⁻¹ ∈ J}
  let fI (s : ZMod p) : ℂ := ∑ u ∈ I, ψ (-s * u)
  let fJ (t : ZMod p) : ℂ := ∑ v ∈ J, ψ (-t * v)
  let nzZ : Finset (ZMod p) := univ.erase 0
  have hfI_0 : fI 0 = (L : ℂ) := by
    simp only [fI, ψ, neg_zero, zero_mul, ZMod.stdAddChar.map_zero_eq_one, sum_const,
      nsmul_eq_mul, mul_one, hcard_I]
  have hfJ_0 : fJ 0 = (M : ℂ) := by
    simp only [fJ, ψ, neg_zero, zero_mul, ZMod.stdAddChar.map_zero_eq_one, sum_const,
      nsmul_eq_mul, mul_one, hcard_J]
  have hsum_fI_nz : ∑ s ∈ nzZ, fI s = (if (0 : ZMod p) ∈ I then (p : ℂ) else 0) - (L : ℂ) := by
    have h := sum_erase_zero_fourier_finset I
    rwa [hcard_I] at h
  have hsum_fJ_nz : ∑ t ∈ nzZ, fJ t = (if (0 : ZMod p) ∈ J then (p : ℂ) else 0) - (M : ℂ) := by
    have h := sum_erase_zero_fourier_finset J
    rwa [hcard_J] at h
  have hK00 : kloostermanSum ψ 0 0 = ((p - 1 : ℕ) : ℂ) := by
    dsimp only [kloostermanSum, ψ]
    simp_rw [zero_mul, add_zero, ZMod.stdAddChar.map_zero_eq_one]
    rw [sum_const, card_univ, Fintype.card_units, ZMod.card, nsmul_eq_mul, mul_one]
  have hK_0t : ∀ t ∈ nzZ, kloostermanSum ψ 0 (t * c) = -1 := fun t ht =>
    kloostermanSum_zero_left (ZMod p) hψ (mul_ne_zero (mem_erase.mp ht).1 hc)
  have hK_s0 : ∀ s ∈ nzZ, kloostermanSum ψ s 0 = -1 := fun s hs => by
    rw [kloostermanSum_comm]
    exact kloostermanSum_zero_left (ZMod p) hψ (mem_erase.mp hs).1
  let errZero : ℝ :=
    ((L : ℝ) * (M : ℝ)) / ((p : ℝ) ^ 2) -
      (if (0 : ZMod p) ∈ J then (L : ℝ) / (p : ℝ) else 0) -
      (if (0 : ZMod p) ∈ I then (M : ℝ) / (p : ℝ) else 0)
  have herrZero_abs : |errZero| ≤ 1 := by
    dsimp only [errZero]
    have hLp_div : (L : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hL)
    have hMp_div : (M : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hM)
    have hLM_div : ((L : ℝ) * (M : ℝ)) / ((p : ℝ) ^ 2) =
        ((L : ℝ) / (p : ℝ)) * ((M : ℝ) / (p : ℝ)) := by rw [sq, div_mul_div_comm]
    rw [hLM_div, abs_le]
    set uL := (L : ℝ) / (p : ℝ)
    set uM := (M : ℝ) / (p : ℝ)
    have huL_nn : 0 ≤ uL := div_nonneg (Nat.cast_nonneg L) hp_pos.le
    have huM_nn : 0 ≤ uM := div_nonneg (Nat.cast_nonneg M) hp_pos.le
    have h01 : 0 ≤ uL * uM := mul_nonneg huL_nn huM_nn
    have hle_uL : uL * uM ≤ uL := mul_le_of_le_one_right huL_nn hMp_div
    have hle_uM : uL * uM ≤ uM := mul_le_of_le_one_left huM_nn hLp_div
    have h11 : 0 ≤ (1 - uL) * (1 - uM) :=
      mul_nonneg (sub_nonneg.mpr hLp_div) (sub_nonneg.mpr hMp_div)
    split_ifs <;> constructor <;>
      linarith only [huL_nn, huM_nn, hLp_div, hMp_div, h01, hle_uL, hle_uM, h11]
  -- Phase 2: isolate the `(s ≠ 0, t ≠ 0)` Kloosterman tail sum and apply Weil's `2 √p` bound.
  have hN_fourier :
      ((p : ℂ) ^ 2) * (N_cnt : ℂ) =
        ∑ s : ZMod p, ∑ t : ZMod p, fI s * fJ t * kloostermanSum ψ s (t * c) :=
    card_inv_mem_finset_fourier I J c
  have hdecomp :
      ((p : ℂ) ^ 2) * (((N_cnt : ℝ) - ((L * M : ℝ) / (p : ℝ)) - errZero : ℝ) : ℂ) =
        ∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c) := by
    have hsplit_s := (add_sum_erase univ
      (fun s : ZMod p => ∑ t : ZMod p, fI s * fJ t * kloostermanSum ψ s (t * c))
      (mem_univ 0)).symm
    have hs0_part : (∑ t : ZMod p, fI 0 * fJ t * kloostermanSum ψ 0 (t * c)) =
        (L : ℂ) * (M : ℂ) * ((p - 1 : ℕ) : ℂ) -
          (L : ℂ) * ((if (0 : ZMod p) ∈ J then (p : ℂ) else 0) - (M : ℂ)) := by
      rw [← add_sum_erase univ _ (mem_univ (0 : ZMod p)), zero_mul, hK00, hfI_0, hfJ_0]
      have hcongr_t : ∀ t ∈ nzZ, (L : ℂ) * fJ t * kloostermanSum ψ 0 (t * c) = -(L : ℂ) * fJ t :=
        fun t ht => by
          rw [hK_0t t ht]
          ring
      rw [sum_congr rfl hcongr_t, ← mul_sum, hsum_fJ_nz]
      ring
    have hsnz_part : (∑ s ∈ nzZ, ∑ t : ZMod p, fI s * fJ t * kloostermanSum ψ s (t * c)) =
        -(M : ℂ) * ((if (0 : ZMod p) ∈ I then (p : ℂ) else 0) - (L : ℂ)) +
          ∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c) := by
      have hper_s : ∀ s ∈ nzZ, (∑ t : ZMod p, fI s * fJ t * kloostermanSum ψ s (t * c)) =
          -(M : ℂ) * fI s + ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c) := fun s hs => by
        rw [← add_sum_erase univ _ (mem_univ (0 : ZMod p)), zero_mul, hK_s0 s hs, hfJ_0]
        ring
      rw [sum_congr rfl hper_s, sum_add_distrib, ← mul_sum, hsum_fI_nz]
    have hp1_cast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
      rw [Nat.cast_sub hp_prime.pos, Nat.cast_one]
    have hp2_div : ∀ x : ℂ, (p : ℂ) ^ 2 * (x / (p : ℂ)) = (p : ℂ) * x := fun x => by
      rw [sq, mul_assoc, mul_div_cancel₀ _ hp_ne_C]
    have herr_C : ((p : ℂ) ^ 2) * (errZero : ℂ) =
        (L : ℂ) * (M : ℂ) -
          (p : ℂ) * (L : ℂ) * (if (0 : ZMod p) ∈ J then 1 else 0) -
          (p : ℂ) * (M : ℂ) * (if (0 : ZMod p) ∈ I then 1 else 0) := by
      dsimp only [errZero]
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_natCast, apply_ite (Complex.ofReal : ℝ → ℂ), Complex.ofReal_zero,
        mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hp_ne_C), mul_ite, mul_zero, mul_one, hp2_div]
    have hmain_C :
        ((p : ℂ) ^ 2) * (((N_cnt : ℝ) - ((L * M : ℝ) / (p : ℝ)) - errZero : ℝ) : ℂ) =
          ((p : ℂ) ^ 2) * (N_cnt : ℂ) - (p : ℂ) * (L : ℂ) * (M : ℂ) -
            ((p : ℂ) ^ 2) * (errZero : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
        mul_sub, hp2_div, mul_assoc]
    rw [hmain_C, hN_fourier, hsplit_s, hs0_part, hsnz_part, hp1_cast, herr_C]
    split_ifs <;> ring
  have hdouble_bound :
      ‖∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c)‖ ≤
        2 * Real.sqrt p * (∑ s ∈ nzZ, ‖fI s‖) * (∑ t ∈ nzZ, ‖fJ t‖) := by
    calc ‖∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c)‖
        ≤ ∑ s ∈ nzZ, ‖∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c)‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ nzZ, ∑ t ∈ nzZ, ‖fI s * fJ t * kloostermanSum ψ s (t * c)‖ :=
          sum_le_sum fun s _ => norm_sum_le _ _
      _ ≤ ∑ s ∈ nzZ, ∑ t ∈ nzZ, ‖fI s‖ * ‖fJ t‖ * (2 * Real.sqrt p) := by
          refine sum_le_sum fun s hs => sum_le_sum fun t _ => ?_
          rw [norm_mul, norm_mul]
          have hk_le := (norm_kloostermanSum_le_two_mul_sqrt (ZMod p) hψ
            (a := s) (b := t * c) (Or.inl (mem_erase.mp hs).1)).1
          rw [ZMod.card] at hk_le
          exact mul_le_mul_of_nonneg_left hk_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = 2 * Real.sqrt p * (∑ s ∈ nzZ, ‖fI s‖) * (∑ t ∈ nzZ, ‖fJ t‖) := by
          have h1 : ∀ s ∈ nzZ, (∑ t ∈ nzZ, ‖fI s‖ * ‖fJ t‖ * (2 * Real.sqrt p)) =
              (2 * Real.sqrt p) * ‖fI s‖ * ∑ t ∈ nzZ, ‖fJ t‖ := fun s _ => by
            rw [mul_sum]
            exact sum_congr rfl fun t _ => by ring
          rw [sum_congr rfl h1, ← sum_mul, ← mul_sum]
  -- Phase 3: apply `sum_norm_interval_fourier_le` to `fI` and `fJ`, combining with `|errZero|`.
  have hsum_neg_p : ∀ {K_len : ℕ} (c₀ : ZMod p) (hK : K_len ≤ p),
      (∑ s ∈ nzZ, ‖∑ x ∈ modInterval c₀ K_len, ZMod.stdAddChar ((-s) * x)‖) ≤
        (p : ℝ) * (1 + Real.log p) := by
    intro K_len c₀ hK
    have hperm : (∑ s ∈ nzZ, ‖∑ x ∈ modInterval c₀ K_len, ZMod.stdAddChar ((-s) * x)‖) =
        ∑ s ∈ nzZ, ‖∑ x ∈ modInterval c₀ K_len, ZMod.stdAddChar (s * x)‖ :=
      sum_bij (fun s _ => -s)
        (fun s hs => mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hs).1, mem_univ _⟩)
        (fun _ _ _ _ h => neg_inj.mp h)
        (fun s hs => ⟨-s, mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hs).1, mem_univ _⟩,
          neg_neg s⟩)
        (fun _ _ => rfl)
    have h := sum_norm_interval_fourier_le c₀ hK
    rw [← hperm] at h
    have hmul := mul_le_mul_of_nonneg_left h hp_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hp_pos.ne', one_mul] at hmul
  have hnorm_decomp := congrArg norm hdecomp
  rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hnorm_decomp
  have hquot_le :
      |(N_cnt : ℝ) - (L * M : ℝ) / (p : ℝ) - errZero| ≤
        2 * Real.sqrt p * (1 + Real.log p) ^ 2 := by
    have hmul_p2 :
        (p : ℝ) ^ 2 * |(N_cnt : ℝ) - (L * M : ℝ) / (p : ℝ) - errZero| ≤
          (p : ℝ) ^ 2 * (2 * Real.sqrt p * (1 + Real.log p) ^ 2) := by
      rw [hnorm_decomp]
      have hfI_p : (∑ s ∈ nzZ, ‖fI s‖) ≤ (p : ℝ) * (1 + Real.log p) := hsum_neg_p a₀ hL
      have hfJ_p : (∑ t ∈ nzZ, ‖fJ t‖) ≤ (p : ℝ) * (1 + Real.log p) := hsum_neg_p b₀ hM
      have hprod_IJ : (∑ s ∈ nzZ, ‖fI s‖) * (∑ t ∈ nzZ, ‖fJ t‖) ≤
          ((p : ℝ) * (1 + Real.log p)) * ((p : ℝ) * (1 + Real.log p)) :=
        mul_le_mul hfI_p hfJ_p (sum_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg hp_pos.le (add_nonneg zero_le_one
            (Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le))))
      calc ‖∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c)‖
          ≤ (2 * Real.sqrt p) * ((∑ s ∈ nzZ, ‖fI s‖) * (∑ t ∈ nzZ, ‖fJ t‖)) := by
              rw [← mul_assoc]
              exact hdouble_bound
        _ ≤ (2 * Real.sqrt p) * (((p : ℝ) * (1 + Real.log p)) * ((p : ℝ) * (1 + Real.log p))) :=
            mul_le_mul_of_nonneg_left hprod_IJ (by positivity)
        _ = (p : ℝ) ^ 2 * (2 * Real.sqrt p * (1 + Real.log p) ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul_p2 (by positivity)
  have htri : |(N_cnt : ℝ) - (L * M : ℝ) / (p : ℝ)| ≤
      |(N_cnt : ℝ) - (L * M : ℝ) / (p : ℝ) - errZero| + |errZero| := by
    simpa only [sub_add_cancel] using abs_add_le ((N_cnt : ℝ) - (L * M : ℝ) / (p : ℝ) - errZero)
      errZero
  linarith only [htri, hquot_le, herrZero_abs]

end ModInvShortInterval

end Cslib.NumberTheory
