/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.BitString.ToeplitzHash
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Toeplitz 2-universality, Paley–Zygmund coverage, and preimage-hash bounds

This module proves the general coverage and preimage-hash Cauchy–Schwarz bounds for any
two-universal (and hence any pairwise independent) hash family under a uniform seed, and
specializes them to the binary linear Toeplitz family `Cslib.BitString.toeplitzMul` (defined in
`CslibFrontier.Probability.BitString.ToeplitzHash`).

## Main results

* `Cslib.Probability.IsTwoUniversal.one_sub_div_lt_dens_exists_apply_eq`: Paley–Zygmund coverage
  lower bound `1 - |Y| / #S < Pr_{s, u}[∃ w ∈ S, h s w = u]` for nonempty `S`.
* `Cslib.Probability.IsTwoUniversal.preimage_sq_le`: preimage-hash Cauchy–Schwarz inequality
  `ε_real ^ 2 ≤ (1 + |Y| / #S) * ε_sim`.
* `Cslib.Probability.preimage_support_le`: support bound `ε_sim ≤ #S / |Y|` when `g` vanishes
  outside `{ (s, u) | u ∈ S.image (h s) }`.
* `Cslib.Probability.IsPairwiseIndependentHash.one_sub_div_lt_dens_exists_apply_eq`,
  `Cslib.Probability.IsPairwiseIndependentHash.preimage_sq_le`: bridges from
  `IsPairwiseIndependentHash`.
* `Cslib.BitString.dens_filter_toeplitzMul_eq`, `Cslib.BitString.toeplitzMul_coverage_gt`,
  `Cslib.BitString.toeplitzMul_preimage_sq_le`, `Cslib.BitString.toeplitzMul_preimage_support_le`:
  specializations to binary Toeplitz matrices.

## References

* [J. L. Carter, M. N. Wegman, *Universal Classes of Hash Functions*][CarterWegman1979]
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, Section 4.6][KatzLindell2020]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Probability

open Finset
open scoped BigOperators ENNReal

section TwoUniversalPreimage

variable {Seed X Y : Type*} [Fintype Seed] [Fintype Y]

private lemma sum_card_filter_eq_mul [DecidableEq Y] (h : Seed → X → Y) (S : Finset X) :
    ∑ p : Seed × Y, (#{w ∈ S | h p.1 w = p.2} : ℝ) =
      (Fintype.card Seed : ℝ) * (#S : ℝ) := by
  rw [Fintype.sum_prod_type]
  have hrow (s : Seed) : ∑ u : Y, (#{w ∈ S | h s w = u} : ℝ) = (#S : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma sum_card_filter_sq_eq [DecidableEq Y] (h : Seed → X → Y) (S : Finset X) :
    ∑ p : Seed × Y, (#{w ∈ S | h p.1 w = p.2} : ℝ) ^ 2 =
      ∑ s : Seed, ∑ w ∈ S, ∑ w' ∈ S, if h s w = h s w' then (1 : ℝ) else 0 := by
  have hterm (s : Seed) (w w' : X) :
      (∑ u : Y, (if h s w = u then (1 : ℝ) else 0) * (if h s w' = u then (1 : ℝ) else 0)) =
        if h s w = h s w' then 1 else 0 := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      eq_comm (a := h s w)]
  have hrhs : (∑ s : Seed, ∑ w ∈ S, ∑ w' ∈ S, if h s w = h s w' then (1 : ℝ) else 0) =
      ∑ s : Seed, ∑ w ∈ S, ∑ w' ∈ S, ∑ u : Y,
        (if h s w = u then (1 : ℝ) else 0) * (if h s w' = u then (1 : ℝ) else 0) := by
    simp_rw [hterm]
  rw [hrhs]
  sum_ring [Fintype.sum_prod_type, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

private lemma sum_card_filter_sq_le [DecidableEq Y] [Nonempty Seed] {h : Seed → X → Y}
    (hh : IsTwoUniversal (PMF.uniformOfFintype Seed) h) (S : Finset X) :
    ∑ p : Seed × Y, (#{w ∈ S | h p.1 w = p.2} : ℝ) ^ 2 ≤
      (Fintype.card Seed : ℝ) * (#S + #S * (#S - 1) / (Fintype.card Y : ℝ)) := by
  classical
  rw [sum_card_filter_sq_eq, Finset.sum_comm]
  have hdiag : ∑ w ∈ S, ∑ w' ∈ S, ∑ s : Seed, (if h s w = h s w' then (1 : ℝ) else 0) =
      (Fintype.card Seed : ℝ) * #S +
        ∑ p ∈ S.offDiag, ∑ s : Seed, (if h s p.1 = h s p.2 then (1 : ℝ) else 0) := by
    rw [← Finset.sum_product']
    have hsplit : S ×ˢ S = S.diag ∪ S.offDiag := (Finset.diag_union_offDiag S).symm
    rw [hsplit, Finset.sum_union (Finset.disjoint_diag_offDiag S)]
    congr 1
    rw [Finset.diag, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Function.diag_apply, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_comm]
  have hoff : ∑ p ∈ S.offDiag, ∑ s : Seed, (if h s p.1 = h s p.2 then (1 : ℝ) else 0) ≤
      (Fintype.card Seed : ℝ) * (#S * (#S - 1) / (Fintype.card Y : ℝ)) := by
    have hpt : ∀ p ∈ S.offDiag,
        (∑ s : Seed, if h s p.1 = h s p.2 then (1 : ℝ) else 0) ≤
          (Fintype.card Seed : ℝ) / (Fintype.card Y : ℝ) := by
      intro p hp
      have hexp := hh.expect_boole_le (Finset.mem_offDiag.1 hp).2.2
      rw [Fintype.expect_eq_sum_div_card] at hexp
      have hSeed : (0 : ℝ) < Fintype.card Seed := Nat.cast_pos.2 Fintype.card_pos
      rw [div_le_iff₀ hSeed] at hexp
      simpa only [div_eq_mul_inv, mul_comm] using hexp
    calc ∑ p ∈ S.offDiag, ∑ s : Seed, (if h s p.1 = h s p.2 then (1 : ℝ) else 0)
        ≤ ∑ _p ∈ S.offDiag, (Fintype.card Seed : ℝ) / (Fintype.card Y : ℝ) :=
          Finset.sum_le_sum hpt
      _ = (S.offDiag.card : ℝ) * ((Fintype.card Seed : ℝ) / (Fintype.card Y : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card Seed : ℝ) * (#S * (#S - 1) / (Fintype.card Y : ℝ)) := by
          rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
          ring
  have hcomm : ∑ w ∈ S, ∑ s : Seed, ∑ w' ∈ S, (if h s w = h s w' then (1 : ℝ) else 0) =
      ∑ w ∈ S, ∑ w' ∈ S, ∑ s : Seed, (if h s w = h s w' then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hcomm, hdiag]
  linarith

private lemma sum_card_filter_sq_lt [DecidableEq Y] [Nonempty Seed] [Nonempty Y] {h : Seed → X → Y}
    (hh : IsTwoUniversal (PMF.uniformOfFintype Seed) h) {S : Finset X} (hS : S.Nonempty) :
    ∑ p : Seed × Y, (#{w ∈ S | h p.1 w = p.2} : ℝ) ^ 2 <
      (Fintype.card Seed : ℝ) * (#S + #S ^ 2 / (Fintype.card Y : ℝ)) := by
  refine (sum_card_filter_sq_le hh S).trans_lt ?_
  have hSeed : (0 : ℝ) < Fintype.card Seed := Nat.cast_pos.2 Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hSp : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
  gcongr
  nlinarith

/-- **Paley–Zygmund coverage lower bound**: for any two-universal hash family with a uniform
seed, an independent uniform target `u : Y`, and any nonempty finite set `S ⊆ X`,
`1 - |Y| / #S < Pr_{s, u}[∃ w ∈ S, h s w = u]`. -/
theorem IsTwoUniversal.one_sub_div_lt_dens_exists_apply_eq [Nonempty Seed] [Nonempty Y]
    [DecidableEq Y] {h : Seed → X → Y} (hh : IsTwoUniversal (PMF.uniformOfFintype Seed) h)
    {S : Finset X} (hS : S.Nonempty) :
    1 - (Fintype.card Y : ℝ) / (#S : ℝ) <
      (Finset.dens {p : Seed × Y | ∃ w ∈ S, h p.1 w = p.2} : ℝ) := by
  classical
  have hSeed : (0 : ℝ) < Fintype.card Seed := Nat.cast_pos.2 Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hSpos : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
  let hit : Finset (Seed × Y) := Finset.univ.filter fun p : Seed × Y => ∃ w ∈ S, h p.1 w = p.2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Seed × Y))
    (fun p => (#{w ∈ S | h p.1 w = p.2} : ℝ)) (fun p => if p ∈ hit then (1 : ℝ) else 0)
  have hsum_eq : ∑ p : Seed × Y, (#{w ∈ S | h p.1 w = p.2} : ℝ) *
      (if p ∈ hit then (1 : ℝ) else 0) = (Fintype.card Seed : ℝ) * #S := by
    rw [← sum_card_filter_eq_mul h S]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ hit
    · simp only [hp, ↓reduceIte, mul_one]
    · have hempty : #{w ∈ S | h p.1 w = p.2} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw heq
        exact hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hw, heq⟩)
      simp only [hempty, Nat.cast_zero, zero_mul]
  have hind_sq : ∑ p : Seed × Y, (if p ∈ hit then (1 : ℝ) else 0 : ℝ) ^ 2 = (#hit : ℝ) := by
    simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hhit_pos : (0 : ℝ) < #hit := by
    by_contra h0
    have h0' : (#hit : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
    rw [hsum_eq, hind_sq, h0', mul_zero] at hcs
    nlinarith [mul_pos hSeed hSpos]
  rw [hsum_eq, hind_sq] at hcs
  have hprod_lt : ((Fintype.card Seed : ℝ) * #S) ^ 2 <
      (Fintype.card Seed : ℝ) * (#S + #S ^ 2 / (Fintype.card Y : ℝ)) * (#hit : ℝ) :=
    hcs.trans_lt (mul_lt_mul_of_pos_right (sum_card_filter_sq_lt hh hS) hhit_pos)
  have hdens : (Finset.dens hit : ℝ) = (#hit : ℝ) / ((Fintype.card Seed : ℝ) * Fintype.card Y) := by
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
      Fintype.card_prod, Nat.cast_mul]
  have hrecip : 1 - (Fintype.card Y : ℝ) / (#S : ℝ) ≤
      1 / (1 + (Fintype.card Y : ℝ) / (#S : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((Fintype.card Y : ℝ) / (#S : ℝ))]
  have hone_lt : 1 < (1 + (Fintype.card Y : ℝ) / (#S : ℝ)) * (Finset.dens hit : ℝ) := by
    rw [hdens, mul_div_assoc', lt_div_iff₀ (by positivity), one_mul]
    have hfactor := mul_lt_mul_of_pos_right hprod_lt hY
    have hlhs : ((Fintype.card Seed : ℝ) * #S) ^ 2 * (Fintype.card Y : ℝ) =
        (#S : ℝ) ^ 2 * Fintype.card Seed * (Fintype.card Seed * Fintype.card Y) := by ring
    have hrhs : (Fintype.card Seed : ℝ) * (#S + #S ^ 2 / (Fintype.card Y : ℝ)) *
        (#hit : ℝ) * (Fintype.card Y : ℝ) =
        (#S : ℝ) ^ 2 * Fintype.card Seed * ((1 + Fintype.card Y / #S) * (#hit : ℝ)) := by
      field_simp; ring
    rw [hlhs, hrhs] at hfactor
    exact lt_of_mul_lt_mul_left hfactor (by positivity : 0 ≤ (#S : ℝ) ^ 2 * Fintype.card Seed)
  have hdiv : 1 / (1 + (Fintype.card Y : ℝ) / (#S : ℝ)) < (Finset.dens hit : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  convert hrecip.trans_lt hdiv using 3

/-- **Preimage-hash Cauchy–Schwarz inequality**: for any two-universal hash family `h`,
nonempty `S ⊆ X`, and `g : Seed × Y → [0, 1]`, writing `ε_sim = 𝔼_{s, u}[g(s, u)]` and
`ε_real = 𝔼_{w ∈ S, s}[g(s, h s w)]`, we have `ε_real ^ 2 ≤ (1 + |Y| / #S) * ε_sim`. -/
theorem IsTwoUniversal.preimage_sq_le [Nonempty Seed] [Nonempty Y]
    {h : Seed → X → Y} (hh : IsTwoUniversal (PMF.uniformOfFintype Seed) h)
    {S : Finset X} (hS : S.Nonempty) (g : Seed × Y → ℝ)
    (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) :
    (((∑ s : Seed, ∑ w ∈ S, g (s, h s w)) / ((Fintype.card Seed : ℝ) * (#S : ℝ))) ^ 2) ≤
      (1 + (Fintype.card Y : ℝ) / (#S : ℝ)) *
        ((∑ p : Seed × Y, g p) / ((Fintype.card Seed : ℝ) * (Fintype.card Y : ℝ))) := by
  classical
  have hSeed : (0 : ℝ) < Fintype.card Seed := Nat.cast_pos.2 Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hSpos : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
  let q : Seed × Y → ℝ := fun p => (#{w ∈ S | h p.1 w = p.2} : ℝ) * Fintype.card Y / #S
  have hqsum : ∑ p : Seed × Y, q p * g p =
      ((Fintype.card Y : ℝ) / (#S : ℝ)) * ∑ s : Seed, ∑ w ∈ S, g (s, h s w) := by
    have hrhs : ((Fintype.card Y : ℝ) / (#S : ℝ)) * ∑ s : Seed, ∑ w ∈ S, g (s, h s w) =
        ((Fintype.card Y : ℝ) / (#S : ℝ)) *
          ∑ s : Seed, ∑ w ∈ S, ∑ u : Y, (if h s w = u then (1 : ℝ) else 0) * g (s, u) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hrhs]
    sum_ring [Fintype.sum_prod_type, q, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Seed × Y)) q g
  have hg2 : ∑ p : Seed × Y, g p ^ 2 ≤ ∑ p : Seed × Y, g p :=
    Finset.sum_le_sum fun p _ => by nlinarith [hg0 p, hg1 p]
  have hq2 : ∑ p : Seed × Y, q p ^ 2 ≤
      (Fintype.card Seed : ℝ) * (Fintype.card Y : ℝ) * (1 + (Fintype.card Y : ℝ) / (#S : ℝ)) := by
    have hq_sq (p : Seed × Y) : q p ^ 2 =
        ((Fintype.card Y : ℝ) / (#S : ℝ)) ^ 2 * (#{w ∈ S | h p.1 w = p.2} : ℝ) ^ 2 := by
      simp only [q]; ring
    simp_rw [hq_sq, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_card_filter_sq_le hh S) (sq_nonneg _)).trans ?_
    have h1 : ((Fintype.card Y : ℝ) / (#S : ℝ)) ^ 2 *
        ((Fintype.card Seed : ℝ) * (#S + #S * (#S - 1) / (Fintype.card Y : ℝ))) =
        (Fintype.card Seed : ℝ) * (Fintype.card Y : ℝ) *
          ((#S - 1) / #S + Fintype.card Y / #S) := by field_simp; ring
    rw [h1]
    have hle : (#S - 1 : ℝ) / #S + Fintype.card Y / #S ≤ 1 + Fintype.card Y / #S := by
      linarith [(div_le_one hSpos).2 (by linarith : (#S : ℝ) - 1 ≤ #S)]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hden_pos : (0 : ℝ) < ((Fintype.card Seed : ℝ) * (Fintype.card Y : ℝ)) ^ 2 := by positivity
  have hreal_eq : (∑ s : Seed, ∑ w ∈ S, g (s, h s w)) / ((Fintype.card Seed : ℝ) * (#S : ℝ)) =
      (∑ p : Seed × Y, q p * g p) / ((Fintype.card Seed : ℝ) * (Fintype.card Y : ℝ)) := by
    rw [hqsum]; field_simp
  rw [hreal_eq, div_pow, div_le_iff₀ hden_pos]
  calc (∑ p : Seed × Y, q p * g p) ^ 2
      ≤ (∑ p : Seed × Y, q p ^ 2) * (∑ p : Seed × Y, g p ^ 2) := hcs
    _ ≤ ((Fintype.card Seed : ℝ) * (Fintype.card Y : ℝ) *
          (1 + (Fintype.card Y : ℝ) / (#S : ℝ))) * (∑ p : Seed × Y, g p) :=
        mul_le_mul hq2 hg2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (1 + (Fintype.card Y : ℝ) / (#S : ℝ)) *
          ((∑ p : Seed × Y, g p) / ((Fintype.card Seed : ℝ) * (Fintype.card Y : ℝ))) *
          ((Fintype.card Seed : ℝ) * (Fintype.card Y : ℝ)) ^ 2 := by field_simp

/-- **Preimage-hash support bound**: if `g : Seed × Y → ℝ` satisfies `g ≤ 1` and vanishes
whenever `u ∉ S.image (h s)`, then `𝔼_{s, u}[g(s, u)] ≤ #S / |Y|`. -/
theorem preimage_support_le [Nonempty Seed] [Nonempty Y] [DecidableEq Y]
    (h : Seed → X → Y) (S : Finset X) (g : Seed × Y → ℝ) (hg1 : ∀ p, g p ≤ 1)
    (hsupp : ∀ s u, u ∉ S.image (h s) → g (s, u) = 0) :
    (∑ p : Seed × Y, g p) / ((Fintype.card Seed : ℝ) * (Fintype.card Y : ℝ)) ≤
      (#S : ℝ) / (Fintype.card Y : ℝ) := by
  have hSeed : (0 : ℝ) < Fintype.card Seed := Nat.cast_pos.2 Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hsum : ∑ p : Seed × Y, g p ≤ (Fintype.card Seed : ℝ) * (#S : ℝ) := by
    rw [Fintype.sum_prod_type]
    calc ∑ s : Seed, ∑ u : Y, g (s, u)
        = ∑ s : Seed, ∑ u ∈ S.image (h s), g (s, u) := by
          refine Finset.sum_congr rfl fun s _ => (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          exact fun u _ hu => hsupp s u hu
      _ ≤ ∑ s : Seed, (#(S.image (h s)) : ℝ) := by
          refine Finset.sum_le_sum fun s _ => ?_
          simpa using Finset.sum_le_sum fun u _ => hg1 (s, u)
      _ ≤ ∑ _s : Seed, (#S : ℝ) :=
          Finset.sum_le_sum fun s _ => Nat.cast_le.2 Finset.card_image_le
      _ = (Fintype.card Seed : ℝ) * (#S : ℝ) := by simp
  rw [div_le_div_iff₀ (by positivity) hY]
  nlinarith

/-- Bridge for pairwise independent hash families: Paley–Zygmund coverage lower bound. -/
theorem IsPairwiseIndependentHash.one_sub_div_lt_dens_exists_apply_eq [Nonempty Seed] [Nonempty Y]
    [DecidableEq Y] {h : Seed → X → Y} (hh : IsPairwiseIndependentHash h) {S : Finset X}
    (hS : S.Nonempty) :
    1 - (Fintype.card Y : ℝ) / (#S : ℝ) <
      (Finset.dens {p : Seed × Y | ∃ w ∈ S, h p.1 w = p.2} : ℝ) :=
  hh.isTwoUniversal.one_sub_div_lt_dens_exists_apply_eq hS

/-- Bridge for pairwise independent hash families: preimage-hash Cauchy–Schwarz inequality. -/
theorem IsPairwiseIndependentHash.preimage_sq_le [Nonempty Seed] [Nonempty Y] [DecidableEq Y]
    {h : Seed → X → Y} (hh : IsPairwiseIndependentHash h) {S : Finset X} (hS : S.Nonempty)
    (g : Seed × Y → ℝ) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) :
    (((∑ s : Seed, ∑ w ∈ S, g (s, h s w)) / ((Fintype.card Seed : ℝ) * (#S : ℝ))) ^ 2) ≤
      (1 + (Fintype.card Y : ℝ) / (#S : ℝ)) *
        ((∑ p : Seed × Y, g p) / ((Fintype.card Seed : ℝ) * (Fintype.card Y : ℝ))) :=
  hh.isTwoUniversal.preimage_sq_le hS g hg0 hg1

end TwoUniversalPreimage

end Cslib.Probability

namespace Cslib.BitString

open Cslib Cslib.Probability Matrix Finset

/-- **Exact 2-universality of binary Toeplitz matrices**: for distinct `w, w' : BitString M`,
`Pr_a[toeplitzMul a w = toeplitzMul a w'] = 2 ^ (-L)`. -/
theorem dens_filter_toeplitzMul_eq {L M : ℕ} {w w' : BitString M} (hw : w ≠ w') :
    Finset.dens {a : BitString (L + M - 1) | toeplitzMul a w = toeplitzMul a w'} =
      (2 ^ L : ℚ≥0)⁻¹ := by
  have hmap := uniform_toeplitzMul_nonzero (L := L) (sub_ne_zero.2 hw)
  have hdens_eq :
      Finset.dens {a : BitString (L + M - 1) | toeplitzMul a w = toeplitzMul a w'} =
        Finset.dens {a : BitString (L + M - 1) | toeplitzMul a (w - w') = 0} := by
    congr 1
    ext a
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [toeplitzMul, mulVec_sub, sub_eq_zero]
  rw [hdens_eq]
  have hval := congrArg (fun μ => (μ 0).toReal) hmap
  rw [PMF.toReal_uniformOfFintype_map_apply, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, card] at hval
  have hval' : ((Finset.dens {a : BitString (L + M - 1) | toeplitzMul a (w - w') = 0} : ℚ≥0) : ℝ) =
      ((2 ^ L : ℚ≥0)⁻¹ : ℝ) := by
    simpa [Set.mem_ofPred_eq] using hval
  exact_mod_cast hval'

/-- **Paley–Zygmund coverage bound for binary Toeplitz matrices**: for any nonempty
`S : Finset (BitString M)`, `1 - 2 ^ L / #S < Pr_{a, u}[∃ w ∈ S, toeplitzMul a w = u]`. -/
theorem toeplitzMul_coverage_gt {L M : ℕ} {S : Finset (BitString M)} (hS : S.Nonempty) :
    1 - (2 : ℝ) ^ L / (#S : ℝ) <
      (Finset.dens {p : BitString (L + M - 1) × BitString L |
        ∃ w ∈ S, toeplitzMul p.1 w = p.2} : ℝ) := by
  have h := (isTwoUniversal_toeplitzMul L M).one_sub_div_lt_dens_exists_apply_eq hS
  simpa [card] using h

/-- **Preimage-hash Cauchy–Schwarz inequality for binary Toeplitz matrices**. -/
theorem toeplitzMul_preimage_sq_le {L M : ℕ} {S : Finset (BitString M)} (hS : S.Nonempty)
    (g : BitString (L + M - 1) × BitString L → ℝ)
    (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) :
    (((∑ a : BitString (L + M - 1), ∑ w ∈ S, g (a, toeplitzMul a w)) /
        ((2 : ℝ) ^ (L + M - 1) * (#S : ℝ))) ^ 2) ≤
      (1 + (2 : ℝ) ^ L / (#S : ℝ)) *
        ((∑ p : BitString (L + M - 1) × BitString L, g p) /
          ((2 : ℝ) ^ (L + M - 1) * (2 : ℝ) ^ L)) := by
  have h := (isTwoUniversal_toeplitzMul L M).preimage_sq_le hS g hg0 hg1
  simpa [card] using h

/-- **Preimage-hash support bound for binary Toeplitz matrices**. -/
theorem toeplitzMul_preimage_support_le {L M : ℕ} (S : Finset (BitString M))
    (g : BitString (L + M - 1) × BitString L → ℝ) (hg1 : ∀ p, g p ≤ 1)
    (hsupp : ∀ a u, u ∉ S.image (toeplitzMul a) → g (a, u) = 0) :
    (∑ p : BitString (L + M - 1) × BitString L, g p) /
        ((2 : ℝ) ^ (L + M - 1) * (2 : ℝ) ^ L) ≤
      (#S : ℝ) / (2 : ℝ) ^ L := by
  have h := preimage_support_le (toeplitzMul (L := L) (M := M)) S g hg1 hsupp
  simpa [card] using h

end Cslib.BitString
