/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.NayakWuConsequences.Base
import CslibFrontier.Computability.QueryComplexity.Quantum.AmbainisAdversary.WeightLayers
import CslibFrontier.Foundations.Quantum.Measurement.Overlap

/-!
# Nayak–Wu lower bounds for approximate `k`-th smallest selection

This module proves Theorem 1.5 of [NayakWu1999] in the quantum value-query model: outputting an
element whose rank lies strictly within `Δ` of `k` (`Cslib.Quantum.IsApproxKthSmallest`, or
`Cslib.Quantum.IsApproxKthSmallestRelaxed`) on `1 ≤ k ≤ |ι|`, `1 ≤ Δ`, `4 * Δ ≤ |ι|` requires
`(1 - 2√(ε(1-ε))) (√(|ι| / Δ) + √(k (|ι| - k)) / Δ) ≤ 32 T` for general unitary value oracles
(`≤ 16 T` when the two-value step difference is involutive), plus the corresponding `T + 1` bounds
for index-returning algorithms.

## Main results

* `Cslib.Quantum.one_sub_mul_kthSmallest_twoValues_le`, `Cslib.Quantum.one_sub_mul_kthSmallest_le`,
  `Cslib.Quantum.one_sub_mul_kthSmallest_le_of_involution`: Theorem 1.5 of [NayakWu1999] in
  two-valued, general linear-order, and involutive-difference oracle settings.
* `Cslib.Quantum.kthSmallest_lower_bound`, `Cslib.Quantum.kthSmallest_involution_lower_bound`:
  bounded-error (`ε = 1 / 3`) forms of Theorem 1.5 (`576 * T` and `288 * T`).
* `Cslib.Quantum.one_sub_mul_kthSmallest_index_le`, `Cslib.Quantum.kthSmallest_index_lower_bound`,
  `Cslib.Quantum.one_sub_mul_kthSmallest_perm_index_le`: `T + 1` lower bounds for index-returning
  value-query algorithms.

## References

* [A. Nayak, F. Wu, *The quantum query complexity of approximating the median and related
  statistics*][NayakWu1999], Theorem 1.5 (arXiv:quant-ph/9804066v2).
-/

public section

namespace Cslib.Quantum

open Finset BitString

/-! ### Theorem 1.5: Δ-approximate `k`-th smallest element -/

section KthSmallest

private theorem kthSmallest_le_of_weight_le {ι α : Type*} [Fintype ι] [LinearOrder α]
    {n : ℕ} (e : ι ≃ Fin n) (hn : Fintype.card ι = n) (a₀ a₁ : α)
    {k : ℕ} {Δ : ℝ} (b : BitString n)
    (hw : weight b = 0 ∨ (weight b : ℝ) + Δ ≤ n - k)
    {y : α} (hy : IsApproxKthSmallestRelaxed (embedSeq e a₀ a₁ b) k Δ y) :
    y ≤ a₀ := by
  refine le_of_card_embedSeq_lt e a₀ a₁ b ?_
  rcases hw with hw0 | hwle
  · rw [hw0, Nat.cast_zero, sub_zero]
    exact_mod_cast hn ▸ hy.1
  · linarith [hy.2.2.1]

private theorem kthSmallest_gt_of_weight_ge {ι α : Type*} [Fintype ι] [LinearOrder α]
    {n : ℕ} (e : ι ≃ Fin n) (hn : Fintype.card ι = n) {a₀ a₁ : α} (ha : a₀ < a₁)
    {k : ℕ} {Δ : ℝ} (b : BitString n)
    (hw : weight b = n ∨ (n : ℝ) - k + Δ ≤ weight b)
    {y : α} (hy : IsApproxKthSmallestRelaxed (embedSeq e a₀ a₁ b) k Δ y) :
    a₀ < y := by
  refine lt_of_card_lt_embedSeq e ha b ?_
  rcases hw with hwn | hwge
  · rw [hwn]
    exact_mod_cast hn ▸ hy.2.1
  · linarith [hn ▸ hy.2.2.2]

private theorem one_sub_mul_kthSmallest_le_of_sim {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    {n : ℕ} (e : ι ≃ Fin n) (hn : Fintype.card ι = n)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) {a₀ a₁ : α} (ha : a₀ < a₁) {k : ℕ} {Δ ε : ℝ}
    (hkn : k ≤ n) (hΔ_lo : 1 ≤ Δ) (hΔ_hi : 4 * Δ ≤ n)
    (Vsim : ℕ → State n (V × W) →ₗᵢ[ℂ] State n (V × W)) (φ₀ : State n (V × W)) (T_bool : ℕ)
    (hφ₀ : ‖φ₀‖ = 1)
    (hsim : ∀ (b : BitString n) (S : Finset (ι × V × W)),
      measureProb (run Vsim φ₀ b T_bool) (S.map (embedOutcome e)) =
        measureProb (runValue step U ψ₀ (embedSeq e a₀ a₁ b) T) S)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T)
        (univ.filter fun p => IsApproxKthSmallestRelaxed X k Δ (out p))))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) * (√(n / Δ) + √((k : ℝ) * (n - k)) / Δ) ≤ 16 * T_bool := by
  classical
  set c₁ := n - k
  have hcsub : (c₁ : ℝ) = n - k := Nat.cast_sub hkn
  have hΔ_pos : 0 < Δ := zero_lt_one.trans_le hΔ_lo
  have hpair (t₁ t₂ : ℕ) (hne : t₁ ≠ t₂) (ht₁ : t₁ ≤ n) (ht₂ : t₂ ≤ n)
      (hmin : min t₁ t₂ ≤ c₁) (hmax : c₁ ≤ max t₁ t₂) (hsep₁ : t₁ = 0 ∨ (t₁ : ℝ) + Δ ≤ c₁)
      (hsep₂ : t₂ = n ∨ (c₁ : ℝ) + Δ ≤ t₂) (hgap : |(t₁ : ℝ) - t₂| ≤ 4 * Δ) :
      (1 - 2 * √(ε * (1 - ε))) * (√(n / Δ) + √((k : ℝ) * (n - k)) / Δ) ≤ 16 * T_bool := by
    have hsep := measureProb_sim_sep e step U hψ₀ T out
      (fun X y => IsApproxKthSmallestRelaxed X k Δ y) Vsim φ₀ T_bool hsim hgood
      (fun b hb y hy => kthSmallest_le_of_weight_le e hn a₀ a₁ b
        (hb ▸ hsep₁.imp_right fun h => by linarith only [h, hcsub]) hy)
      (fun b hb y hy => kthSmallest_gt_of_weight_ge e hn ha b
        (hb ▸ hsep₂.imp_right fun h => by linarith only [h, hcsub]) hy)
    exact ((by nlinarith only [hcsub] : ((c₁ : ℝ) * (n - c₁)) = (k : ℝ) * (n - k)) ▸ approx_scale_le
      (one_sub_two_mul_sqrt_nonneg ε) (Nat.cast_nonneg n) hΔ_pos
      (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))) hgap
      (one_sub_mul_add_le_four_mul_mul_abs_sub_of_weight Vsim hφ₀ T_bool _ hne ht₁ ht₂
        hsep.1 hsep.2 hε hmin hmax)).trans_eq (by ring)
  set d₁ := Nat.ceil Δ
  set d₂ := Nat.ceil (2 * Δ)
  have hd₁_pos := Nat.ceil_pos.mpr hΔ_pos
  have hd₂_pos := Nat.ceil_pos.mpr (mul_pos zero_lt_two hΔ_pos)
  have hd₁_ge : Δ ≤ d₁ := Nat.le_ceil Δ
  have hd₂_ge : 2 * Δ ≤ d₂ := Nat.le_ceil (2 * Δ)
  have h4 : (d₂ : ℝ) ≤ 4 * Δ := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Δ), hΔ_lo]
  have hd₂_le_n : d₂ ≤ n := mod_cast (by linarith only [h4, hΔ_hi] : (d₂ : ℝ) ≤ n)
  by_cases hhi : c₁ + d₁ ≤ n
  · by_cases hlo : d₁ ≤ c₁
    · refine hpair (c₁ - d₁) (c₁ + d₁) (by omega) (by omega) (by omega)
        (min_le_of_left_le (Nat.sub_le _ _)) (le_max_of_le_right (Nat.le_add_right _ _))
        (Or.inr (by linarith only [Nat.cast_sub (R := ℝ) hlo, hd₁_ge]))
        (Or.inr (by linarith only [Nat.cast_add (R := ℝ) c₁ d₁, hd₁_ge])) ?_
      rw [Nat.cast_sub hlo, Nat.cast_add,
        abs_of_nonpos (by linarith only [Nat.cast_nonneg (α := ℝ) d₁])]
      linarith only [Nat.ceil_lt_add_one hΔ_pos.le, hΔ_lo]
    · have hc₁_lt : (c₁ : ℝ) < Δ := Nat.lt_ceil.mp (by omega)
      refine hpair 0 d₂ (by omega) (Nat.zero_le n) hd₂_le_n (min_le_of_left_le (Nat.zero_le c₁))
        (le_max_of_le_right (mod_cast (by linarith only [hc₁_lt, hd₂_ge, hΔ_pos] : (c₁ : ℝ) ≤ d₂)))
        (Or.inl rfl) (Or.inr (by linarith only [hc₁_lt, hd₂_ge])) ?_
      simpa only [Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast] using h4
  · have hk_lt : (k : ℝ) < Δ := Nat.lt_ceil.mp (by omega)
    have hk_le_d₂ : k ≤ d₂ := mod_cast (by linarith only [hk_lt, hd₂_ge, hΔ_pos] : (k : ℝ) ≤ d₂)
    refine hpair (n - d₂) n (by omega) (Nat.sub_le n d₂) le_rfl (min_le_of_left_le (by omega))
      (le_max_of_le_right (Nat.sub_le n k))
      (Or.inr (by linarith only [hcsub, hk_lt, hd₂_ge, Nat.cast_sub (R := ℝ) hd₂_le_n]))
      (Or.inl rfl) ?_
    simpa only [Nat.cast_sub hd₂_le_n, sub_sub_cancel_left, abs_neg, Nat.abs_cast] using h4

/-- **Theorem 1.5 (arbitrary unitary oracle, two-valued domain)** ([NayakWu1999]): any `T`-query
value-query algorithm outputting an element satisfying `IsApproxKthSmallestRelaxed` on all
`{a₀, a₁}`-valued inputs (`a₀ < a₁`) with failure probability `ε ≤ 1 / 2` satisfies
`(1 - 2√(ε(1-ε))) (√(|ι| / Δ) + √(k (|ι| - k)) / Δ) ≤ 32 T`. -/
theorem one_sub_mul_kthSmallest_twoValues_le {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) (a₀ a₁ : α) (ha : a₀ < a₁) {k : ℕ} {Δ ε : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (hΔ_lo : 1 ≤ Δ) (hΔ_hi : 4 * Δ ≤ Fintype.card ι)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T)
        (univ.filter fun p => IsApproxKthSmallestRelaxed X k Δ (out p))))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) *
        (√((Fintype.card ι : ℝ) / Δ) + √((k : ℝ) * (Fintype.card ι - k)) / Δ) ≤
      32 * T := by
  let _ := hk1
  let e := Fintype.equivFin ι
  obtain ⟨Vsim, φ₀, hφ₀, hsim⟩ := exists_sim_value e step a₀ a₁ U ψ₀ T
  have hbound := one_sub_mul_kthSmallest_le_of_sim e rfl step U hψ₀ T out ha hkn hΔ_lo
    hΔ_hi Vsim φ₀ (2 * T) (hφ₀.trans hψ₀) hsim hgood hε
  push_cast at hbound
  exact hbound.trans_eq (by ring)

/-- **Theorem 1.5 (arbitrary unitary oracle)** ([NayakWu1999]): over any nontrivial linear order
`α`, a `T`-query value-query algorithm approximating the `k`-th smallest element within `< Δ`
(`1 ≤ k ≤ |ι|`, `1 ≤ Δ`, `4 * Δ ≤ |ι|`) with failure probability `ε ≤ 1 / 2` satisfies
`(1 - 2√(ε(1-ε))) (√(|ι| / Δ) + √(k (|ι| - k)) / Δ) ≤ 32 T`. -/
theorem one_sub_mul_kthSmallest_le {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α] [Nontrivial α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) {k : ℕ} {Δ ε : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (hΔ_lo : 1 ≤ Δ) (hΔ_hi : 4 * Δ ≤ Fintype.card ι)
    (hgood : ∀ X : ι → α, 1 - ε ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T)
        (univ.filter fun p => IsApproxKthSmallestRelaxed X k Δ (out p))))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) *
        (√((Fintype.card ι : ℝ) / Δ) + √((k : ℝ) * (Fintype.card ι - k)) / Δ) ≤
      32 * T := by
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_lt α
  exact one_sub_mul_kthSmallest_twoValues_le step U hψ₀ T out a₀ a₁ ha hk1 hkn hΔ_lo hΔ_hi
    (fun X _ => hgood X) hε

/-- **Theorem 1.5 (involutive-difference oracle)** ([NayakWu1999]): when the relative step
`(step a₀).symm.trans (step a₁)` is an involution (for instance an XOR oracle), each value query
costs one phase query, tightening the constant from `32` to `16`. -/
theorem one_sub_mul_kthSmallest_le_of_involution {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) (a₀ a₁ : α) (ha : a₀ < a₁)
    (hR : ∀ φ, ((step a₀).symm.trans (step a₁)) (((step a₀).symm.trans (step a₁)) φ) = φ)
    {k : ℕ} {Δ ε : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (hΔ_lo : 1 ≤ Δ) (hΔ_hi : 4 * Δ ≤ Fintype.card ι)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T)
        (univ.filter fun p => IsApproxKthSmallestRelaxed X k Δ (out p))))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) *
        (√((Fintype.card ι : ℝ) / Δ) + √((k : ℝ) * (Fintype.card ι - k)) / Δ) ≤
      16 * T := by
  let _ := hk1
  let e := Fintype.equivFin ι
  obtain ⟨Vsim, φ₀, hφ₀, hsim⟩ := exists_sim_involution e step a₀ a₁ hR U ψ₀ T
  exact one_sub_mul_kthSmallest_le_of_sim e rfl step U hψ₀ T out ha hkn hΔ_lo hΔ_hi Vsim φ₀ T
    (hφ₀.trans hψ₀) hsim hgood hε

private theorem measureProb_isApproxKthSmallestRelaxed_ge {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (ψ₀ : ValueState ι V W) (T : ℕ)
    (out : ι × V × W → α) (X : ι → α) {k : ℕ} {Δ ε : ℝ}
    (h : 1 - ε ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T)
        (univ.filter fun p => IsApproxKthSmallest X k Δ (out p)))) :
    1 - ε ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T)
        (univ.filter fun p => IsApproxKthSmallestRelaxed X k Δ (out p))) := by
  classical
  exact h.trans (measureProb_mono _ fun p hp =>
    mem_filter.mpr ⟨mem_univ p, (mem_filter.mp hp).2.relaxed⟩)

private theorem kthSmallest_one_third_of_le {n k : ℕ} {Δ B : ℝ} (hΔ : 0 ≤ Δ)
    (h : (1 - 2 * √((1 / 3 : ℝ) * (1 - 1 / 3))) *
        (√((n : ℝ) / Δ) + √((k : ℝ) * (n - k)) / Δ) ≤ B) :
    √((n : ℝ) / Δ) + √((k : ℝ) * (n - k)) / Δ ≤ 18 * B :=
  le_eighteen_mul_of_one_sub_mul_le
    (add_nonneg (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hΔ)) h

/-- Bounded-error (`ε = 1 / 3`) form of Theorem 1.5 ([NayakWu1999]) for `IsApproxKthSmallest`:
`√(|ι| / Δ) + √(k (|ι| - k)) / Δ ≤ 576 T`. -/
theorem kthSmallest_lower_bound {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α] [Nontrivial α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) {k : ℕ} {Δ : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (hΔ_lo : 1 ≤ Δ) (hΔ_hi : 4 * Δ ≤ Fintype.card ι)
    (hgood : ∀ X : ι → α, 1 - (1 / 3 : ℝ) ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T)
        (univ.filter fun p => IsApproxKthSmallest X k Δ (out p)))) :
    √((Fintype.card ι : ℝ) / Δ) + √((k : ℝ) * (Fintype.card ι - k)) / Δ ≤ 576 * T :=
  (kthSmallest_one_third_of_le (by linarith only [hΔ_lo])
    (one_sub_mul_kthSmallest_le step U hψ₀ T out hk1 hkn hΔ_lo hΔ_hi
      (fun X => measureProb_isApproxKthSmallestRelaxed_ge step U ψ₀ T out X (hgood X))
      (by norm_num))).trans_eq (by ring)

/-- Bounded-error (`ε = 1 / 3`) form of Theorem 1.5 ([NayakWu1999]) for involutive-difference
oracles: `√(|ι| / Δ) + √(k (|ι| - k)) / Δ ≤ 288 T`. -/
theorem kthSmallest_involution_lower_bound {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) (a₀ a₁ : α) (ha : a₀ < a₁)
    (hR : ∀ φ, ((step a₀).symm.trans (step a₁)) (((step a₀).symm.trans (step a₁)) φ) = φ)
    {k : ℕ} {Δ : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (hΔ_lo : 1 ≤ Δ) (hΔ_hi : 4 * Δ ≤ Fintype.card ι)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - (1 / 3 : ℝ) ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T)
        (univ.filter fun p => IsApproxKthSmallest X k Δ (out p)))) :
    √((Fintype.card ι : ℝ) / Δ) + √((k : ℝ) * (Fintype.card ι - k)) / Δ ≤ 288 * T :=
  (kthSmallest_one_third_of_le (by linarith only [hΔ_lo])
    (one_sub_mul_kthSmallest_le_of_involution step U hψ₀ T out a₀ a₁ ha hR hk1 hkn hΔ_lo
      hΔ_hi (fun X hX => measureProb_isApproxKthSmallestRelaxed_ge step U ψ₀ T out X (hgood X hX))
      (by norm_num))).trans_eq (by ring)

/-- **Theorem 1.5 (index-returning value-query algorithm)** ([NayakWu1999]): a `T`-query
algorithm returning an index `idx p : ι` whose value `X (idx p)` approximates the `k`-th smallest
element is simulated in `T + 1` queries via `Cslib.Quantum.exists_sim_index_to_value`, giving
`(1 - 2√(ε(1-ε))) (√(|ι| / Δ) + √(k (|ι| - k)) / Δ) ≤ 32 (T + 1)`. -/
theorem one_sub_mul_kthSmallest_index_le {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (v₀ : V) (read : V → α) (a₀ a₁ : α) (ha : a₀ < a₁)
    (hread₀ : (open Classical in
      measureProb (step a₀ (ket v₀)) (univ.filter fun v => read v = a₀)) = 1)
    (hread₁ : (open Classical in
      measureProb (step a₁ (ket v₀)) (univ.filter fun v => read v = a₁)) = 1)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (idx : ι × V × W → ι) {k : ℕ} {Δ ε : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (hΔ_lo : 1 ≤ Δ) (hΔ_hi : 4 * Δ ≤ Fintype.card ι)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T)
        (univ.filter fun p => IsApproxKthSmallestRelaxed X k Δ (X (idx p)))))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) *
        (√((Fintype.card ι : ℝ) / Δ) + √((k : ℝ) * (Fintype.card ι - k)) / Δ) ≤
      32 * ((T : ℝ) + 1) := by
  classical
  exact index_to_value_bound_of_twoValues step v₀ read a₀ a₁
    hread₀ hread₁ U hψ₀ T idx
    (fun X y => IsApproxKthSmallestRelaxed X k Δ y) hgood
    fun U' _ hnorm' out' hgood' =>
      one_sub_mul_kthSmallest_twoValues_le step U' hnorm' (T + 1) out' a₀ a₁ ha hk1 hkn
        hΔ_lo hΔ_hi hgood' hε

/-- Bounded-error (`ε = 1 / 3`) form of Theorem 1.5 for index-returning algorithms:
`√(|ι| / Δ) + √(k (|ι| - k)) / Δ ≤ 576 (T + 1)`. -/
theorem kthSmallest_index_lower_bound {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (v₀ : V) (read : V → α) (a₀ a₁ : α) (ha : a₀ < a₁)
    (hread₀ : (open Classical in
      measureProb (step a₀ (ket v₀)) (univ.filter fun v => read v = a₀)) = 1)
    (hread₁ : (open Classical in
      measureProb (step a₁ (ket v₀)) (univ.filter fun v => read v = a₁)) = 1)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (idx : ι × V × W → ι) {k : ℕ} {Δ : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (hΔ_lo : 1 ≤ Δ) (hΔ_hi : 4 * Δ ≤ Fintype.card ι)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - (1 / 3 : ℝ) ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T)
        (univ.filter fun p => IsApproxKthSmallest X k Δ (X (idx p))))) :
    √((Fintype.card ι : ℝ) / Δ) + √((k : ℝ) * (Fintype.card ι - k)) / Δ ≤ 576 * ((T : ℝ) + 1) :=
  (kthSmallest_one_third_of_le (by linarith only [hΔ_lo])
    (one_sub_mul_kthSmallest_index_le step v₀ read a₀ a₁ ha hread₀ hread₁ U hψ₀ T idx
      hk1 hkn hΔ_lo hΔ_hi (fun X hX => measureProb_isApproxKthSmallestRelaxed_ge step U ψ₀ T
        (fun p => X (idx p)) X (hgood X hX)) (by norm_num))).trans_eq (by ring)

/-- Specialization of `one_sub_mul_kthSmallest_index_le` to permutation oracles `permStep π`. -/
theorem one_sub_mul_kthSmallest_perm_index_le {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (π : α → Equiv.Perm V) (v₀ : V) (a₀ a₁ : α) (ha : a₀ < a₁) (hne : π a₀ v₀ ≠ π a₁ v₀)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (idx : ι × V × W → ι) {k : ℕ} {Δ ε : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (hΔ_lo : 1 ≤ Δ) (hΔ_hi : 4 * Δ ≤ Fintype.card ι)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤ (open Classical in
      measureProb (runValue (permStep π) U ψ₀ X T)
        (univ.filter fun p => IsApproxKthSmallestRelaxed X k Δ (X (idx p)))))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) *
        (√((Fintype.card ι : ℝ) / Δ) + √((k : ℝ) * (Fintype.card ι - k)) / Δ) ≤
      32 * ((T : ℝ) + 1) := by
  classical
  exact perm_index_to_value_bound_of_twoValues π v₀ a₀ a₁ hne U hψ₀ T idx
    (fun X y => IsApproxKthSmallestRelaxed X k Δ y) hgood
    fun U' _ hnorm' out' hgood' =>
      one_sub_mul_kthSmallest_twoValues_le (permStep π) U' hnorm' (T + 1) out' a₀ a₁ ha hk1 hkn
        hΔ_lo hΔ_hi hgood' hε

end KthSmallest

end Cslib.Quantum
