/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Hypercontractivity of resampling noise on a finite alphabet

For the noise estimate in [OpenAI2026HamiltonianPermanent, proof of Lemma 6.3], we give
an explicit sufficient condition on the exponents. On a finite alphabet `X` with the uniform
law, the noise operator `T ψ = ρ ψ + (1 - ρ) 𝔼 ψ` with `0 ≤ ρ ≤ 1` maps `L²` into `L^{2+η}`
contractively for nonnegative functions, when `0 ≤ η ≤ 1` and
`ρ² (1 + η (2 + ρ (|X| - 1))) ≤ 1 + η / 2`
(`Cslib.Probability.expect_noise_rpow_le`): writing `ψ = μ (1 + g)` with `𝔼 g = 0`, the Bernoulli
inequality `(1 + t)^η ≤ 1 + η t` reduces the claim to a cubic bound, and `g ≤ |X| - 1`. On words
`ι → X`, the composition of the noise operators of distinct coordinates satisfies the same bound,
by induction over the coordinates with Minkowski's inequality in `L^{(2+η)/2}`
(`Cslib.Probability.expect_noiseL_rpow_le`): the bound is dimension-free.

## Main definitions

* `Cslib.Probability.noise`, `Cslib.Probability.noiseL`.

## Main results

* `Cslib.Probability.expect_noise_rpow_le`, `Cslib.Probability.expect_noiseL_rpow_le`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Probability

/-! ### One coordinate -/

/-- **Hypercontractivity on one coordinate**: for `0 ≤ ρ ≤ 1`, `0 ≤ η ≤ 1` with
`ρ² (1 + η (2 + ρ (|X| - 1))) ≤ 1 + η / 2` and `ψ ≥ 0`,
`𝔼 (ρ ψ + (1 - ρ) 𝔼 ψ)^{2+η} ≤ (𝔼 ψ²)^{(2+η)/2}`. -/
theorem expect_noise_rpow_le {X : Type*} [Fintype X] [Nonempty X] {ρ η : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : ρ ^ 2 * (1 + η * (2 + ρ * ((Fintype.card X : ℝ) - 1))) ≤ 1 + η / 2)
    (ψ : X → ℝ) (hψ : ∀ a, 0 ≤ ψ a) :
    𝔼 a, (ρ * ψ a + (1 - ρ) * 𝔼 b, ψ b) ^ (2 + η) ≤ (𝔼 a, ψ a ^ 2) ^ ((2 + η) / 2) := by
  set μ := 𝔼 b, ψ b with hμ
  set n := (Fintype.card X : ℝ)
  have hn : (1 : ℝ) ≤ n := by
    have : 1 ≤ Fintype.card X := Fintype.card_pos
    change (1 : ℝ) ≤ (Fintype.card X : ℝ)
    exact_mod_cast this
  have hμ0 : 0 ≤ μ := Finset.expect_nonneg fun a _ => hψ a
  have hq : (0 : ℝ) < 2 + η := by linarith
  rcases hμ0.lt_or_eq with hμpos | hμz
  swap
  · -- the zero function
    have h0 : ∀ a, ψ a = 0 := fun a => by
      have := (Finset.expect_eq_zero_iff_of_nonneg (s := univ) (fun a _ => hψ a)).1 hμz.symm a
        (Finset.mem_univ a)
      exact this
    simp only [h0, mul_zero, ← hμz, add_zero]
    rw [Real.zero_rpow hq.ne']
    simp only [Finset.expect_const univ_nonempty]
    exact Real.rpow_nonneg (by simp) _
  -- normalize
  set g : X → ℝ := fun a => ψ a / μ - 1
  have hψg : ∀ a, ψ a = μ * (1 + g a) := fun a => by simp only [g]; field_simp; ring
  have hg0 : 𝔼 a, g a = 0 := by
    simp only [g, Finset.expect_sub_distrib, ← Finset.expect_div, Finset.expect_const univ_nonempty]
    rw [← hμ, div_self hμpos.ne', sub_self]
  have hgl : ∀ a, -1 ≤ g a := fun a => by
    simp only [g]; have := div_nonneg (hψ a) hμpos.le; linarith
  have hgu : ∀ a, g a ≤ n - 1 := fun a => by
    have hsum : ψ a ≤ ∑ b, ψ b := Finset.single_le_sum (fun b _ => hψ b) (Finset.mem_univ a)
    have : ∑ b, ψ b = n * μ := by
      rw [hμ, Finset.expect_eq_sum_div_card, Finset.card_univ]; field_simp; rfl
    have h2 : ψ a / μ ≤ n := by rw [div_le_iff₀ hμpos]; linarith
    simp only [g]
    linarith
  set σ2 := 𝔼 a, g a ^ 2
  have hσ0 : 0 ≤ σ2 := Finset.expect_nonneg fun a _ => sq_nonneg _
  -- the left side
  have hT : ∀ a, ρ * ψ a + (1 - ρ) * μ = μ * (1 + ρ * g a) := fun a => by rw [hψg]; ring
  have hpt : ∀ a, (1 + ρ * g a) ^ (2 + η) ≤
      1 + (2 + η) * (ρ * g a) + (1 + 2 * η) * (ρ * g a) ^ 2 + η * (ρ * g a) ^ 3 := fun a => by
    have ht : -1 ≤ ρ * g a := by
      rcases le_or_gt 0 (g a) with h | h
      · nlinarith
      · nlinarith [hgl a]
    have h1 : 0 ≤ 1 + ρ * g a := by linarith
    rw [Real.rpow_add' h1 (by linarith), Real.rpow_two]
    have hb := rpow_one_add_le_one_add_mul_self ht hη0 hη1
    have := mul_le_mul_of_nonneg_left hb (sq_nonneg (1 + ρ * g a))
    nlinarith [this]
  have hcube : ∀ a, (ρ * g a) ^ 3 ≤ ρ ^ 3 * (n - 1) * g a ^ 2 := fun a => by
    have : g a ^ 3 ≤ (n - 1) * g a ^ 2 := by nlinarith [sq_nonneg (g a), hgu a]
    have hρ3 : 0 ≤ ρ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hρ3]
  have hL : 𝔼 a, (1 + ρ * g a) ^ (2 + η) ≤ 1 + (1 + η / 2) * σ2 := by
    set c := (1 + 2 * η) * ρ ^ 2 + η * ρ ^ 3 * (n - 1)
    calc 𝔼 a, (1 + ρ * g a) ^ (2 + η)
        ≤ 𝔼 a, (1 + ((2 + η) * ρ) * g a + c * g a ^ 2) :=
          Finset.expect_le_expect fun a _ => (hpt a).trans (by nlinarith [hcube a])
      _ = 1 + ((2 + η) * ρ) * 𝔼 a, g a + c * σ2 := by
          rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
            Finset.expect_const univ_nonempty, ← Finset.mul_expect, ← Finset.mul_expect]
      _ = 1 + c * σ2 := by rw [hg0]; ring
      _ ≤ 1 + (1 + η / 2) * σ2 := by
          have : c = ρ ^ 2 * (1 + η * (2 + ρ * (n - 1))) := by simp only [c]; ring
          rw [this]
          nlinarith [mul_le_mul_of_nonneg_right hη hσ0]
  -- the right side
  have hR : 𝔼 a, ψ a ^ 2 = μ ^ 2 * (1 + σ2) := by
    calc 𝔼 a, ψ a ^ 2 = 𝔼 a, (μ ^ 2 + (2 * μ ^ 2) * g a + μ ^ 2 * g a ^ 2) :=
          Finset.expect_congr rfl fun a _ => by rw [hψg]; ring
      _ = μ ^ 2 + (2 * μ ^ 2) * 𝔼 a, g a + μ ^ 2 * σ2 := by
          rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
            Finset.expect_const univ_nonempty, ← Finset.mul_expect, ← Finset.mul_expect]
      _ = μ ^ 2 * (1 + σ2) := by rw [hg0]; ring
  have hbern : 1 + ((2 + η) / 2) * σ2 ≤ (1 + σ2) ^ ((2 + η) / 2) :=
    one_add_mul_self_le_rpow_one_add (by linarith) (by linarith)
  calc 𝔼 a, (ρ * ψ a + (1 - ρ) * μ) ^ (2 + η)
      = 𝔼 a, μ ^ (2 + η) * (1 + ρ * g a) ^ (2 + η) := by
        refine Finset.expect_congr rfl fun a _ => ?_
        rw [hT, Real.mul_rpow hμ0 (by
          rcases le_or_gt 0 (g a) with h | h
          · nlinarith
          · nlinarith [hgl a])]
    _ = μ ^ (2 + η) * 𝔼 a, (1 + ρ * g a) ^ (2 + η) := (Finset.mul_expect _ _ _).symm
    _ ≤ μ ^ (2 + η) * (1 + σ2) ^ ((2 + η) / 2) := by
        refine mul_le_mul_of_nonneg_left (hL.trans ?_) (Real.rpow_nonneg hμ0 _)
        nlinarith [hbern]
    _ = (𝔼 a, ψ a ^ 2) ^ ((2 + η) / 2) := by
        rw [hR, Real.mul_rpow (sq_nonneg μ) (by linarith), ← Real.rpow_natCast,
          ← Real.rpow_mul hμ0]
        congr 2
        push_cast
        ring

/-! ### Minkowski's inequality for averages -/

/-- **Minkowski's inequality for finite sums of functions** in `ℓ^r`, `r ≥ 1`. -/
private theorem rpow_sum_sum_le {α β : Type*} [Fintype β] (s : Finset α) (G : α → β → ℝ)
    (hG : ∀ a x, 0 ≤ G a x) {r : ℝ} (hr : 1 ≤ r) :
    (∑ x, (∑ a ∈ s, G a x) ^ r) ^ (1 / r) ≤ ∑ a ∈ s, (∑ x, G a x ^ r) ^ (1 / r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [Real.zero_rpow (by linarith), Finset.sum_const_zero, Real.zero_rpow (by positivity)]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (Real.Lp_add_le_of_nonneg (s := univ) (f := G a) (g := fun x => ∑ a ∈ s, G a x) hr
      (fun x _ => hG a x) (fun x _ => Finset.sum_nonneg fun b _ => hG b x)).trans ?_
    linarith

/-- **Minkowski's inequality for averages**: `(𝔼_x (𝔼_a G)^r)^{1/r} ≤ 𝔼_a (𝔼_x G^r)^{1/r}`. -/
private theorem rpow_expect_expect_le {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β]
    (G : α → β → ℝ) (hG : ∀ a x, 0 ≤ G a x) {r : ℝ} (hr : 1 ≤ r) :
    (𝔼 x, (𝔼 a, G a x) ^ r) ^ (1 / r) ≤ 𝔼 a, (𝔼 x, G a x ^ r) ^ (1 / r) := by
  have hm : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have h1 := rpow_sum_sum_le univ G hG hr
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ]
  have hr0 : 0 < r := by linarith
  -- pull the normalizations out of the powers
  have eL : (∑ x, ((∑ a, G a x) / Fintype.card α) ^ r) / Fintype.card β =
      (∑ x, (∑ a, G a x) ^ r) * ((Fintype.card α : ℝ) ^ r)⁻¹ / Fintype.card β := by
    rw [Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.div_rpow (Finset.sum_nonneg fun a _ => hG a x) hm.le, div_eq_mul_inv]
  have eR : ∀ a, ((∑ x, G a x ^ r) / Fintype.card β) ^ (1 / r) =
      (∑ x, G a x ^ r) ^ (1 / r) / (Fintype.card β : ℝ) ^ (1 / r) := fun a =>
    Real.div_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hG a x) _) hN.le _
  rw [eL]
  simp only [eR]
  rw [← Finset.sum_div, div_div]
  have hS : 0 ≤ ∑ x, (∑ a, G a x) ^ r :=
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (Finset.sum_nonneg fun a _ => hG a x) _
  rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_rpow hS (by positivity),
    Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) hN.le,
    ← Real.rpow_mul hm.le, mul_one_div_cancel hr0.ne', Real.rpow_one]
  rw [le_div_iff₀ (by positivity)]
  calc (∑ x, (∑ a, G a x) ^ r) ^ (1 / r) * ((Fintype.card α : ℝ) *
        (Fintype.card β : ℝ) ^ (1 / r))⁻¹ * (Fintype.card β ^ (1 / r) * Fintype.card α)
      = (∑ x, (∑ a, G a x) ^ r) ^ (1 / r) := by
        field_simp
    _ ≤ _ := h1

/-! ### Noise on words -/

section Words

variable {ι X : Type*} [DecidableEq ι] [Fintype X] [Nonempty X]

/-- The noise operator of the coordinate `i`: keep the letter with weight `ρ`, resample it uniformly
with weight `1 - ρ`. -/
@[expose] noncomputable def noise (ρ : ℝ) (i : ι) (φ : (ι → X) → ℝ) : (ι → X) → ℝ :=
  fun x => ρ * φ x + (1 - ρ) * 𝔼 b, φ (Function.update x i b)

/-- The composition of the noise operators of a list of coordinates. -/
@[expose] noncomputable def noiseL (ρ : ℝ) : List ι → ((ι → X) → ℝ) → (ι → X) → ℝ
  | [] => id
  | i :: l => fun φ => noise ρ i (noiseL ρ l φ)

omit [DecidableEq ι] [Nonempty X] in
theorem noise_nonneg [DecidableEq ι] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (i : ι) {φ : (ι → X) → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (x : ι → X) : 0 ≤ noise ρ i φ x := by
  unfold noise
  have := Finset.expect_nonneg (s := univ) fun b (_ : b ∈ univ) => hφ (Function.update x i b)
  nlinarith [hφ x]

omit [Nonempty X] in
theorem noiseL_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ (l : List ι) {φ : (ι → X) → ℝ}, (∀ x, 0 ≤ φ x) → ∀ x, 0 ≤ noiseL ρ l φ x
  | [], _, hφ, x => hφ x
  | i :: l, _, hφ, x => noise_nonneg hρ0 hρ1 i (noiseL_nonneg hρ0 hρ1 l hφ) x

omit [Nonempty X] in
/-- The noise of other coordinates commutes with fixing the coordinate `j`. -/
private theorem noiseL_update {ρ : ℝ} (j : ι) (a : X) :
    ∀ (l : List ι), j ∉ l → ∀ φ : (ι → X) → ℝ,
      (fun x => noiseL ρ l φ (Function.update x j a)) =
        noiseL ρ l (fun y => φ (Function.update y j a))
  | [], _, φ => rfl
  | i :: l, hj, φ => by
    have hij : i ≠ j := fun h => hj (h ▸ List.mem_cons_self)
    have hl : j ∉ l := fun h => hj (List.mem_cons_of_mem _ h)
    funext x
    change noise ρ i (noiseL ρ l φ) (Function.update x j a) =
      noise ρ i (noiseL ρ l fun y => φ (Function.update y j a)) x
    rw [← noiseL_update j a l hl φ]
    unfold noise
    congr 2
    refine Finset.expect_congr rfl fun b _ => ?_
    beta_reduce
    rw [Function.update_comm hij]

/-- **Hypercontractivity of the noise on words** [OpenAI2026HamiltonianPermanent, proof of
Lemma 6.3]: under the one-coordinate condition on `ρ` and `η`, for a list of distinct coordinates
`l` and a nonnegative function `φ` of the coordinates in `l`,
`𝔼 (T_l φ)^{2+η} ≤ (𝔼 φ²)^{(2+η)/2}`. The bound does not depend on the number of coordinates. -/
theorem expect_noiseL_rpow_le [Fintype ι] {ρ η : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hη : ρ ^ 2 * (1 + η * (2 + ρ * ((Fintype.card X : ℝ) - 1))) ≤ 1 + η / 2) :
    ∀ (l : List ι), l.Nodup → ∀ φ : (ι → X) → ℝ, (∀ x, 0 ≤ φ x) →
      (∀ x y, (∀ j ∈ l, x j = y j) → φ x = φ y) →
      𝔼 x, noiseL ρ l φ x ^ (2 + η) ≤ (𝔼 x, φ x ^ 2) ^ ((2 + η) / 2) := by
  have hq : (0 : ℝ) < 2 + η := by linarith
  have hr : (1 : ℝ) ≤ (2 + η) / 2 := by linarith
  have hr0 : (0 : ℝ) < (2 + η) / 2 := by linarith
  -- squares to the power `(2 + η) / 2`
  have hsq : ∀ y : ℝ, 0 ≤ y → (y ^ 2) ^ ((2 + η) / 2) = y ^ (2 + η) := fun y hy => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; congr 1; push_cast; ring
  intro l
  induction l with
  | nil =>
    intro _ φ hφ hdep
    obtain ⟨x₀⟩ : Nonempty (ι → X) := inferInstance
    have hc : ∀ x, φ x = φ x₀ := fun x => hdep x x₀ fun j hj => by simp at hj
    simp only [noiseL, id, hc, Finset.expect_const univ_nonempty]
    rw [hsq _ (hφ x₀)]
  | cons i l ih =>
    intro hnd φ hφ hdep
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have hl : l.Nodup := (List.nodup_cons.1 hnd).2
    set h := noiseL ρ l φ
    have hh : ∀ x, 0 ≤ h x := noiseL_nonneg hρ0 hρ1 l hφ
    set φa : X → (ι → X) → ℝ := fun a y => φ (Function.update y i a)
    have hφa : ∀ a x, h (Function.update x i a) = noiseL ρ l (φa a) x := fun a x =>
      congrFun (noiseL_update i a l hi φ) x
    -- one coordinate at each background
    have h1 : ∀ x, 𝔼 a, noise ρ i h (Function.update x i a) ^ (2 + η) ≤
        (𝔼 a, h (Function.update x i a) ^ 2) ^ ((2 + η) / 2) := fun x => by
      have := expect_noise_rpow_le hρ0 hρ1 hη0 hη1 hη (fun a => h (Function.update x i a))
        fun a => hh _
      refine le_trans (le_of_eq ?_) this
      refine Finset.expect_congr rfl fun a _ => ?_
      simp only [noise, Function.update_idem]
    -- Minkowski over the letter at `i`
    set G : X → (ι → X) → ℝ := fun a x => noiseL ρ l (φa a) x ^ 2
    have hG : ∀ a x, 0 ≤ G a x := fun a x => sq_nonneg _
    have hmink := rpow_expect_expect_le G hG hr
    -- the induction hypothesis for each letter
    have hIH : ∀ a, (𝔼 x, G a x ^ ((2 + η) / 2)) ^ (1 / ((2 + η) / 2)) ≤ 𝔼 x, φa a x ^ 2 := by
      intro a
      have hdepa : ∀ x y, (∀ j ∈ l, x j = y j) → φa a x = φa a y := fun x y hxy =>
        hdep _ _ fun j hj => by
          rcases List.mem_cons.1 hj with rfl | hj
          · simp
          · by_cases hji : j = i
            · subst hji; simp
            · simp [Function.update_of_ne hji, hxy j hj]
      have hφa0 : ∀ x, 0 ≤ φa a x := fun x => hφ _
      have := ih hl (φa a) hφa0 hdepa
      have e : 𝔼 x, G a x ^ ((2 + η) / 2) = 𝔼 x, noiseL ρ l (φa a) x ^ (2 + η) :=
        Finset.expect_congr rfl fun x _ => hsq _ (noiseL_nonneg hρ0 hρ1 l hφa0 x)
      rw [e]
      have hE0 : 0 ≤ 𝔼 x, φa a x ^ 2 := Finset.expect_nonneg fun x _ => sq_nonneg _
      calc (𝔼 x, noiseL ρ l (φa a) x ^ (2 + η)) ^ (1 / ((2 + η) / 2))
          ≤ ((𝔼 x, φa a x ^ 2) ^ ((2 + η) / 2)) ^ (1 / ((2 + η) / 2)) :=
            Real.rpow_le_rpow (Finset.expect_nonneg fun x _ =>
              Real.rpow_nonneg (noiseL_nonneg hρ0 hρ1 l hφa0 x) _) this (by positivity)
        _ = 𝔼 x, φa a x ^ 2 := by
            rw [← Real.rpow_mul hE0, mul_one_div_cancel hr0.ne', Real.rpow_one]
    have hsum : 𝔼 a, 𝔼 x, φa a x ^ 2 = 𝔼 x, φ x ^ 2 := by
      rw [Finset.expect_comm]
      exact Fintype.expect_expect_update (fun x => φ x ^ 2) i
    -- assemble
    have hA0 : 0 ≤ 𝔼 x, (𝔼 a, G a x) ^ ((2 + η) / 2) :=
      Finset.expect_nonneg fun x _ => Real.rpow_nonneg (Finset.expect_nonneg fun a _ => hG a x) _
    have hB : (𝔼 x, (𝔼 a, G a x) ^ ((2 + η) / 2)) ^ (1 / ((2 + η) / 2)) ≤ 𝔼 x, φ x ^ 2 :=
      hmink.trans ((Finset.expect_le_expect fun a _ => hIH a).trans (le_of_eq hsum))
    have hC : 𝔼 x, (𝔼 a, G a x) ^ ((2 + η) / 2) ≤ (𝔼 x, φ x ^ 2) ^ ((2 + η) / 2) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hB hr0.le
      rwa [← Real.rpow_mul hA0, one_div_mul_cancel hr0.ne', Real.rpow_one] at this
    calc 𝔼 x, noiseL ρ (i :: l) φ x ^ (2 + η)
        = 𝔼 x, 𝔼 a, noise ρ i h (Function.update x i a) ^ (2 + η) :=
          (Fintype.expect_expect_update (fun x => noise ρ i h x ^ (2 + η)) i).symm
      _ ≤ 𝔼 x, (𝔼 a, h (Function.update x i a) ^ 2) ^ ((2 + η) / 2) :=
          Finset.expect_le_expect fun x _ => h1 x
      _ = 𝔼 x, (𝔼 a, G a x) ^ ((2 + η) / 2) := by
          refine Finset.expect_congr rfl fun x _ => ?_
          simp only [G, hφa]
      _ ≤ _ := hC

end Words

end Cslib.Probability
