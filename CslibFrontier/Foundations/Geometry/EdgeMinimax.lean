/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import CslibFrontier.Foundations.Geometry.NegativeOrthant

/-!
# Edge weights from a bounded demand

The convex minimax step in the proof of [OpenAI2026HamiltonianPermanent, Lemma 7.3]. Let `K` be a
convex cone of pairs `(y, d)` of nonnegative edge loads `y : E → ℝ` and a demand `d`, such that
loads at most one on every edge force demand at most `B`. Then some probability weighting `w`
of the edges bounds every demand by `B` times the weighted load
(`Cslib.Geometry.exists_edgeWeights`). The proof separates the vectors `e ↦ B * y e - d` from the
open negative orthant.

## Main results

* `Cslib.Geometry.exists_edgeWeights` treats a convex cone of loads and demands.
* `Cslib.Geometry.exists_placement_weights` applies the argument to squared distance tables.
  Closure under positive rescaling and Euclidean products suffices for this step.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Lemma 7.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.Geometry

variable {E : Type*} [Fintype E]

/-- **Edge weights from a bounded demand** [OpenAI2026HamiltonianPermanent, proof of Lemma 7.3]:
for a convex cone `K` of nonnegative edge loads with demands, in which loads at most one on every
edge force demand at most `B`, some probability weighting of the edges bounds every demand by
`B` times the weighted load. -/
theorem exists_edgeWeights [Nonempty E] (K : Set ((E → ℝ) × ℝ)) (hconv : Convex ℝ K)
    (hcone : ∀ p ∈ K, ∀ c : ℝ, 0 < c → c • p ∈ K) (hnonneg : ∀ p ∈ K, ∀ e, 0 ≤ p.1 e)
    {B : ℝ} (hbound : ∀ p ∈ K, (∀ e, p.1 e ≤ 1) → p.2 ≤ B) :
    ∃ w : E → ℝ, (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ ∀ p ∈ K, p.2 ≤ B * ∑ e, w e * p.1 e := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨fun _ => 1 / Fintype.card E, fun _ => by positivity,
      by simp [Fintype.card_ne_zero], by simp⟩
  let L : ((E → ℝ) × ℝ) →ₗ[ℝ] (E → ℝ) :=
    B • LinearMap.fst ℝ (E → ℝ) ℝ - LinearMap.pi (fun _ => LinearMap.snd ℝ (E → ℝ) ℝ)
  have hL (p : (E → ℝ) × ℝ) (e : E) : L p e = B * p.1 e - p.2 := rfl
  have hdisj : Disjoint (negOrthant E) (L '' K) := by
    rw [Set.disjoint_left]
    rintro _ hO ⟨p, hp, rfl⟩
    let M := univ.sup' univ_nonempty p.1
    obtain ⟨e, _, he⟩ := exists_mem_eq_sup' univ_nonempty p.1
    have hM : M = p.1 e := he
    have hM₀ : 0 ≤ M := hM.symm ▸ hnonneg p hp e
    have hgap : M * B < p.2 := by
      rw [hM, mul_comm]
      exact sub_neg.mp (mem_negOrthant.mp hO e)
    obtain ⟨s, hMs, hsd⟩ : ∃ s : ℝ, M < s ∧ s * B < p.2 := by
      rcases lt_or_ge 0 B with hB | hB
      · obtain ⟨s, hs, h⟩ := exists_between ((lt_div_iff₀ hB).mpr hgap)
        exact ⟨s, hs, (lt_div_iff₀ hB).mp h⟩
      · exact ⟨M + 1, by linarith, by linarith⟩
    have hs : 0 < s := hM₀.trans_lt hMs
    have hscaled := hbound _ (hcone p hp _ (inv_pos.mpr hs)) fun e => by
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hs, mul_one]
      exact (le_sup' p.1 (mem_univ e)).trans hMs.le
    simp only [Prod.smul_snd, smul_eq_mul, inv_mul_le_iff₀ hs] at hscaled
    exact hsd.not_ge hscaled
  obtain ⟨w, hw, ⟨e, he⟩, hge⟩ :=
    exists_weights_of_disjoint_negOrthant (hconv.linear_image L) hdisj ⟨L p₀, p₀, hp₀, rfl⟩
  have hsum : 0 < ∑ e, w e := he.trans_le (single_le_sum (fun i _ => hw i) (mem_univ e))
  refine ⟨fun e => w e / ∑ e, w e, fun e => div_nonneg (hw e) hsum.le, ?_, fun p hp => ?_⟩
  · rw [← sum_div, div_self hsum.ne']
  have h := hge _ ⟨p, hp, rfl⟩
  simp_rw [hL, mul_sub, sum_sub_distrib, ← sum_mul, mul_left_comm _ B, ← mul_sum] at h
  simp_rw [div_mul_eq_mul_div, ← sum_div, mul_div_assoc', le_div_iff₀ hsum]
  linarith

variable {ι W : Type*} {X : ι → Type*} [∀ i, Dist (X i)]

/-- Squared distance tables of placements in the given family. -/
private def placements (X : ι → Type*) [∀ i, Dist (X i)] :
    Set (W → W → ℝ) :=
  {t | ∃ (i : ι) (z : W → X i), (fun u v => dist (z u) (z v) ^ 2) = t}

private theorem placements_smul
    (hscale : ∀ i (r : ℝ), 0 < r → ∃ j, ∃ f : X i → X j, ∀ a b, dist (f a) (f b) = r * dist a b)
    {t : W → W → ℝ} (ht : t ∈ placements X) {r : ℝ} (hr : 0 < r) :
    r • t ∈ placements X := by
  obtain ⟨i, z, rfl⟩ := ht
  obtain ⟨j, f, hf⟩ := hscale i (√r) (Real.sqrt_pos.mpr hr)
  refine ⟨j, f ∘ z, funext fun u => funext fun v => ?_⟩
  simp only [Function.comp_apply, hf, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hr.le]

/-- For a family closed under positive scalings and Euclidean products, a uniform bound on
linear demand under edge constraints gives an average bound on every placement in the family.

This is the minimax step in the proof of [OpenAI2026HamiltonianPermanent, Lemma 7.3].
The demand is evaluated on the table of squared distances. -/
theorem exists_placement_weights [Nonempty E]
    (hscale : ∀ i (r : ℝ), 0 < r → ∃ j, ∃ f : X i → X j, ∀ a b, dist (f a) (f b) = r * dist a b)
    (hprod : ∀ i j, ∃ k, ∃ f : X i × X j → X k,
      ∀ p q, dist (f p) (f q) ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2)
    (src dst : E → W) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    (D : (W → W → ℝ) →ₗ[ℝ] ℝ) {B : ℝ}
    (hbound : ∀ (i : ι) (z : W → X i), (∀ e, dist (z (src e)) (z (dst e)) ^ 2 ≤ c e) →
      D (fun u v => dist (z u) (z v) ^ 2) ≤ B) :
    ∃ w : E → ℝ, (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ ∀ (i : ι) (z : W → X i),
      D (fun u v => dist (z u) (z v) ^ 2) ≤
        B * ∑ e, w e * (dist (z (src e)) (z (dst e)) ^ 2 / c e) := by
  let load : (W → W → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun t e => t (src e) (dst e) / c e
      map_add' := fun _ _ => funext fun _ => add_div _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_div_assoc _ _ _ }
  have hconv : Convex ℝ (placements (W := W) X) := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · simpa [show b = 1 by linarith] using hy
    rcases hb.eq_or_lt with rfl | hb
    · simpa [show a = 1 by linarith] using hx
    obtain ⟨i, u, hu⟩ := placements_smul hscale hx ha
    obtain ⟨j, v, hv⟩ := placements_smul hscale hy hb
    obtain ⟨k, f, hf⟩ := hprod i j
    rw [← hu, ← hv]
    exact ⟨k, fun p => f (u p, v p), funext fun p => funext fun q => hf _ _⟩
  have hcone : ∀ p ∈ (load.prod D) '' placements X, ∀ r : ℝ, 0 < r →
      r • p ∈ (load.prod D) '' placements X := by
    rintro _ ⟨t, ht, rfl⟩ r hr
    exact ⟨_, placements_smul hscale ht hr, map_smul _ _ _⟩
  have hpos : ∀ p ∈ (load.prod D) '' placements X, ∀ e, 0 ≤ p.1 e := by
    rintro _ ⟨_, ⟨i, z, rfl⟩, rfl⟩ e
    exact div_nonneg (sq_nonneg _) (hc e).le
  have hb : ∀ p ∈ (load.prod D) '' placements X, (∀ e, p.1 e ≤ 1) → p.2 ≤ B := by
    rintro _ ⟨_, ⟨i, z, rfl⟩, rfl⟩ h
    exact hbound i z fun e => (div_le_one (hc e)).mp (h e)
  obtain ⟨w, hw, hsum, h⟩ := exists_edgeWeights _ (hconv.linear_image _) hcone hpos hb
  exact ⟨w, hw, hsum, fun i z => h _ ⟨_, ⟨i, z, rfl⟩, rfl⟩⟩

end Cslib.Geometry
