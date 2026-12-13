/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.PMF.ExactCoupling
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.ProductConditioning
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Linarith

/-!
# Marton–Talagrand weighted $T_1$ transportation-information inequalities

For a probability distribution `P` on a finite product space `∀ i : ι, α i` and an independent
product reference distribution `PMF.pi p`, Raz's conditioning lemma
(`Cslib.Probability.PMF.sum_sq_dist_map_le`) bounds the sum of squared statistical distances of the
one-coordinate marginals of `P` from the factors `p i` by half the Kullback–Leibler divergence
`D(P ‖ pi p)` in nats. However, coupling each coordinate marginal separately does not produce a
joint coupling of the correlated tuple `P` with `pi p`.

**Marton's sequential coupling** [Marton1986, Marton1996, Talagrand1995] lifts
marginal Pinsker bounds to a **single universal joint coupling**
`ω : PMF ((∀ i, α i) × (∀ i, α i))` of `P` and `pi p` (independent of any coordinate weights)
whose coordinatewise disagreement probabilities satisfy
`∑ i, Pr_ω[u i ≠ v i]² ≤ D(P ‖ pi p) / 2` (`exists_isCoupling_sum_sq_disagree_le_half_kl`).

Applying Cauchy–Schwarz against any nonnegative coordinate weight vector `w : ι → ℝ` yields the
**weighted Marton–Talagrand $T_1$ transportation-information inequality**
(`sq_weightedWasserstein1_pi_le`, `weightedWasserstein1_pi_le`):
`W_{1, w}(P, pi p) ≤ √((∑ i, w i ^ 2) * D(P ‖ pi p) / 2)`.
Gluing two couplings across `pi p` (`exists_isCoupling_trans`, `weightedWasserstein1_triangle`) and
conditioning `pi p` on two events `A` and `B` immediately recovers Talagrand's two-event weighted
Hamming concentration inequality (`mul_toOuterMeasure_le_exp_neg_sq_div`).

## Main definitions

* `Cslib.Probability.PMF.klSum`: finite-sum Kullback–Leibler divergence `∑ a, P a * ln (P a / Q a)`
  in nats.
* `Cslib.Probability.PMF.weightedHammingDist`: coordinate-weighted Hamming distance on `∀ i, α i`.
* `Cslib.Probability.PMF.expectedWeightedHamming`: expected weighted Hamming cost of a coupling.
* `Cslib.Probability.PMF.weightedWasserstein1`: weighted $L^1$-Wasserstein (Kantorovich–Rubinstein)
  transportation distance `W_{1, w}(P, Q)`.

## Main results

* `Cslib.Probability.PMF.klSum_pair_bind_eq`: chain rule for Kullback–Leibler divergence against a
  two-stage distribution `q₁.bind fun a => (K a).map (a, ·)`.
* `Cslib.Probability.PMF.abs_expect_sub_le_weightedWasserstein1`: Kantorovich–Rubinstein
  1-Lipschitz duality lower bound for `weightedWasserstein1`.
* `Cslib.Probability.PMF.exists_isCoupling_trans`,
  `Cslib.Probability.PMF.weightedWasserstein1_triangle`: coupling composition and triangle
  inequality for `weightedWasserstein1`.
* `Cslib.Probability.PMF.exists_isCoupling_sum_sq_disagree_le_half_kl`: Marton's universal
  sequential coupling theorem on finite product spaces.
* `Cslib.Probability.PMF.sq_weightedWasserstein1_pi_le`,
  `Cslib.Probability.PMF.weightedWasserstein1_pi_le`,
  `Cslib.Probability.PMF.weightedWasserstein1_pi_le_klDiv`: weighted Marton–Talagrand $T_1$
  transportation-information inequalities.
* `Cslib.Probability.PMF.exists_coord_disagree_lt_of_klSum_lt`: Markov threshold good-coordinate
  extraction under the universal Marton coupling.
* `Cslib.Probability.PMF.mul_toOuterMeasure_le_exp_neg_sq_div`: Talagrand's symmetric two-event
  weighted Hamming concentration bound `Pr[A] · Pr[B] ≤ exp (-d² / ∑ i, w i²)`.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
* [M. Ledoux and M. Talagrand, *Probability in Banach Spaces*][LedouxTalagrand1991]
* [K. Marton, *A Simple Proof of the Blowing-Up Lemma*, 1986][Marton1986]
* [K. Marton, *Bounding $\bar{d}$-Distance by Informational Divergence: A Method to Prove Measure
  Concentration*, 1996][Marton1996]
* [M. Talagrand, *Concentration of Measure and Isoperimetric Inequalities in Product Spaces*,
  1995][Talagrand1995]
-/

public section

namespace Cslib.Probability.PMF

open Finset MeasureTheory InformationTheory
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Section 1: Finite-sum KL chain rule and convexity helpers -/

/-- Finite-sum Kullback–Leibler divergence `∑ a, P a * ln (P a / Q a)` in nats. When
`P.support ⊆ Q.support`, this equals `(klDiv P.toMeasure Q.toMeasure).toReal` by
`toReal_klDiv_toMeasure`. -/
@[expose] noncomputable def klSum {α : Type*} [Fintype α] (P Q : PMF α) : ℝ :=
  ∑ a, (P a).toReal * Real.log ((P a).toReal / (Q a).toReal)

theorem klSum_nonneg {α : Type*} [Fintype α] {P Q : PMF α} (h : P.support ⊆ Q.support) :
    0 ≤ klSum P Q :=
  sum_mul_log_div_nonneg h

@[simp] theorem klSum_self {α : Type*} [Fintype α] (P : PMF α) : klSum P P = 0 :=
  (sum_mul_log_div_eq_zero_iff Set.Subset.rfl).mpr rfl

theorem klSum_filter_eq {α : Type*} [Fintype α] (p : PMF α) (event : Set α)
    (hevent : ∃ a ∈ event, a ∈ p.support) :
    klSum (p.filter event hevent) p = Real.log (1 / (p.toOuterMeasure event).toReal) :=
  sum_mul_log_div_filter p event hevent

theorem two_mul_dist_sq_le_klSum {α : Type*} [Fintype α] {P Q : PMF α}
    (h : P.support ⊆ Q.support) :
    2 * dist P Q ^ 2 ≤ klSum P Q :=
  two_mul_dist_sq_le_sum_mul_log_div h

/-- Jensen's inequality `E[f]² ≤ E[f²]` for any real-valued score under a finite `PMF`, proved via
Cauchy–Schwarz on `√(P a)` and `√(P a) * f a`. -/
theorem sq_sum_toReal_mul_le {α : Type*} [Fintype α] (P : PMF α) (f : α → ℝ) :
    (∑ a, (P a).toReal * f a) ^ 2 ≤ ∑ a, (P a).toReal * f a ^ 2 := by
  have hrew : ∀ a, (P a).toReal * f a =
      Real.sqrt (P a).toReal * (Real.sqrt (P a).toReal * f a) := fun a => by
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun a => Real.sqrt (P a).toReal) (fun a => Real.sqrt (P a).toReal * f a)
  simp only [← hrew, Real.sq_sqrt ENNReal.toReal_nonneg, mul_pow, sum_toReal, one_mul] at hcs
  exact hcs

/-- Coordinate-summed Jensen inequality `∑ i, (E[f · i])² ≤ E[∑ i, f · i²]` under a finite `PMF`. -/
theorem sum_sq_sum_toReal_mul_le {α ι : Type*} [Fintype α] [Fintype ι] (P : PMF α)
    (f : α → ι → ℝ) :
    ∑ i, (∑ a, (P a).toReal * f a i) ^ 2 ≤ ∑ a, (P a).toReal * ∑ i, f a i ^ 2 := by
  calc ∑ i, (∑ a, (P a).toReal * f a i) ^ 2
      ≤ ∑ i, ∑ a, (P a).toReal * f a i ^ 2 :=
        Finset.sum_le_sum fun i _ => sq_sum_toReal_mul_le P (fun a => f a i)
    _ = ∑ a, (P a).toReal * ∑ i, f a i ^ 2 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]

/-- Relabeling both distributions along an equivalence preserves `klSum`. -/
theorem klSum_map_equiv {α β : Type*} [Fintype α] [Fintype β] (P Q : PMF α) (e : α ≃ β) :
    klSum (P.map e) (Q.map e) = klSum P Q := by
  unfold klSum
  simp only [map_equiv_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- Pointwise logarithm split for a joint distribution against a two-stage reference law. -/
private theorem klTerm_pair_bind {α β : Type*}
    (J : PMF (α × β)) (q₁ : PMF α) (K : α → PMF β)
    (h : J.support ⊆ (q₁.bind fun a => (K a).map (a, ·)).support) (ab : α × β) :
    (J ab).toReal * Real.log ((J ab).toReal /
        ((q₁.bind fun a => (K a).map (a, ·)) ab).toReal) =
      (J ab).toReal * Real.log (((J.map Prod.fst) ab.1).toReal / (q₁ ab.1).toReal) +
        ((J.map Prod.fst) ab.1).toReal * ((conditionalSnd J ab.1) ab.2).toReal *
          Real.log (((conditionalSnd J ab.1) ab.2).toReal / (K ab.1 ab.2).toReal) := by
  have hprod : ((J.map Prod.fst) ab.1).toReal * ((conditionalSnd J ab.1) ab.2).toReal =
      (J ab).toReal := by
    rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
  by_cases hJ : J ab = 0
  · rw [hprod, hJ, ENNReal.toReal_zero, zero_mul, zero_mul, zero_add, zero_mul]
  have hmem : ab ∈ (q₁.bind fun a => (K a).map (a, ·)).support :=
    h ((PMF.mem_support_iff J ab).mpr hJ)
  rw [PMF.mem_support_iff, bind_map_prodMk_apply, mul_ne_zero_iff] at hmem
  have hJr : (J ab).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hJ, PMF.apply_ne_top _ _⟩
  have hm0 : ((J.map Prod.fst) ab.1).toReal ≠ 0 := fun hz => by
    rw [hz, zero_mul] at hprod
    exact hJr hprod.symm
  have hc0 : ((conditionalSnd J ab.1) ab.2).toReal ≠ 0 := fun hz => by
    rw [hz, mul_zero] at hprod
    exact hJr hprod.symm
  have hq0 : (q₁ ab.1).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hmem.1, PMF.apply_ne_top _ _⟩
  have hK0 : (K ab.1 ab.2).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hmem.2, PMF.apply_ne_top _ _⟩
  rw [bind_map_prodMk_apply, ENNReal.toReal_mul, hprod, ← hprod,
    mul_div_mul_comm, Real.log_mul (div_ne_zero hm0 hq0) (div_ne_zero hc0 hK0), mul_add]

/-- **Chain rule for Kullback–Leibler divergence** against a two-stage reference distribution
`q₁.bind fun a => (K a).map (a, ·)`: total divergence splits into first-marginal divergence plus
expected conditional second-stage divergence. -/
theorem klSum_pair_bind_eq {α β : Type*} [Fintype α] [Fintype β]
    (J : PMF (α × β)) (q₁ : PMF α) (K : α → PMF β)
    (h : J.support ⊆ (q₁.bind fun a => (K a).map (a, ·)).support) :
    klSum J (q₁.bind fun a => (K a).map (a, ·)) =
      klSum (J.map Prod.fst) q₁ +
        ∑ a, ((J.map Prod.fst) a).toReal * klSum (conditionalSnd J a) (K a) := by
  unfold klSum
  simp_rw [klTerm_pair_bind J q₁ K h]
  rw [Finset.sum_add_distrib]
  congr 1
  · exact (sum_map_mul J Prod.fst fun a =>
      Real.log (((J.map Prod.fst) a).toReal / (q₁ a).toReal)).symm
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]

/-- Support projection for the first marginal and supported conditional slices of a two-stage
reference distribution. -/
theorem support_fst_and_conditionalSnd_of_pair_bind {α β : Type*}
    {J : PMF (α × β)} {q : PMF α} {K : α → PMF β}
    (h : J.support ⊆ (q.bind fun a => (K a).map (a, ·)).support) :
    (J.map Prod.fst).support ⊆ q.support ∧
      ∀ a ∈ (J.map Prod.fst).support, (conditionalSnd J a).support ⊆ (K a).support := by
  refine ⟨fun a ha => ?_, fun a ha b hb => ?_⟩
  · obtain ⟨ab, hab, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    have hmem := h hab
    rw [PMF.mem_support_iff, bind_map_prodMk_apply, mul_ne_zero_iff] at hmem
    exact (PMF.mem_support_iff _ _).mpr hmem.1
  · have hab := (mem_support_conditionalSnd_iff J a ha b).mp hb
    have hmem := h hab
    rw [PMF.mem_support_iff, bind_map_prodMk_apply, mul_ne_zero_iff] at hmem
    exact (PMF.mem_support_iff _ _).mpr hmem.2

/-! ### Section 2: Weighted Hamming metric, couplings, and Wasserstein-1 distance -/

section MetricAndCoupling

variable {ι : Type*} [Fintype ι] {α : ι → Type*}

open Classical in
/-- Coordinate-weighted Hamming distance `∑ i, w i · 1_{u i ≠ v i}` on `∀ i, α i`. -/
@[expose] noncomputable def weightedHammingDist (w : ι → ℝ) (u v : ∀ i, α i) : ℝ :=
  ∑ i, if u i ≠ v i then w i else 0

@[simp] theorem weightedHammingDist_self (w : ι → ℝ) (u : ∀ i, α i) :
    weightedHammingDist w u u = 0 := by
  simp [weightedHammingDist]

theorem weightedHammingDist_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (u v : ∀ i, α i) :
    0 ≤ weightedHammingDist w u v :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hw i; exact le_rfl]

theorem weightedHammingDist_comm (w : ι → ℝ) (u v : ∀ i, α i) :
    weightedHammingDist w u v = weightedHammingDist w v u := by
  classical
  unfold weightedHammingDist
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : u i ≠ v i
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · have h' : ¬v i ≠ u i := fun hv => h hv.symm
    rw [ite_eq_right h, ite_eq_right h']

theorem weightedHammingDist_triangle {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (u v z : ∀ i, α i) :
    weightedHammingDist w u z ≤ weightedHammingDist w u v + weightedHammingDist w v z := by
  classical
  unfold weightedHammingDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : 0 ≤ if u i ≠ v i then w i else 0 := by split_ifs <;> [exact hw i; exact le_rfl]
  have h2 : 0 ≤ if v i ≠ z i then w i else 0 := by split_ifs <;> [exact hw i; exact le_rfl]
  by_cases huz : u i ≠ z i
  · rw [ite_eq_left huz]
    by_cases huv : u i ≠ v i
    · rw [ite_eq_left huv]
      linarith
    · have hvz : v i ≠ z i := fun heq => huz ((not_ne_iff.mp huv).trans heq)
      rw [ite_eq_left hvz]
      linarith
  · rw [ite_eq_right huz]
    linarith

/-- Transporting a coupling along `Equiv.piCongrLeft α σ` recovers a coupling of `P` and `pi p`
from a coupling on the reindexed product space. -/
theorem isCoupling_map_piCongrLeft {κ ι : Type*} [Fintype κ] [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] (σ : κ ≃ ι) {P : PMF (∀ i, α i)} {p : ∀ i, PMF (α i)}
    {ωf : PMF ((∀ k, α (σ k)) × (∀ k, α (σ k)))}
    (hωf : IsCoupling ωf (P.map (Equiv.piCongrLeft α σ).symm) (pi fun k => p (σ k))) :
    IsCoupling (ωf.map (Prod.map (Equiv.piCongrLeft α σ) (Equiv.piCongrLeft α σ))) P (pi p) := by
  let ePi := (Equiv.piCongrLeft α σ).symm
  refine ⟨?_, ?_⟩
  · calc (ωf.map (Prod.map ePi.symm ePi.symm)).map Prod.fst
        = (P.map ePi).map ePi.symm := by
          rw [PMF.map_comp, ← hωf.1, PMF.map_comp]
          rfl
      _ = P := by rw [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]
  · calc (ωf.map (Prod.map ePi.symm ePi.symm)).map Prod.snd
        = (pi fun k => p (σ k)).map ePi.symm := by
          rw [PMF.map_comp, ← hωf.2, PMF.map_comp]
          rfl
      _ = ((pi p).map ePi).map ePi.symm := by rw [pi_map_piCongrLeft_symm p σ]
      _ = pi p := by rw [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]

/-- Marginal statistical distance at coordinate `i` is bounded by coordinate disagreement under any
coupling `ω`. -/
theorem dist_map_eval_le_disagree {κ : Type*} {β : κ → Type*} (i : κ) [Fintype (β i)]
    {P Q : PMF (∀ k, β k)} {ω : PMF ((∀ k, β k) × (∀ k, β k))} (hω : IsCoupling ω P Q) :
    dist (P.map fun u => u i) (Q.map fun v => v i) ≤
      (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal := by
  have hc : CoupledWithin (P.map fun u => u i) (Q.map fun v => v i)
      (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}) := by
    refine ⟨ω.map (Prod.map (· i) (· i)), ?_, ?_, ?_⟩
    · rw [PMF.map_comp, ← hω.1, PMF.map_comp]
      rfl
    · rw [PMF.map_comp, ← hω.2, PMF.map_comp]
      rfl
    · rw [PMF.toOuterMeasure_map_apply]
      exact le_rfl
  exact hc.dist_le (toOuterMeasure_ne_top _ _)

section FiniteProduct

variable [DecidableEq ι] [∀ i, Fintype (α i)]

/-- Expected weighted Hamming cost `E_{(u, v) ~ ω}[d_w(u, v)]` under a joint distribution `ω`. -/
@[expose] noncomputable def expectedWeightedHamming
    (w : ι → ℝ) (ω : PMF ((∀ i, α i) × (∀ i, α i))) : ℝ :=
  ∑ uv, (ω uv).toReal * weightedHammingDist w uv.1 uv.2

/-- Coordinatewise linearity of `expectedWeightedHamming`: expected weighted Hamming cost equals
`∑ i, w i * Pr_ω[u i ≠ v i]`. -/
theorem expectedWeightedHamming_eq_sum_mul_disagree
    (w : ι → ℝ) (ω : PMF ((∀ i, α i) × (∀ i, α i))) :
    expectedWeightedHamming w ω =
      ∑ i, w i * (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal := by
  classical
  unfold expectedWeightedHamming weightedHammingDist
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun uv _ => ?_
  by_cases h : uv.1 i ≠ uv.2 i <;> simp [h, mul_comm]

theorem expectedWeightedHamming_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ω : PMF ((∀ i, α i) × (∀ i, α i))) :
    0 ≤ expectedWeightedHamming w ω := by
  rw [expectedWeightedHamming_eq_sum_mul_disagree]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ENNReal.toReal_nonneg

private theorem bddBelow_range_expectedWeightedHamming
    (w : ι → ℝ) (P Q : PMF (∀ i, α i)) :
    BddBelow (Set.range fun c : {ω // IsCoupling ω P Q} => expectedWeightedHamming w c.val) := by
  refine ⟨-(∑ i, |w i|), ?_⟩
  rintro _ ⟨⟨ω, _⟩, rfl⟩
  dsimp only
  rw [expectedWeightedHamming_eq_sum_mul_disagree, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hprob : (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ≤ 1 :=
    toOuterMeasure_toReal_le_one ω _
  have h0 : 0 ≤ (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal := ENNReal.toReal_nonneg
  nlinarith [neg_abs_le (w i), le_abs_self (w i)]

/-- Weighted $L^1$-Wasserstein (Kantorovich–Rubinstein) distance `W_{1, w}(P, Q)` between two
distributions on `∀ i, α i`, defined as the infimum of `expectedWeightedHamming w ω` over all exact
couplings `ω` of `P` and `Q`. -/
noncomputable def weightedWasserstein1 (w : ι → ℝ) (P Q : PMF (∀ i, α i)) : ℝ :=
  ⨅ c : {ω : PMF ((∀ i, α i) × (∀ i, α i)) // IsCoupling ω P Q},
    expectedWeightedHamming w c.val

theorem weightedWasserstein1_le_of_isCoupling
    (w : ι → ℝ) {P Q : PMF (∀ i, α i)} {ω : PMF ((∀ i, α i) × (∀ i, α i))}
    (hω : IsCoupling ω P Q) :
    weightedWasserstein1 w P Q ≤ expectedWeightedHamming w ω :=
  ciInf_le (bddBelow_range_expectedWeightedHamming w P Q) ⟨ω, hω⟩

theorem le_weightedWasserstein1_iff {w : ι → ℝ} {P Q : PMF (∀ i, α i)} {b : ℝ} :
    b ≤ weightedWasserstein1 w P Q ↔
      ∀ ω, IsCoupling ω P Q → b ≤ expectedWeightedHamming w ω := by
  have : Nonempty {ω // IsCoupling ω P Q} := ⟨⟨indepCoupling P Q, isCoupling_indepCoupling P Q⟩⟩
  exact ⟨fun hb ω hω => hb.trans (weightedWasserstein1_le_of_isCoupling w hω),
    fun h => le_ciInf fun c => h c.val c.property⟩

theorem weightedWasserstein1_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P Q : PMF (∀ i, α i)) :
    0 ≤ weightedWasserstein1 w P Q :=
  le_weightedWasserstein1_iff.mpr fun ω _ => expectedWeightedHamming_nonneg hw ω

/-- Cauchy–Schwarz upper bound on squared weighted $L^1$-Wasserstein distance from any coupling
`ω`: `W_{1, w}(P, Q)² ≤ (∑ i, w i²) * ∑ i, Pr_ω[u i ≠ v i]²`. -/
theorem sq_weightedWasserstein1_le_of_isCoupling {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {P Q : PMF (∀ i, α i)} {ω : PMF ((∀ i, α i) × (∀ i, α i))} (hω : IsCoupling ω P Q) :
    weightedWasserstein1 w P Q ^ 2 ≤
      (∑ i, w i ^ 2) * ∑ i, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 := by
  have hsq : weightedWasserstein1 w P Q ^ 2 ≤ expectedWeightedHamming w ω ^ 2 :=
    pow_le_pow_left₀ (weightedWasserstein1_nonneg hw P Q)
      (weightedWasserstein1_le_of_isCoupling w hω) 2
  rw [expectedWeightedHamming_eq_sum_mul_disagree] at hsq
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq univ w _)

@[simp] theorem weightedWasserstein1_self {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : PMF (∀ i, α i)) :
    weightedWasserstein1 w P P = 0 := by
  refine le_antisymm ?_ (weightedWasserstein1_nonneg hw P P)
  refine (weightedWasserstein1_le_of_isCoupling w (IsCoupling.refl P)).trans_eq ?_
  unfold expectedWeightedHamming
  rw [sum_map_mul]
  simp

theorem weightedWasserstein1_comm (w : ι → ℝ) (P Q : PMF (∀ i, α i)) :
    weightedWasserstein1 w P Q = weightedWasserstein1 w Q P := by
  have hsymm (A B : PMF (∀ i, α i)) :
      weightedWasserstein1 w A B ≤ weightedWasserstein1 w B A := by
    refine le_weightedWasserstein1_iff.mpr fun ω hω => ?_
    refine (weightedWasserstein1_le_of_isCoupling w hω.symm).trans_eq ?_
    unfold expectedWeightedHamming
    rw [sum_map_mul]
    exact Finset.sum_congr rfl fun uv _ => by
      rw [Prod.fst_swap, Prod.snd_swap, weightedHammingDist_comm]
  exact le_antisymm (hsymm P Q) (hsymm Q P)

/-- **Kantorovich–Rubinstein 1-Lipschitz duality lower bound**: for every `f : (∀ i, α i) → ℝ`
that is 1-Lipschitz with respect to `weightedHammingDist w`, the expectation gap `|E_P[f] - E_Q[f]|`
is at most `weightedWasserstein1 w P Q`. -/
theorem abs_expect_sub_le_weightedWasserstein1
    (w : ι → ℝ) (P Q : PMF (∀ i, α i)) (f : (∀ i, α i) → ℝ)
    (hf : ∀ u v, |f u - f v| ≤ weightedHammingDist w u v) :
    |∑ u, (P u).toReal * f u - ∑ v, (Q v).toReal * f v| ≤ weightedWasserstein1 w P Q := by
  refine le_weightedWasserstein1_iff.mpr fun ω hω => ?_
  have hP : ∑ u, (P u).toReal * f u = ∑ uv, (ω uv).toReal * f uv.1 := by
    rw [← hω.1, sum_map_mul]
  have hQ : ∑ v, (Q v).toReal * f v = ∑ uv, (ω uv).toReal * f uv.2 := by
    rw [← hω.2, sum_map_mul]
  rw [hP, hQ, ← Finset.sum_sub_distrib]
  calc |∑ uv, ((ω uv).toReal * f uv.1 - (ω uv).toReal * f uv.2)|
      ≤ ∑ uv, |(ω uv).toReal * (f uv.1 - f uv.2)| := by
        simpa only [mul_sub] using
          Finset.abs_sum_le_sum_abs (fun uv => (ω uv).toReal * (f uv.1 - f uv.2)) univ
    _ = ∑ uv, (ω uv).toReal * |f uv.1 - f uv.2| := by
        refine Finset.sum_congr rfl fun uv _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ expectedWeightedHamming w ω :=
        Finset.sum_le_sum fun uv _ => mul_le_mul_of_nonneg_left (hf uv.1 uv.2) ENNReal.toReal_nonneg

/-- Weighted sum of marginal statistical distances is a lower bound on `weightedWasserstein1`. -/
theorem sum_mul_dist_map_eval_le_weightedWasserstein1
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (P Q : PMF (∀ i, α i)) :
    ∑ i, w i * dist (P.map fun u => u i) (Q.map fun v => v i) ≤ weightedWasserstein1 w P Q := by
  refine le_weightedWasserstein1_iff.mpr fun ω hω => ?_
  rw [expectedWeightedHamming_eq_sum_mul_disagree]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (dist_map_eval_le_disagree i hω) (hw i)

/-- **Gluing two couplings** across a common intermediate distribution `R`: draws `(u, r) ~ ω₁`
and `v ~ conditionalSnd ω₂ r`, yielding an exact coupling of `P` and `Q` whose expected weighted
Hamming cost is bounded by the sum of those of `ω₁` and `ω₂`. -/
theorem exists_isCoupling_trans {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {P R Q : PMF (∀ i, α i)} {ω₁ ω₂ : PMF ((∀ i, α i) × (∀ i, α i))}
    (h₁ : IsCoupling ω₁ P R) (h₂ : IsCoupling ω₂ R Q) :
    ∃ ω₃, IsCoupling ω₃ P Q ∧
      expectedWeightedHamming w ω₃ ≤
        expectedWeightedHamming w ω₁ + expectedWeightedHamming w ω₂ := by
  let ω₃ := ω₁.bind fun ur => (conditionalSnd ω₂ ur.2).map (ur.1, ·)
  have hfst : ω₃.map Prod.fst = P := by
    have hconst (ur : (∀ i, α i) × (∀ i, α i)) :
        ((conditionalSnd ω₂ ur.2).map (ur.1, ·)).map Prod.fst = PMF.pure ur.1 := by
      rw [PMF.map_comp]
      exact PMF.map_const _ ur.1
    calc ω₃.map Prod.fst
        = ω₁.bind fun ur => ((conditionalSnd ω₂ ur.2).map (ur.1, ·)).map Prod.fst :=
          PMF.map_bind _ _ _
      _ = ω₁.bind fun ur => PMF.pure ur.1 := congrArg ω₁.bind (funext hconst)
      _ = P := h₁.1
  have hsnd : ω₃.map Prod.snd = Q := by
    have hid (ur : (∀ i, α i) × (∀ i, α i)) :
        ((conditionalSnd ω₂ ur.2).map (ur.1, ·)).map Prod.snd = conditionalSnd ω₂ ur.2 := by
      rw [PMF.map_comp]
      exact PMF.map_id _
    have hbind : ω₃.map Prod.snd = R.bind (conditionalSnd ω₂) := by
      rw [← h₁.2, PMF.bind_map, PMF.map_bind]
      exact congrArg ω₁.bind (funext hid)
    have hrec := congrArg (PMF.map Prod.snd) (bind_conditionalSnd ω₂)
    rw [h₂.1, PMF.map_bind] at hrec
    have hid2 (r : ∀ i, α i) :
        ((conditionalSnd ω₂ r).map (r, ·)).map Prod.snd = conditionalSnd ω₂ r := by
      rw [PMF.map_comp]
      exact PMF.map_id _
    have hrec' : R.bind (conditionalSnd ω₂) = ω₂.map Prod.snd :=
      (congrArg R.bind (funext fun r => (hid2 r).symm)).trans hrec
    exact hbind.trans (hrec'.trans h₂.2)
  refine ⟨ω₃, ⟨hfst, hsnd⟩, ?_⟩
  unfold expectedWeightedHamming
  rw [sum_bind_mul]
  simp_rw [sum_map_mul]
  calc ∑ ur, (ω₁ ur).toReal * ∑ v, ((conditionalSnd ω₂ ur.2) v).toReal *
          weightedHammingDist w ur.1 v
      ≤ ∑ ur, (ω₁ ur).toReal * ∑ v, ((conditionalSnd ω₂ ur.2) v).toReal *
          (weightedHammingDist w ur.1 ur.2 + weightedHammingDist w ur.2 v) := by
        refine Finset.sum_le_sum fun ur _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (weightedHammingDist_triangle hw ur.1 ur.2 v) ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
    _ = (∑ ur, (ω₁ ur).toReal * weightedHammingDist w ur.1 ur.2) +
          ∑ r, (R r).toReal * ∑ v, ((conditionalSnd ω₂ r) v).toReal *
            weightedHammingDist w r v := by
        simp_rw [mul_add, Finset.sum_add_distrib, sum_toReal_mul_const, mul_add,
          Finset.sum_add_distrib]
        congr 1
        rw [← h₁.2, sum_map_mul]
    _ = (∑ ur, (ω₁ ur).toReal * weightedHammingDist w ur.1 ur.2) +
          ∑ rv, (ω₂ rv).toReal * weightedHammingDist w rv.1 rv.2 := by
        congr 1
        have hrec := congrArg (fun law : PMF ((∀ i, α i) × (∀ i, α i)) =>
          ∑ rv, (law rv).toReal * weightedHammingDist w rv.1 rv.2) (bind_conditionalSnd ω₂)
        rw [h₂.1, sum_bind_mul] at hrec
        simpa only [sum_map_mul] using hrec

/-- **Triangle inequality** for `weightedWasserstein1`. -/
theorem weightedWasserstein1_triangle {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P R Q : PMF (∀ i, α i)) :
    weightedWasserstein1 w P Q ≤ weightedWasserstein1 w P R + weightedWasserstein1 w R Q := by
  have h1 : ∀ ω₁, IsCoupling ω₁ P R →
      weightedWasserstein1 w P Q - expectedWeightedHamming w ω₁ ≤ weightedWasserstein1 w R Q := by
    intro ω₁ h₁
    refine le_weightedWasserstein1_iff.mpr fun ω₂ h₂ => ?_
    obtain ⟨ω₃, h₃, hle⟩ := exists_isCoupling_trans hw h₁ h₂
    linarith [weightedWasserstein1_le_of_isCoupling w h₃]
  have h2 : weightedWasserstein1 w P Q - weightedWasserstein1 w R Q ≤
      weightedWasserstein1 w P R :=
    le_weightedWasserstein1_iff.mpr fun ω₁ h₁ => by linarith [h1 ω₁ h₁]
  linarith

end FiniteProduct

end MetricAndCoupling

/-! ### Section 3: Marton's universal sequential coupling & weighted $T_1$ inequality -/

/-- Head-and-tail equivalence `(∀ i : Fin (n + 1), δ i) ≃ δ 0 × (∀ j : Fin n, δ j.succ)` whose
right inverse is definitionally `rfl`. -/
@[expose] def splitFinSucc {n : ℕ} (δ : Fin (n + 1) → Type*) :
    (∀ i, δ i) ≃ δ 0 × (∀ j : Fin n, δ j.succ) where
  toFun u := (u 0, fun j => u j.succ)
  invFun pair := Fin.cases pair.1 pair.2
  left_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv _ := rfl

/-- Product distribution `pi p` on `Fin (n + 1)` splits along `splitFinSucc` into `p 0` and
`pi (fun j => p j.succ)`. -/
theorem pi_map_splitFinSucc {n : ℕ} {δ : Fin (n + 1) → Type*} [∀ i, Finite (δ i)]
    (p : ∀ i, PMF (δ i)) :
    (pi p).map (splitFinSucc δ) =
      (p 0).bind fun a₀ => (pi fun j : Fin n => p j.succ).map (a₀, ·) := by
  ext ⟨a₀, t⟩
  rw [map_equiv_apply, bind_map_prodMk_apply, pi_apply, pi_apply, Fin.prod_univ_succ]
  rfl

/-- Combining a head coupling `ω₀` and a first-coordinate-indexed family of tail couplings `ωt`
produces a joint coupling on `Fin (n + 1)` whenever each `ωt a₀` has second marginal `Qt`. -/
@[expose] noncomputable def seqCouplingFinSucc {n : ℕ} {δ : Fin (n + 1) → Type*}
    (ω₀ : PMF (δ 0 × δ 0))
    (ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))) :
    PMF ((∀ i, δ i) × (∀ i, δ i)) :=
  (ω₀.bind fun ab₀ => (ωt ab₀.1).map fun uvt => ((ab₀.1, uvt.1), (ab₀.2, uvt.2))).map
    (Prod.map (splitFinSucc δ).symm (splitFinSucc δ).symm)

/-- Marginal coupling preservation for `seqCouplingFinSucc`. -/
theorem isCoupling_seqCouplingFinSucc {n : ℕ} {δ : Fin (n + 1) → Type*}
    [∀ i, Finite (δ i)] {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)}
    {ω₀ : PMF (δ 0 × δ 0)}
    {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ)) :
    IsCoupling (seqCouplingFinSucc ω₀ ωt) P (pi p) := by
  set P' := P.map (splitFinSucc δ)
  have hfst_inner :
      (ω₀.bind fun ab₀ => (ωt ab₀.1).map fun uvt => ((ab₀.1, uvt.1), (ab₀.2, uvt.2))).map
        Prod.fst = P' := by
    have hstep (ab₀ : δ 0 × δ 0) :
        ((ωt ab₀.1).map fun uvt => ((ab₀.1, uvt.1), (ab₀.2, uvt.2))).map Prod.fst =
          (conditionalSnd P' ab₀.1).map (ab₀.1, ·) := by
      rw [← (hωt ab₀.1).1, PMF.map_comp, PMF.map_comp]
      rfl
    calc _ = ω₀.bind fun ab₀ => (conditionalSnd P' ab₀.1).map (ab₀.1, ·) := by
            rw [PMF.map_bind]
            exact congrArg ω₀.bind (funext hstep)
      _ = (ω₀.map Prod.fst).bind fun a₀ => (conditionalSnd P' a₀).map (a₀, ·) :=
            (PMF.bind_map ω₀ Prod.fst (fun a₀ => (conditionalSnd P' a₀).map (a₀, ·))).symm
      _ = P' := by rw [hω₀.1, bind_conditionalSnd]
  have hsnd_inner :
      (ω₀.bind fun ab₀ => (ωt ab₀.1).map fun uvt => ((ab₀.1, uvt.1), (ab₀.2, uvt.2))).map
        Prod.snd = (pi p).map (splitFinSucc δ) := by
    have hstep (ab₀ : δ 0 × δ 0) :
        ((ωt ab₀.1).map fun uvt => ((ab₀.1, uvt.1), (ab₀.2, uvt.2))).map Prod.snd =
          (pi fun j : Fin n => p j.succ).map (ab₀.2, ·) := by
      rw [← (hωt ab₀.1).2, PMF.map_comp, PMF.map_comp]
      rfl
    calc _ = ω₀.bind fun ab₀ => (pi fun j : Fin n => p j.succ).map (ab₀.2, ·) := by
            rw [PMF.map_bind]
            exact congrArg ω₀.bind (funext hstep)
      _ = (ω₀.map Prod.snd).bind fun b₀ => (pi fun j : Fin n => p j.succ).map (b₀, ·) :=
            (PMF.bind_map ω₀ Prod.snd (fun b₀ => (pi fun j : Fin n => p j.succ).map (b₀, ·))).symm
      _ = (pi p).map (splitFinSucc δ) := by rw [hω₀.2, pi_map_splitFinSucc]
  refine ⟨?_, ?_⟩
  · calc (seqCouplingFinSucc ω₀ ωt).map Prod.fst
        = P'.map (splitFinSucc δ).symm := by
            rw [seqCouplingFinSucc, PMF.map_comp, ← hfst_inner, PMF.map_comp]
            rfl
      _ = P := by
            dsimp only [P']
            rw [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]
  · calc (seqCouplingFinSucc ω₀ ωt).map Prod.snd
        = ((pi p).map (splitFinSucc δ)).map (splitFinSucc δ).symm := by
            rw [seqCouplingFinSucc, PMF.map_comp, ← hsnd_inner, PMF.map_comp]
            rfl
      _ = pi p := by rw [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]

/-- Head-coordinate disagreement probability of `seqCouplingFinSucc`. -/
theorem disagree_zero_seqCouplingFinSucc {n : ℕ} {δ : Fin (n + 1) → Type*}
    [∀ i, Finite (δ i)] (ω₀ : PMF (δ 0 × δ 0))
    (ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))) :
    ((seqCouplingFinSucc ω₀ ωt).toOuterMeasure {uv | uv.1 0 ≠ uv.2 0}).toReal =
      (ω₀.toOuterMeasure {ab₀ | ab₀.1 ≠ ab₀.2}).toReal := by
  classical
  let (i : Fin (n + 1)) := Fintype.ofFinite (δ i)
  rw [seqCouplingFinSucc, PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_ite,
    sum_bind_mul]
  simp_rw [sum_map_mul]
  have h0 (p : δ 0 × (∀ j : Fin n, δ j.succ)) : (splitFinSucc δ).symm p 0 = p.1 := rfl
  have hterm (ab₀ : δ 0 × δ 0) :
      (∑ uvt, ((ωt ab₀.1) uvt).toReal *
          if (((ab₀.1, uvt.1), (ab₀.2, uvt.2)) ∈
            Prod.map (splitFinSucc δ).symm (splitFinSucc δ).symm ⁻¹'
              {uv : (∀ i, δ i) × (∀ i, δ i) | uv.1 0 ≠ uv.2 0}) then (1 : ℝ) else 0) =
        if ab₀.1 ≠ ab₀.2 then 1 else 0 := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd, h0,
      sum_toReal_mul_const]
  simp_rw [hterm]
  exact (toOuterMeasure_toReal_eq_sum_ite ω₀ {ab₀ | ab₀.1 ≠ ab₀.2}).symm

/-- Tail-coordinate disagreement probability of `seqCouplingFinSucc`. -/
theorem disagree_succ_seqCouplingFinSucc {n : ℕ} {δ : Fin (n + 1) → Type*}
    [∀ i, Fintype (δ i)] (ω₀ : PMF (δ 0 × δ 0))
    (ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))) (j : Fin n) :
    ((seqCouplingFinSucc ω₀ ωt).toOuterMeasure {uv | uv.1 j.succ ≠ uv.2 j.succ}).toReal =
      ∑ a₀, ((ω₀.map Prod.fst) a₀).toReal *
        ((ωt a₀).toOuterMeasure {uvt | uvt.1 j ≠ uvt.2 j}).toReal := by
  classical
  have hs (p : δ 0 × (∀ k : Fin n, δ k.succ)) : (splitFinSucc δ).symm p j.succ = p.2 j := rfl
  rw [seqCouplingFinSucc, PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_ite,
    sum_bind_mul]
  simp_rw [sum_map_mul]
  have hinner (ab₀ : δ 0 × δ 0) :
      (∑ uvt, ((ωt ab₀.1) uvt).toReal *
          if (((ab₀.1, uvt.1), (ab₀.2, uvt.2)) ∈
            Prod.map (splitFinSucc δ).symm (splitFinSucc δ).symm ⁻¹'
              {uv : (∀ i, δ i) × (∀ i, δ i) | uv.1 j.succ ≠ uv.2 j.succ}) then (1 : ℝ) else 0) =
        ((ωt ab₀.1).toOuterMeasure {uvt | uvt.1 j ≠ uvt.2 j}).toReal := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    refine Finset.sum_congr rfl fun uvt _ => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd, hs]
  simp_rw [hinner]

private theorem exists_isCoupling_fin_zero {δ : Fin 0 → Type*} [∀ i, Fintype (δ i)]
    (P : PMF (∀ i, δ i)) (p : ∀ i, PMF (δ i)) (hsupp : P.support ⊆ (pi p).support) :
    ∃ ω, IsCoupling ω P (pi p) ∧
      ∑ i : Fin 0, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 ≤ klSum P (pi p) / 2 := by
  have : Subsingleton (∀ i : Fin 0, δ i) := ⟨fun _ _ => funext fun i => i.elim0⟩
  have hPQ : P = pi p := eq_of_subsingleton P (pi p)
  refine ⟨P.map fun u => (u, u), ?_, ?_⟩
  · simpa only [← hPQ] using IsCoupling.refl P
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact div_nonneg (klSum_nonneg hsupp) zero_le_two

private theorem seqCouplingFinSucc_sum_sq_disagree_le {n : ℕ} {δ : Fin (n + 1) → Type*}
    [∀ i, Fintype (δ i)] {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)}
    (hsupp' : (P.map (splitFinSucc δ)).support ⊆
      ((p 0).bind fun a₀ => (pi fun j : Fin n => p j.succ).map (a₀, ·)).support)
    {ω₀ : PMF (δ 0 × δ 0)}
    (hω₀_fst : ω₀.map Prod.fst = (P.map (splitFinSucc δ)).map Prod.fst)
    (hω₀_dis : (ω₀.toOuterMeasure {ab₀ | ab₀.1 ≠ ab₀.2}).toReal =
      dist ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}
    (hωt_bound : ∀ a₀, (((P.map (splitFinSucc δ)).map Prod.fst) a₀).toReal *
        ∑ j : Fin n, ((ωt a₀).toOuterMeasure {uvt | uvt.1 j ≠ uvt.2 j}).toReal ^ 2 ≤
      (((P.map (splitFinSucc δ)).map Prod.fst) a₀).toReal *
        (klSum (conditionalSnd (P.map (splitFinSucc δ)) a₀) (pi fun j : Fin n => p j.succ) / 2)) :
    ∑ i : Fin (n + 1),
        ((seqCouplingFinSucc ω₀ ωt).toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 ≤
      klSum P (pi p) / 2 := by
  set P' := P.map (splitFinSucc δ)
  set P₀ := P'.map Prod.fst
  set pt : ∀ j : Fin n, PMF (δ j.succ) := fun j => p j.succ
  obtain ⟨hsupp₀, _⟩ := support_fst_and_conditionalSnd_of_pair_bind hsupp'
  rw [Fin.sum_univ_succ, disagree_zero_seqCouplingFinSucc, hω₀_dis]
  simp_rw [disagree_succ_seqCouplingFinSucc, hω₀_fst]
  have htail : ∑ j : Fin n,
      (∑ a₀, (P₀ a₀).toReal *
        ((ωt a₀).toOuterMeasure {uvt | uvt.1 j ≠ uvt.2 j}).toReal) ^ 2 ≤
      ∑ a₀, (P₀ a₀).toReal * (klSum (conditionalSnd P' a₀) (pi pt) / 2) :=
    (sum_sq_sum_toReal_mul_le P₀ _).trans (Finset.sum_le_sum fun a₀ _ => hωt_bound a₀)
  have hkl : klSum P (pi p) =
      klSum P₀ (p 0) + ∑ a₀, (P₀ a₀).toReal * klSum (conditionalSnd P' a₀) (pi pt) := by
    rw [← klSum_map_equiv P (pi p) (splitFinSucc δ), pi_map_splitFinSucc]
    exact klSum_pair_bind_eq P' (p 0) (fun _ => pi pt) hsupp'
  have hpinsker := two_mul_dist_sq_le_klSum hsupp₀
  simp_rw [← mul_div_assoc, ← Finset.sum_div] at htail
  linarith

/-- `Fin n` core of Marton's universal sequential coupling theorem. -/
private theorem exists_isCoupling_fin_sum_sq_disagree_le_half_kl :
    ∀ (n : ℕ) {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
      (P : PMF (∀ i, δ i)) (p : ∀ i, PMF (δ i)),
      P.support ⊆ (pi p).support →
      ∃ ω, IsCoupling ω P (pi p) ∧
        ∑ i : Fin n, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 ≤
          klSum P (pi p) / 2
  | 0, _, _, P, p, hsupp => exists_isCoupling_fin_zero P p hsupp
  | n + 1, δ, _, P, p, hsupp => by
      classical
      set P' := P.map (splitFinSucc δ)
      set P₀ := P'.map Prod.fst
      set pt : ∀ j : Fin n, PMF (δ j.succ) := fun j => p j.succ
      have hsupp' : P'.support ⊆ ((p 0).bind fun a₀ => (pi pt).map (a₀, ·)).support := by
        have hpi := pi_map_splitFinSucc p
        dsimp only [P', pt]
        rw [← hpi, PMF.support_map, PMF.support_map]
        exact Set.image_mono hsupp
      obtain ⟨_, hsuppt⟩ := support_fst_and_conditionalSnd_of_pair_bind hsupp'
      obtain ⟨ω₀, hω₀_fst, hω₀_snd, hω₀_dis⟩ := exists_coupling_toReal_eq_dist P₀ (p 0)
      let ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ)) := fun a₀ =>
        if ha₀ : a₀ ∈ P₀.support then
          (exists_isCoupling_fin_sum_sq_disagree_le_half_kl n
            (conditionalSnd P' a₀) pt (hsuppt a₀ ha₀)).choose
        else indepCoupling (conditionalSnd P' a₀) (pi pt)
      have hωt_coup : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd P' a₀) (pi pt) := fun a₀ => by
        dsimp only [ωt]
        split_ifs with ha₀
        · exact (exists_isCoupling_fin_sum_sq_disagree_le_half_kl n
            (conditionalSnd P' a₀) pt (hsuppt a₀ ha₀)).choose_spec.1
        · exact isCoupling_indepCoupling _ _
      have hωt_bound : ∀ a₀, (P₀ a₀).toReal *
          ∑ j : Fin n, ((ωt a₀).toOuterMeasure {uvt | uvt.1 j ≠ uvt.2 j}).toReal ^ 2 ≤
            (P₀ a₀).toReal * (klSum (conditionalSnd P' a₀) (pi pt) / 2) := fun a₀ => by
        by_cases ha₀ : a₀ ∈ P₀.support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          simpa only [ωt, ha₀, dite_true] using
            (exists_isCoupling_fin_sum_sq_disagree_le_half_kl n
              (conditionalSnd P' a₀) pt (hsuppt a₀ ha₀)).choose_spec.2
        · have hz : (P₀ a₀).toReal = 0 := by
            rw [PMF.mem_support_iff, Classical.not_not] at ha₀
            rw [ha₀, ENNReal.toReal_zero]
          rw [hz, zero_mul, zero_mul]
      exact ⟨seqCouplingFinSucc ω₀ ωt, isCoupling_seqCouplingFinSucc ⟨hω₀_fst, hω₀_snd⟩ hωt_coup,
        seqCouplingFinSucc_sum_sq_disagree_le hsupp' hω₀_fst hω₀_dis hωt_bound⟩

section MartonTheorem

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- **Marton's universal sequential coupling theorem** [Marton1986, Marton1996]. Given any
probability distribution `P` on a finite product space `∀ i : ι, α i` and any independent product
distribution `pi p` with `P.support ⊆ (pi p).support`, there exists a **single joint coupling** `ω`
of `P` and `pi p` (independent of any coordinate weights) whose coordinatewise disagreement
probabilities satisfy `∑ i, Pr_ω[u i ≠ v i]² ≤ klSum P (pi p) / 2`. -/
theorem exists_isCoupling_sum_sq_disagree_le_half_kl (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i))
    (h : P.support ⊆ (pi p).support) :
    ∃ ω, IsCoupling ω P (pi p) ∧
      ∑ i : ι, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 ≤ klSum P (pi p) / 2 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ePi : (∀ i : ι, α i) ≃ ∀ k : Fin (Fintype.card ι), α (e k) := (Equiv.piCongrLeft α e).symm
  have hpi : (pi p).map ePi = pi fun k => p (e k) := pi_map_piCongrLeft_symm p e
  have hsupp : (P.map ePi).support ⊆ (pi fun k => p (e k)).support := by
    rw [← hpi, PMF.support_map, PMF.support_map]
    exact Set.image_mono h
  obtain ⟨ωf, hωf_coup, hωf_le⟩ :=
    exists_isCoupling_fin_sum_sq_disagree_le_half_kl (Fintype.card ι) (P.map ePi)
      (fun k => p (e k)) hsupp
  let ω := ωf.map (Prod.map ePi.symm ePi.symm)
  refine ⟨ω, isCoupling_map_piCongrLeft e hωf_coup, ?_⟩
  have hsum : ∑ i : ι, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 =
      ∑ k : Fin (Fintype.card ι),
        (ωf.toOuterMeasure {uv | uv.1 k ≠ uv.2 k}).toReal ^ 2 := by
    symm
    refine Fintype.sum_equiv e _ _ fun k => ?_
    congr 2
    rw [PMF.toOuterMeasure_map_apply]
    congr 1
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd, ePi,
      Equiv.symm_symm, Equiv.piCongrLeft_apply_apply]
  rw [hsum, ← klSum_map_equiv P (pi p) ePi, hpi]
  exact hωf_le

/-- **Weighted Marton–Talagrand $T_1$ inequality (quadratic form)**: for any nonnegative weights
`w : ι → ℝ` and any distribution `P` supported inside `pi p`,
`W_{1, w}(P, pi p)² ≤ (∑ i, w i²) * klSum P (pi p) / 2`. -/
theorem sq_weightedWasserstein1_pi_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support) :
    weightedWasserstein1 w P (pi p) ^ 2 ≤ (∑ i, w i ^ 2) * klSum P (pi p) / 2 := by
  obtain ⟨ω, hω_coup, hω_sq⟩ := exists_isCoupling_sum_sq_disagree_le_half_kl P p h
  have hw2 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  calc weightedWasserstein1 w P (pi p) ^ 2
      ≤ (∑ i, w i ^ 2) * ∑ i, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 :=
        sq_weightedWasserstein1_le_of_isCoupling hw hω_coup
    _ ≤ (∑ i, w i ^ 2) * (klSum P (pi p) / 2) := mul_le_mul_of_nonneg_left hω_sq hw2
    _ = (∑ i, w i ^ 2) * klSum P (pi p) / 2 := (mul_div_assoc _ _ _).symm

/-- **Weighted Marton–Talagrand $T_1$ transportation-information inequality**:
`W_{1, w}(P, pi p) ≤ √((∑ i, w i²) * klSum P (pi p) / 2)`. -/
theorem weightedWasserstein1_pi_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support) :
    weightedWasserstein1 w P (pi p) ≤ Real.sqrt ((∑ i, w i ^ 2) * klSum P (pi p) / 2) :=
  Real.le_sqrt_of_sq_le (sq_weightedWasserstein1_pi_le hw P p h)

/-- **Weighted Marton–Talagrand $T_1$ inequality** stated directly with Mathlib's
`InformationTheory.klDiv` under `klDiv P.toMeasure (pi p).toMeasure ≠ ⊤`. -/
theorem weightedWasserstein1_pi_le_klDiv [MeasurableSpace (∀ i, α i)]
    [MeasurableSingletonClass (∀ i, α i)] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i))
    (hkl : klDiv P.toMeasure (pi p).toMeasure ≠ ⊤) :
    weightedWasserstein1 w P (pi p) ≤
      Real.sqrt ((∑ i, w i ^ 2) * (klDiv P.toMeasure (pi p).toMeasure).toReal / 2) := by
  have hsupp : P.support ⊆ (pi p).support := klDiv_toMeasure_ne_top_iff.mp hkl
  rw [toReal_klDiv_toMeasure hsupp]
  exact weightedWasserstein1_pi_le hw P p hsupp

/-- **Marton threshold good-coordinate extraction**: under the universal Marton coupling `ω` of `P`
and `pi p`, whenever `klSum P (pi p) < 2 * τ² * S.card` for `0 < τ` and `S : Finset ι`, there exists
an index `i ∈ S` whose coupling disagreement probability (and hence marginal statistical distance
`dist (P.map (· i)) (p i)`) is strictly below `τ`. -/
theorem exists_coord_disagree_lt_of_klSum_lt {P : PMF (∀ i, α i)} {p : ∀ i, PMF (α i)}
    (h : P.support ⊆ (pi p).support) (S : Finset ι) {τ : ℝ} (hτ : 0 < τ)
    (hkl : klSum P (pi p) < 2 * τ ^ 2 * S.card) :
    ∃ ω, IsCoupling ω P (pi p) ∧ ∃ i ∈ S,
      (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal < τ ∧
        dist (P.map fun u => u i) (p i) < τ := by
  obtain ⟨ω, hω_coup, hω_sq⟩ := exists_isCoupling_sum_sq_disagree_le_half_kl P p h
  refine ⟨ω, hω_coup, ?_⟩
  by_contra! hall
  have hge : ∀ i ∈ S, τ ≤ (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal := fun i hi => by
    refine le_of_not_gt fun hlt => not_lt_of_ge (hall i hi hlt) ?_
    simpa only [pi_map_eval p i] using (dist_map_eval_le_disagree i hω_coup).trans_lt hlt
  have hsub : ∑ i ∈ S, τ ^ 2 ≤ ∑ i : ι, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 := by
    calc ∑ i ∈ S, τ ^ 2
        ≤ ∑ i ∈ S, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 :=
          Finset.sum_le_sum fun i hi => pow_le_pow_left₀ hτ.le (hge i hi) 2
      _ ≤ ∑ i : ι, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [Finset.sum_const, nsmul_eq_mul] at hsub
  linarith

end MartonTheorem

/-- **Talagrand's symmetric two-event weighted Hamming concentration inequality**
[Marton1986, Talagrand1995]: if `A` and `B` are events in a finite product space such that
`d ≤ weightedHammingDist w u v` for every `u ∈ A` and `v ∈ B` (`0 ≤ d`), and
`0 < ∑ i, w i ^ 2`, then under any product distribution `pi p`,
`Pr[A] · Pr[B] ≤ exp (-d² / ∑ i, w i ^ 2)`. -/
theorem mul_toOuterMeasure_le_exp_neg_sq_div {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_pos : 0 < ∑ i, w i ^ 2) (p : ∀ i, PMF (α i))
    (A B : Set (∀ i, α i)) {d : ℝ} (hd : 0 ≤ d)
    (hsep : ∀ u ∈ A, ∀ v ∈ B, d ≤ weightedHammingDist w u v) :
    ((pi p).toOuterMeasure A).toReal * ((pi p).toOuterMeasure B).toReal ≤
      Real.exp (-d ^ 2 / ∑ i, w i ^ 2) := by
  classical
  let (i : ι) := Fintype.ofFinite (α i)
  set pA := ((pi p).toOuterMeasure A).toReal
  set pB := ((pi p).toOuterMeasure B).toReal
  rcases (ENNReal.toReal_nonneg : 0 ≤ pA).eq_or_lt with hA0 | hApos
  · linarith [mul_eq_zero_of_left hA0.symm pB, Real.exp_pos (-d ^ 2 / ∑ i, w i ^ 2)]
  rcases (ENNReal.toReal_nonneg : 0 ≤ pB).eq_or_lt with hB0 | hBpos
  · linarith [mul_eq_zero_of_right pA hB0.symm, Real.exp_pos (-d ^ 2 / ∑ i, w i ^ 2)]
  have hA := (toOuterMeasure_toReal_pos_iff (pi p) A).mp hApos
  have hB := (toOuterMeasure_toReal_pos_iff (pi p) B).mp hBpos
  set PA := (pi p).filter A hA
  set PB := (pi p).filter B hB
  have hPA : PA.support ⊆ (pi p).support := by
    rw [PMF.support_filter]
    exact Set.inter_subset_right
  have hPB : PB.support ⊆ (pi p).support := by
    rw [PMF.support_filter]
    exact Set.inter_subset_right
  have hd_le : d ≤ weightedWasserstein1 w PA PB := by
    refine le_weightedWasserstein1_iff.mpr fun ω hω => ?_
    have hsupp_ω : ∀ uv ∈ ω.support, d ≤ weightedHammingDist w uv.1 uv.2 := fun uv huv => by
      have h1 : uv.1 ∈ PA.support := hω.1 ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨uv, huv, rfl⟩
      have h2 : uv.2 ∈ PB.support := hω.2 ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨uv, huv, rfl⟩
      exact hsep uv.1 ((PMF.mem_support_filter_iff hA).mp h1).1
        uv.2 ((PMF.mem_support_filter_iff hB).mp h2).1
    exact le_sum_toReal_mul_of_support ω hsupp_ω
  have htri : d ≤ weightedWasserstein1 w PA (pi p) + weightedWasserstein1 w PB (pi p) := by
    rw [weightedWasserstein1_comm w PB (pi p)]
    exact hd_le.trans (weightedWasserstein1_triangle hw PA (pi p) PB)
  have hWA := weightedWasserstein1_pi_le hw PA p hPA
  have hWB := weightedWasserstein1_pi_le hw PB p hPB
  rw [klSum_filter_eq] at hWA hWB
  set xA := (∑ i, w i ^ 2) * Real.log (1 / pA) / 2
  set xB := (∑ i, w i ^ 2) * Real.log (1 / pB) / 2
  have hxA : 0 ≤ xA := by
    have : 1 ≤ 1 / pA := (one_le_div hApos).mpr (toOuterMeasure_toReal_le_one (pi p) A)
    exact div_nonneg (mul_nonneg hw_pos.le (Real.log_nonneg this)) zero_le_two
  have hxB : 0 ≤ xB := by
    have : 1 ≤ 1 / pB := (one_le_div hBpos).mpr (toOuterMeasure_toReal_le_one (pi p) B)
    exact div_nonneg (mul_nonneg hw_pos.le (Real.log_nonneg this)) zero_le_two
  have hsq : d ^ 2 ≤ 2 * (xA + xB) := by
    have hsum : d ≤ Real.sqrt xA + Real.sqrt xB := htri.trans (add_le_add hWA hWB)
    have h1 : d ^ 2 ≤ (Real.sqrt xA + Real.sqrt xB) ^ 2 := pow_le_pow_left₀ hd hsum 2
    have h2 : (Real.sqrt xA + Real.sqrt xB) ^ 2 ≤ 2 * (xA + xB) := by
      have := sq_nonneg (Real.sqrt xA - Real.sqrt xB)
      nlinarith [Real.sq_sqrt hxA, Real.sq_sqrt hxB]
    exact h1.trans h2
  have hlog : d ^ 2 / ∑ i, w i ^ 2 ≤ Real.log (1 / pA) + Real.log (1 / pB) := by
    rw [div_le_iff₀ hw_pos]
    dsimp only [xA, xB] at hsq
    linarith
  real_log [hlog]

end Cslib.Probability.PMF
