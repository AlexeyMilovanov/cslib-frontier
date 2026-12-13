/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct Sum for Mutual Information and Binary Statistical Distance Bound

This module establishes two finite information-theoretic inequalities for discrete probability
distributions (`PMF`):

1. **Direct sum for mutual information**: if `(W₁, …, Wₙ)` follows an independent product
   distribution `PMF.pi p`, then the mutual information with any correlated variable `T` satisfies
   `∑ i, I(W i; T) ≤ I(W; T)`.
2. **Binary mutual information vs. statistical distance**: for a uniform bit `B` indexing two
   output distributions `P₀, P₁`, the mutual information between `B` and the channel output `T`
   satisfies `dist(P₀, P₁)² / 2 ≤ I(B; T)`.

## Main results

* `Cslib.Probability.MutualInformation.condMutualInfo_eq_sum_mutualInfo`: conditional
  mutual information as the expectation of conditionalized mutual informations.
* `Cslib.Probability.MutualInformation.mutualInfo_add_le_of_indep`: superadditivity
  `I(A; T) + I(B; T) ≤ I((A, B); T)` whenever `I(A; B) = 0`.
* `Cslib.Probability.MutualInformation.mutualInfo_pi_ge_sum`: direct sum
  `∑ i, I(W i; T) ≤ I(W; T)` for independent product laws.
* `Cslib.Probability.MutualInformation.ofReal_natCast_mul_le_tsum_sum_of_coord_avg`:
  averaging and `ENNReal.ofReal` lifting for bounded superadditive coordinate costs over a `PMF`.
* `Cslib.Probability.MutualInformation.dist_sq_div_two_le_mutualInfo_bool`:
  `dist(P₀, P₁)² / 2 ≤ I(B; T)` via Pinsker's inequality.
-/

public section

namespace Cslib.Probability.MutualInformation

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

variable {Ω α β γ τ : Type*}

/-- Conditional mutual information `I(A; B | C)` equals the expectation over `c ~ C` of the
mutual information of `(A, B)` conditioned on `C = c`. -/
theorem condMutualInfo_eq_sum_mutualInfo [Fintype γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) =
      ∑ c : γ, ((ν.map C) c).toReal *
        mutualInfo ((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map fun ω => (A ω, B ω)) := by
  rw [condMutualInfo_map,
    entropy_map_prodMk_eq_add_sum ν C A,
    entropy_map_prodMk_eq_add_sum ν C B,
    entropy_map_prodMk_eq_add_sum ν C (fun ω => (A ω, B ω))]
  simp only [mutualInfo_map, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Superadditivity of mutual information for independent sources: if `I(A; B) = 0`, then
`I(A; T) + I(B; T) ≤ I((A, B); T)`. -/
theorem mutualInfo_add_le_of_indep [Finite α] [Finite β] [Finite τ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (T : Ω → τ)
    (hind : mutualInfo (ν.map fun ω => (A ω, B ω)) = 0) :
    mutualInfo (ν.map fun ω => (A ω, T ω)) + mutualInfo (ν.map fun ω => (B ω, T ω)) ≤
      mutualInfo (ν.map fun ω => ((A ω, B ω), T ω)) := by
  have hcm := condMutualInfo_nonneg (ν.map fun ω => (T ω, A ω, B ω))
  rw [mutualInfo_map] at hind ⊢
  rw [mutualInfo_map, mutualInfo_map]
  rw [condMutualInfo_map] at hcm
  have eAT : entropy (ν.map fun ω => (T ω, A ω)) = entropy (ν.map fun ω => (A ω, T ω)) :=
    entropy_map_eq_of_comp ν (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)
  have eBT : entropy (ν.map fun ω => (T ω, B ω)) = entropy (ν.map fun ω => (B ω, T ω)) :=
    entropy_map_eq_of_comp ν (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)
  have eABT : entropy (ν.map fun ω => (T ω, A ω, B ω)) =
      entropy (ν.map fun ω => ((A ω, B ω), T ω)) :=
    entropy_map_eq_of_comp ν (e := fun x : (α × β) × τ => (x.2, x.1.1, x.1.2))
      (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by cases h; rfl) (fun _ _ => rfl)
  rw [eAT, eBT, eABT] at hcm
  linarith

private theorem map_head_tail_pi {n : ℕ} {δ : Fin (n + 1) → Type*} [∀ i, Finite (δ i)]
    (p : ∀ i, PMF (δ i)) :
    (PMF.pi p).map (fun w => (w 0, Fin.tail w)) =
      (p 0).bind fun a => (PMF.pi fun j : Fin n => p j.succ).map (a, ·) := by
  rw [PMF.pi_fin_succ_dep p]
  pmf_swap

/-- Direct sum for mutual information: if the law of `W : Ω → ∀ i : Fin n, δ i` is an independent
product `PMF.pi p`, then `∑ i, I(W i; T) ≤ I(W; T)`. -/
theorem mutualInfo_pi_ge_sum {n : ℕ} {δ : Fin n → Type*} [∀ i, Finite (δ i)] [Finite τ]
    (ν : PMF Ω) (W : Ω → ∀ i, δ i) (T : Ω → τ) (p : ∀ i, PMF (δ i))
    (hW : ν.map W = PMF.pi p) :
    ∑ i : Fin n, mutualInfo (ν.map fun ω => (W ω i, T ω)) ≤
      mutualInfo (ν.map fun ω => (W ω, T ω)) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mutualInfo_nonneg _
  | succ n ih =>
    let W₀ : Ω → δ 0 := fun ω => W ω 0
    let Wtail : Ω → ∀ j : Fin n, δ j.succ := fun ω => Fin.tail (W ω)
    have hind_law : (ν.map fun ω => (W₀ ω, Wtail ω)) =
        (p 0).bind fun a => (PMF.pi fun j : Fin n => p j.succ).map (a, ·) := by
      rw [← map_head_tail_pi, ← hW]
      pmf_swap
    have hind : mutualInfo (ν.map fun ω => (W₀ ω, Wtail ω)) = 0 := by
      rw [hind_law]
      exact mutualInfo_bind_map_prodMk _ _
    have htail_law : ν.map Wtail = PMF.pi (fun j : Fin n => p j.succ) := by
      have hcomp : ν.map Wtail = (ν.map fun ω => (W₀ ω, Wtail ω)).map Prod.snd := by pmf_swap
      rw [hcomp, hind_law]
      pmf_swap
    have hih := ih Wtail (fun j => p j.succ) htail_law
    have hsplit := mutualInfo_add_le_of_indep ν W₀ Wtail T hind
    have hreenc : mutualInfo (ν.map fun ω => ((W₀ ω, Wtail ω), T ω)) =
        mutualInfo (ν.map fun ω => (W ω, T ω)) := by
      let e : (∀ i : Fin (n + 1), δ i) ≃ δ 0 × (∀ j : Fin n, δ j.succ) := (Fin.consEquiv δ).symm
      rw [mutualInfo_map, mutualInfo_map,
        entropy_map_eq_of_comp ν (F := W) (G := fun ω => (W₀ ω, Wtail ω))
          (e := e) e.injective (fun _ _ => rfl),
        entropy_map_eq_of_comp ν (F := fun ω => (W ω, T ω))
          (G := fun ω => ((W₀ ω, Wtail ω), T ω))
          (e := Prod.map e id) (e.injective.prodMap Function.injective_id) (fun _ _ => rfl)]
    rw [Fin.sum_univ_succ]
    change mutualInfo (ν.map fun ω => (W₀ ω, T ω)) +
        ∑ j : Fin n, mutualInfo (ν.map fun ω => (Wtail ω j, T ω)) ≤ _
    linarith

/-- Direct-sum averaging and `ENNReal.ofReal` lifting for bounded nonnegative superadditive
coordinate costs: if each coordinate `j : Fin n` satisfies
`c ≤ ∑' p, (π p).toReal * avgCoord j z p` for every conditioning value `z : Z`, where
`avgCoord j · p` has the same `ζ`-expectation as `coord j · p`, and `∑ j, coord j z p ≤ total p z`,
then `ENNReal.ofReal (n * c) ≤ ∑' p, π p * ∑ z, ζ z * ENNReal.ofReal (total p z)`. -/
theorem ofReal_natCast_mul_le_tsum_sum_of_coord_avg {P Z : Type*} [Fintype Z] {n : ℕ}
    (π : PMF P) (ζ : PMF Z) (coord avgCoord : Fin n → Z → P → ℝ) (total : P → Z → ℝ)
    {c M : ℝ}
    (hnonneg : ∀ j z p, 0 ≤ coord j z p)
    (hle_M : ∀ j z p, coord j z p ≤ M)
    (hs_avg : ∀ j z, Summable fun p => (π p).toReal * avgCoord j z p)
    (havg_eq : ∀ j p, ∑ z : Z, (ζ z).toReal * avgCoord j z p =
      ∑ z : Z, (ζ z).toReal * coord j z p)
    (hlow : ∀ j z, c ≤ ∑' p, (π p).toReal * avgCoord j z p)
    (hsup : ∀ p z, ∑ j : Fin n, coord j z p ≤ total p z) :
    ENNReal.ofReal ((n : ℝ) * c) ≤
      ∑' p, π p * ∑ z : Z, ζ z * ENNReal.ofReal (total p z) := by
  have hlow_real (j : Fin n) :
      c ≤ ∑' p, (π p).toReal * ∑ z : Z, (ζ z).toReal * coord j z p := by
    calc c ≤ ∑ z : Z, (ζ z).toReal * ∑' p, (π p).toReal * avgCoord j z p :=
          le_sum_toReal_mul_of_support ζ fun z _ => hlow j z
      _ = ∑' p, ∑ z : Z, (ζ z).toReal * ((π p).toReal * avgCoord j z p) := by
          simp_rw [← tsum_mul_left]
          exact (Summable.tsum_finsetSum fun z _ => (hs_avg j z).mul_left _).symm
      _ = ∑' p, (π p).toReal * ∑ z : Z, (ζ z).toReal * coord j z p := by
          refine tsum_congr fun p => ?_
          rw [← havg_eq j p, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
  have hs_j (j : Fin n) : Summable fun p =>
      (π p).toReal * ∑ z : Z, (ζ z).toReal * coord j z p :=
    Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (sum_toReal_mul_nonneg ζ fun _ _ => hnonneg _ _ _))
      (fun p => mul_le_mul_of_nonneg_left
        (sum_toReal_mul_le_of_support ζ fun z _ => hle_M j z p) ENNReal.toReal_nonneg)
      ((summable_toReal π).mul_right M)
  have hrearrange (p : P) :
      ∑ j : Fin n, (π p).toReal * ∑ z : Z, (ζ z).toReal * coord j z p =
        (π p).toReal * ∑ z : Z, (ζ z).toReal * ∑ j : Fin n, coord j z p := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
  have hsum_real : (n : ℝ) * c ≤
      ∑' p, (π p).toReal * ∑ z : Z, (ζ z).toReal * ∑ j : Fin n, coord j z p := by
    calc (n : ℝ) * c = ∑ _j : Fin n, c := by simp
      _ ≤ ∑ j : Fin n, ∑' p, (π p).toReal * ∑ z : Z, (ζ z).toReal * coord j z p :=
          Finset.sum_le_sum fun j _ => hlow_real j
      _ = ∑' p, ∑ j : Fin n, (π p).toReal * ∑ z : Z, (ζ z).toReal * coord j z p :=
          (Summable.tsum_finsetSum fun j _ => hs_j j).symm
      _ = ∑' p, (π p).toReal * ∑ z : Z, (ζ z).toReal * ∑ j : Fin n, coord j z p :=
          tsum_congr hrearrange
  have hs_tot : Summable fun p =>
      (π p).toReal * ∑ z : Z, (ζ z).toReal * ∑ j : Fin n, coord j z p := by
    simpa only [← hrearrange] using summable_sum fun j _ => hs_j j
  calc ENNReal.ofReal ((n : ℝ) * c)
      ≤ ENNReal.ofReal (∑' p, (π p).toReal *
          ∑ z : Z, (ζ z).toReal * ∑ j : Fin n, coord j z p) :=
        ENNReal.ofReal_le_ofReal hsum_real
    _ = ∑' p, ENNReal.ofReal ((π p).toReal *
          ∑ z : Z, (ζ z).toReal * ∑ j : Fin n, coord j z p) :=
        ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg
            (Finset.sum_nonneg fun j _ => hnonneg j z p))) hs_tot
    _ ≤ ∑' p, π p * ∑ z : Z, ζ z * ENNReal.ofReal (total p z) := by
        refine Summable.tsum_le_tsum (fun p => ?_) CompleteLattice.summable CompleteLattice.summable
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun j _ => hnonneg j z p))]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hsup p z)) zero_le

private theorem dist_left_midpoint [Fintype τ] (P₀ P₁ : PMF τ) :
    let Q := (PMF.uniformOfFintype Bool).bind fun b => if b then P₁ else P₀
    dist P₀ Q = dist P₀ P₁ / 2 := by
  intro Q
  have hQ (t : τ) : (Q t).toReal = ((P₀ t).toReal + (P₁ t).toReal) / 2 := by
    simp only [Q, uniformOfFintype_bool_bind_apply, ↓reduceIte, Bool.false_eq_true]
    ennreal_to_real
    ring
  rw [dist_eq, dist_eq]
  have hsum : ∑ t : τ, |(P₀ t).toReal - (Q t).toReal| =
      (∑ t : τ, |(P₀ t).toReal - (P₁ t).toReal|) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hQ t, show (P₀ t).toReal - ((P₀ t).toReal + (P₁ t).toReal) / 2 =
      ((P₀ t).toReal - (P₁ t).toReal) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hsum]

private theorem dist_right_midpoint [Fintype τ] (P₀ P₁ : PMF τ) :
    let Q := (PMF.uniformOfFintype Bool).bind fun b => if b then P₁ else P₀
    dist P₁ Q = dist P₀ P₁ / 2 := by
  intro Q
  have hswap : Q = (PMF.uniformOfFintype Bool).bind fun b => if b then P₀ else P₁ := by
    ext t
    simp only [Q, uniformOfFintype_bool_bind_apply, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [hswap, dist_left_midpoint, dist_comm]

/-- Binary mutual information vs. statistical distance: for a uniform bit `B` and output channel
`false ↦ P₀`, `true ↦ P₁`, `dist(P₀, P₁)² / 2 ≤ I(B; T)`. -/
theorem dist_sq_div_two_le_mutualInfo_bool [Fintype τ] (P₀ P₁ : PMF τ) :
    dist P₀ P₁ ^ 2 / 2 ≤
      mutualInfo ((PMF.uniformOfFintype Bool).bind fun b => (if b then P₁ else P₀).map (b, ·)) := by
  let : MeasurableSpace τ := ⊤
  let μ : PMF Bool := PMF.uniformOfFintype Bool
  let P : Bool → PMF τ := fun b => if b then P₁ else P₀
  let Q : PMF τ := μ.bind P
  have hQ : ∀ b ∈ μ.support, (P b).support ⊆ Q.support := fun b hb t ht =>
    (PMF.mem_support_bind_iff μ P t).mpr ⟨b, hb, ht⟩
  have hswap :
      ((μ.bind fun b => (P b).map (b, ·)).map Prod.swap) = (μ.bind fun b => (P b).map (·, b)) := by
    pmf_swap
  have hgold := mutualInfo_bind_mul_log_two_eq_sum_klDiv_sub μ P (Q := Q) hQ
  rw [← hswap, mutualInfo_map_swap, InformationTheory.klDiv_self, ENNReal.toReal_zero, sub_zero,
    Fintype.sum_bool] at hgold
  have hμb (b : Bool) : (μ b).toReal = 1 / 2 := by
    simp [μ, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  have hpin (b : Bool) :
      2 * dist (P b) Q ^ 2 ≤ (InformationTheory.klDiv (P b).toMeasure Q.toMeasure).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal
      (klDiv_toMeasure_ne_top_iff.mpr (hQ b (by simp [μ, PMF.mem_support_iff])))).mp
      (ofReal_two_mul_dist_sq_le_klDiv (P b) Q)
  have hpin0 : 2 * dist P₀ Q ^ 2 ≤ (InformationTheory.klDiv P₀.toMeasure Q.toMeasure).toReal :=
    hpin false
  have hpin1 : 2 * dist P₁ Q ^ 2 ≤ (InformationTheory.klDiv P₁.toMeasure Q.toMeasure).toReal :=
    hpin true
  rw [dist_left_midpoint] at hpin0
  rw [dist_right_midpoint] at hpin1
  have hmi_log : dist P₀ P₁ ^ 2 / 2 ≤
      mutualInfo (μ.bind fun b => (P b).map (b, ·)) * Real.log 2 := by
    rw [hgold, hμb true, hμb false]
    dsimp only [P]
    simp only [↓reduceIte, Bool.false_eq_true]
    linarith
  have hlog_le_one : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmi_nonneg : 0 ≤ mutualInfo (μ.bind fun b => (P b).map (b, ·)) := mutualInfo_nonneg _
  have hmul_le : mutualInfo (μ.bind fun b => (P b).map (b, ·)) * Real.log 2 ≤
      mutualInfo (μ.bind fun b => (P b).map (b, ·)) := by
    nlinarith
  linarith

end Cslib.Probability.MutualInformation
