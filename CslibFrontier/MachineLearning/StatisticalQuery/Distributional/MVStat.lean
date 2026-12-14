/-
Copyright (c) 2026 Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate
public import CslibFrontier.MachineLearning.StatisticalQuery.Distributional.StatDim
public import CslibFrontier.MachineLearning.StatisticalQuery.VStatValid

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive `MVSTAT` Query Lower Bound from Distributional Statistical Dimension

Defines the multivalued statistical query oracle `MVSTAT(t, L)`, adaptive deterministic decision
trees `DetMVStatAlg`, and proves the randomized query lower bound
`mvstat_query_lower_bound_of_statDim` [FeldmanPerkinsVempala2018, Theorem 7.3]: any randomized
$q$-query `MVSTAT(1 / (12 κ² L), L)` algorithm distinguishing $D$ from a family $\mathcal{D}$ of
statistical dimension at least $d$ with probability at least $2/3$ satisfies $q \ge d / (3 L)$.

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.MVStatValid`, `IsValidMVStatOracle`: validity predicates
  for `MVSTAT(t, L)` oracle responses using the shared `vstatTol` tolerance from `VStatValid.lean`.
* `Cslib.MachineLearning.StatisticalQuery.DetMVStatAlg`, `DetMVStatAlg.run`: adaptive deterministic
  `MVSTAT` decision trees and their execution against an oracle.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.mvstatValid_self`: exact singleton probabilities are valid
  for their own distribution.
* `Cslib.MachineLearning.StatisticalQuery.mvstat_query_lower_bound_of_statDim`: $q \ge d / (3 L)$
  lower bound for randomized adaptive `MVSTAT` distinguishers.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### `MVSTAT(t, L)` oracle and deterministic decision trees -/

/-- Validity of an `MVSTAT(t, L)` oracle response `v : Fin L → ℝ` for query `(h, 𝒮)` under
distribution `D`. For nonpositive sample budgets `t ≤ 0`, `vstatTol` is `⊤` so every response
vector is valid. -/
@[expose] def MVStatValid {X : Type*} [Fintype X] (t : ℝ) (L : ℕ) (D : PMF X) (h : X → Fin L)
    (𝒮 : Finset (Finset (Fin L))) (v : Fin L → ℝ) : Prop :=
  ∀ Z ∈ 𝒮, ENNReal.ofReal |(∑ ℓ ∈ Z, v ℓ) - mvstatProb L D h Z| ≤ vstatTol (mvstatProb L D h Z) t

/-- The vector of exact singleton probabilities `ℓ ↦ mvstatProb L D h {ℓ}` is a valid
`MVSTAT(t, L)` response for its own distribution `D`. -/
theorem mvstatValid_self {X : Type*} [Fintype X] (t : ℝ) (L : ℕ) (D : PMF X)
    (h : X → Fin L) (𝒮 : Finset (Finset (Fin L))) :
    MVStatValid t L D h 𝒮 (fun ℓ ↦ mvstatProb L D h {ℓ}) := by
  intro Z _
  rw [← mvstatProb_eq_sum_singleton L D h Z, sub_self, abs_zero, ENNReal.ofReal_zero]
  exact zero_le

/-- An `MVSTAT(t, L)` oracle is valid for `D` if it returns a valid vector for every query
`(h, 𝒮)`. -/
@[expose] def IsValidMVStatOracle {X : Type*} [Fintype X] (t : ℝ) (L : ℕ) (D : PMF X)
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) : Prop :=
  ∀ h 𝒮, MVStatValid t L D h 𝒮 (O h 𝒮)

/-- Adaptive deterministic `q`-query `MVSTAT` algorithm (decision tree of depth `q`). -/
inductive DetMVStatAlg (X : Type*) (L : ℕ) : ℕ → Type _ where
  | decide : Bool → DetMVStatAlg X L 0
  | query {q : ℕ} (h : X → Fin L) (𝒮 : Finset (Finset (Fin L)))
      (next : (Fin L → ℝ) → DetMVStatAlg X L q) : DetMVStatAlg X L (q + 1)

/-- Output of a deterministic `MVSTAT` algorithm when interacting with oracle `O`. -/
@[expose] def DetMVStatAlg.run {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) :
    ∀ {q : ℕ}, DetMVStatAlg X L q → Bool
  | 0, .decide b => b
  | _ + 1, .query h 𝒮 next => (next (O h 𝒮)).run O

/-! ### Subset-level deviation and reference-oracle validity -/

/-- Aggregating per-bin deviations $|p'_\ell - p_\ell| \le \kappa \sqrt{p_\ell}$ over any subset
`W : Finset (Fin L)` via Cauchy–Schwarz yields
$|p_W - p'_W| \le (\kappa \sqrt{L}) \sqrt{p_W}$. -/
private theorem abs_mvstatProb_sub_le_of_binwise {X : Type*} [Fintype X] {L : ℕ}
    {D D' : PMF X} {κ : ℝ} (hκ : 0 ≤ κ) (h : X → Fin L)
    (hbin : ∀ ℓ : Fin L, |mvstatProb L D' h {ℓ} - mvstatProb L D h {ℓ}| ≤
      κ * Real.sqrt (mvstatProb L D h {ℓ})) (W : Finset (Fin L)) :
    |mvstatProb L D h W - mvstatProb L D' h W| ≤
      (κ * Real.sqrt (L : ℝ)) * Real.sqrt (mvstatProb L D h W) := by
  have h1 : |mvstatProb L D h W - mvstatProb L D' h W| ≤
      κ * ∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ}) := by
    rw [mvstatProb_eq_sum_singleton L D h W, mvstatProb_eq_sum_singleton L D' h W,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun ℓ _ ↦ by
      rw [abs_sub_comm]; exact hbin ℓ
  have hsq : (∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 ≤
      (L : ℝ) * mvstatProb L D h W := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ ↦ (1 : ℝ))
      (fun ℓ ↦ Real.sqrt (mvstatProb L D h {ℓ}))
    have h2 : ∑ ℓ ∈ W, (Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 = mvstatProb L D h W := by
      rw [mvstatProb_eq_sum_singleton]
      exact Finset.sum_congr rfl fun ℓ _ ↦ Real.sq_sqrt (mvstatProb_nonneg L D h {ℓ})
    have hWle : (W.card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ W : W.card ≤ L)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, h2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hWle (mvstatProb_nonneg L D h W))
  have hsum_sqrt : ∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ}) ≤
      Real.sqrt (L : ℝ) * Real.sqrt (mvstatProb L D h W) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg L)]
    exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt hsq)
  exact h1.trans ((mul_le_mul_of_nonneg_left hsum_sqrt hκ).trans_eq (mul_assoc _ _ _).symm)

/-- Off `queryBadSet`, the reference probability vector `ℓ ↦ mvstatProb L D h {ℓ}` is a valid
`MVSTAT(1 / (12 κ² L), L)` response for `D'`. -/
private theorem mvstatValid_ref_of_notMem_bad {X : Type*} [Fintype X] {L : ℕ}
    {𝒟₀ : Finset (PMF X)} {D D' : PMF X} {κ : ℝ} (hκ : 0 < κ)
    (hD' : D' ∈ 𝒟₀) (hsupp : D'.support ⊆ D.support)
    (h : X → Fin L) (hnot : D' ∉ queryBadSet 𝒟₀ D κ h) (𝒮 : Finset (Finset (Fin L))) :
    MVStatValid (1 / (12 * κ ^ 2 * (L : ℝ))) L D' h 𝒮 (fun ℓ ↦ mvstatProb L D h {ℓ}) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain ⟨x, _⟩ := D.support_nonempty
    exact (h x).elim0
  intro Z _
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set δ : ℝ := κ * Real.sqrt (L : ℝ)
  have hδpos : 0 < δ := mul_pos hκ (Real.sqrt_pos.mpr hLpos)
  have hsub := abs_mvstatProb_sub_le_of_binwise hκ.le h
    (abs_mvstatProb_sub_le_of_notMem_bad hD' hsupp h hnot)
  have hcompl : |mvstatProb L D h Z - mvstatProb L D' h Z| ≤
      δ * Real.sqrt (1 - mvstatProb L D h Z) := by
    have hc := hsub Zᶜ
    rw [mvstatProb_compl, mvstatProb_compl] at hc
    rwa [show (1 - mvstatProb L D h Z) - (1 - mvstatProb L D' h Z) =
      -(mvstatProb L D h Z - mvstatProb L D' h Z) by ring, abs_neg] at hc
  have ht_eq : (1 : ℝ) / (12 * δ ^ 2) = 1 / (12 * κ ^ 2 * (L : ℝ)) := by
    dsimp only [δ]; rw [mul_pow, Real.sq_sqrt hLpos.le]; ring
  rw [← mvstatProb_eq_sum_singleton L D h Z, ← ht_eq]
  exact abs_sub_le_vstatTol_of_le_sqrt_min (mvstatProb_nonneg _ _ _ _) (mvstatProb_le_one _ _ _ _)
    (mvstatProb_nonneg _ _ _ _) (mvstatProb_le_one _ _ _ _) hδpos (hsub Z) hcompl

/-! ### Reference and adversarial oracles and query lower bound -/

/-- Exact reference `MVSTAT` oracle returning `D`'s singleton probabilities. -/
private noncomputable def mvstatRefOracle {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) :
    (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ) :=
  fun h _ ℓ ↦ mvstatProb L D h {ℓ}

/-- Adversarial `MVSTAT` oracle for `D'`: returns `D`'s probabilities unless `D' ∈ queryBadSet`. -/
private noncomputable def mvstatAdvOracle {X : Type*} [Fintype X] [DecidableEq (PMF X)] {L : ℕ}
    (𝒟₀ : Finset (PMF X)) (D D' : PMF X) (κ : ℝ) :
    (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ) :=
  fun h _ ↦ if D' ∈ queryBadSet 𝒟₀ D κ h then fun ℓ ↦ mvstatProb L D' h {ℓ}
    else fun ℓ ↦ mvstatProb L D h {ℓ}

/-- Union of bad sets along the reference-oracle execution path of a deterministic `MVSTAT` tree. -/
private noncomputable def DetMVStatAlg.refBadSet {X : Type*} [Fintype X] [DecidableEq (PMF X)]
    {L : ℕ} (𝒟₀ : Finset (PMF X)) (D : PMF X) (κ : ℝ) :
    ∀ {q : ℕ}, DetMVStatAlg X L q → Finset (PMF X)
  | 0, .decide _ => ∅
  | _ + 1, .query h _ next =>
    queryBadSet 𝒟₀ D κ h ∪ (next (fun ℓ ↦ mvstatProb L D h {ℓ})).refBadSet 𝒟₀ D κ

private theorem DetMVStatAlg.card_refBadSet_le {X : Type*} [Fintype X] [DecidableEq (PMF X)]
    {L : ℕ} {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hd1 : 1 ≤ d)
    (hsd : ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ ENNReal.ofReal κ) :
    ∀ {q : ℕ} (alg : DetMVStatAlg X L q),
      ((alg.refBadSet 𝒟₀ D κ).card : ℝ) ≤ (q : ℝ) * (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ))
  | 0, .decide _ => by simp [DetMVStatAlg.refBadSet]
  | q + 1, .query h _ next => by
    simp only [DetMVStatAlg.refBadSet]
    have hunion := Finset.card_union_le (queryBadSet 𝒟₀ D κ h)
      ((next (fun ℓ ↦ mvstatProb L D h {ℓ})).refBadSet 𝒟₀ D κ)
    have h1 := card_queryBadSet_le hκ hd1 hsd h
    have h2 := DetMVStatAlg.card_refBadSet_le hκ hd1 hsd
      (next (fun ℓ ↦ mvstatProb L D h {ℓ}))
    cast_linarith

private theorem DetMVStatAlg.run_eq_ref_of_notMem_refBadSet {X : Type*} [Fintype X]
    [DecidableEq (PMF X)] {L : ℕ} (𝒟₀ : Finset (PMF X)) (D D' : PMF X) (κ : ℝ) :
    ∀ {q : ℕ} (alg : DetMVStatAlg X L q),
      D' ∉ alg.refBadSet 𝒟₀ D κ →
      alg.run (mvstatAdvOracle 𝒟₀ D D' κ) = alg.run (mvstatRefOracle L D)
  | 0, .decide _, _ => rfl
  | _ + 1, .query h _ next, hnot => by
    simp only [DetMVStatAlg.refBadSet, Finset.mem_union, not_or] at hnot
    simp only [DetMVStatAlg.run, mvstatAdvOracle, hnot.1, ↓reduceIte]
    exact DetMVStatAlg.run_eq_ref_of_notMem_refBadSet 𝒟₀ D D' κ
      (next (fun ℓ ↦ mvstatProb L D h {ℓ})) hnot.2

/-- Averaging acceptance under `mvstatAdvOracle` over `D' ∈ 𝒟₀` exceeds reference acceptance by
at most `q L / d`. -/
private theorem avg_accept_adv_le {X : Type*} [Fintype X] [DecidableEq (PMF X)] {L q d : ℕ}
    {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} (hκ0 : 0 ≤ κ) (hd1 : 1 ≤ d) (h𝒟₀ne : 𝒟₀.Nonempty)
    (h𝒟₀bound : ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ ENNReal.ofReal κ)
    {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (A : Ω → DetMVStatAlg X L q) :
    (∑ D' ∈ 𝒟₀, ∑ ω : Ω, if (A ω).run (mvstatAdvOracle 𝒟₀ D D' κ) = true then (μ ω).toReal else 0) /
        (𝒟₀.card : ℝ) ≤
      (∑ ω : Ω, if (A ω).run (mvstatRefOracle L D) = true then (μ ω).toReal else 0) +
        (q : ℝ) * (L : ℝ) / (d : ℝ) := by
  have hD0pos : (0 : ℝ) < (𝒟₀.card : ℝ) := Nat.cast_pos.mpr h𝒟₀ne.card_pos
  have hpt (D' : PMF X) (ω : Ω) :
      (if (A ω).run (mvstatAdvOracle 𝒟₀ D D' κ) = true then (μ ω).toReal else 0) ≤
        (if (A ω).run (mvstatRefOracle L D) = true then (μ ω).toReal else 0) +
          (if D' ∈ (A ω).refBadSet 𝒟₀ D κ then (μ ω).toReal else 0) := by
    by_cases hbad : D' ∈ (A ω).refBadSet 𝒟₀ D κ
    · simp only [hbad, ↓reduceIte]
      have hnn : 0 ≤ (if (A ω).run (mvstatRefOracle L D) = true then (μ ω).toReal else 0) := by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      have hle : (if (A ω).run (mvstatAdvOracle 𝒟₀ D D' κ) = true then (μ ω).toReal else 0) ≤
          (μ ω).toReal := by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      linarith
    · rw [DetMVStatAlg.run_eq_ref_of_notMem_refBadSet 𝒟₀ D D' κ (A ω) hbad]
      simp [hbad]
  have hstep1 :
      (∑ D' ∈ 𝒟₀, ∑ ω : Ω,
          if (A ω).run (mvstatAdvOracle 𝒟₀ D D' κ) = true then (μ ω).toReal else 0) ≤
      (𝒟₀.card : ℝ) *
          (∑ ω : Ω, if (A ω).run (mvstatRefOracle L D) = true then (μ ω).toReal else 0) +
        ∑ ω : Ω, (μ ω).toReal * (((A ω).refBadSet 𝒟₀ D κ).card : ℝ) := by
    calc _ ≤ ∑ D' ∈ 𝒟₀, ∑ ω : Ω,
            ((if (A ω).run (mvstatRefOracle L D) = true then (μ ω).toReal else 0) +
              (if D' ∈ (A ω).refBadSet 𝒟₀ D κ then (μ ω).toReal else 0)) :=
          Finset.sum_le_sum fun D' _ ↦ Finset.sum_le_sum fun ω _ ↦ hpt D' ω
      _ = (𝒟₀.card : ℝ) *
            (∑ ω : Ω, if (A ω).run (mvstatRefOracle L D) = true then (μ ω).toReal else 0) +
            ∑ ω : Ω, ∑ D' ∈ 𝒟₀, if D' ∈ (A ω).refBadSet 𝒟₀ D κ then (μ ω).toReal else 0 := by
          simp_rw [Finset.sum_add_distrib]
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
      _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun ω _ ↦ by
          rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
            ENNReal.toReal_nonneg)
  have hstep2 : ∑ ω : Ω, (μ ω).toReal * (((A ω).refBadSet 𝒟₀ D κ).card : ℝ) ≤
      (q : ℝ) * (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) :=
    PMF.sum_toReal_mul_le_of_support μ fun ω _ ↦
      DetMVStatAlg.card_refBadSet_le hκ0 hd1 h𝒟₀bound (A ω)
  rw [div_le_iff₀ hD0pos]
  linarith [show ((∑ ω : Ω, if (A ω).run (mvstatRefOracle L D) = true then (μ ω).toReal else 0) +
      (q : ℝ) * (L : ℝ) / (d : ℝ)) * (𝒟₀.card : ℝ) =
      (𝒟₀.card : ℝ) *
          (∑ ω : Ω, if (A ω).run (mvstatRefOracle L D) = true then (μ ω).toReal else 0) +
        (q : ℝ) * (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) by ring]

/-- **Distributional `MVSTAT` query lower bound from statistical dimension**:
if $\mathrm{SDN}(\mathcal{B}(\mathcal{D}, D), \kappa) \ge d$ (witnessed by `HasStatDimAtLeast`),
$L \ge 1$, and $\kappa > 0$, then any randomized $q$-query algorithm accessing
`MVSTAT(1 / (12 κ² L), L)` that distinguishes $D$ from $\mathcal{D}$ with success probability at
least $2/3$ requires $q \ge d / (3 L)$. -/
theorem mvstat_query_lower_bound_of_statDim {X : Type*} [Fintype X] {L q d : ℕ}
    {𝒟 : Set (PMF X)} {D : PMF X} {κ : ℝ} (hκ : 0 < κ) (hL : 1 ≤ L)
    (hsd : HasStatDimAtLeast 𝒟 D κ d)
    {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (A : Ω → DetMVStatAlg X L q)
    (href : ∀ O, IsValidMVStatOracle (1 / (12 * κ ^ 2 * (L : ℝ))) L D O →
      (2 / 3 : ℝ) ≤ ∑ ω : Ω, if (A ω).run O = false then (μ ω).toReal else 0)
    (hplanted : ∀ D' ∈ 𝒟, ∀ O, IsValidMVStatOracle (1 / (12 * κ ^ 2 * (L : ℝ))) L D' O →
      (2 / 3 : ℝ) ≤ ∑ ω : Ω, if (A ω).run O = true then (μ ω).toReal else 0) :
    (d : ℝ) / (3 * (L : ℝ)) ≤ (q : ℝ) := by
  classical
  obtain ⟨hκ0, hd1, 𝒟₀, h𝒟₀sub, h𝒟₀ne, h𝒟₀bound⟩ := hsd
  have hsupp0 : ∀ D' ∈ 𝒟₀, D'.support ⊆ D.support :=
    support_subset_of_discNorm_le_ofReal <|
      h𝒟₀bound 𝒟₀ Finset.Subset.rfl h𝒟₀ne (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd1))
  let t : ℝ := 1 / (12 * κ ^ 2 * (L : ℝ))
  have hO_adv_valid (D' : PMF X) (hD' : D' ∈ 𝒟₀) :
      IsValidMVStatOracle t L D' (mvstatAdvOracle 𝒟₀ D D' κ) := fun h 𝒮 ↦ by
    dsimp only [mvstatAdvOracle]
    split_ifs with hbad
    · exact mvstatValid_self t L D' h 𝒮
    · exact mvstatValid_ref_of_notMem_bad hκ hD' (hsupp0 D' hD') h hbad 𝒮
  have href_true_le :
      (∑ ω : Ω, if (A ω).run (mvstatRefOracle L D) = true then (μ ω).toReal else 0) ≤ 1 / 3 := by
    have hsum1 :
        (∑ ω : Ω, if (A ω).run (mvstatRefOracle L D) = true then (μ ω).toReal else 0) +
        (∑ ω : Ω, if (A ω).run (mvstatRefOracle L D) = false then (μ ω).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← PMF.sum_toReal_mul_const μ 1]
      exact Finset.sum_congr rfl fun ω _ ↦ by cases (A ω).run (mvstatRefOracle L D) <;> simp
    linarith [href (mvstatRefOracle L D) (fun h 𝒮 ↦ mvstatValid_self t L D h 𝒮)]
  have havg_ge : (2 / 3 : ℝ) ≤
      (∑ D' ∈ 𝒟₀, ∑ ω : Ω,
        if (A ω).run (mvstatAdvOracle 𝒟₀ D D' κ) = true then (μ ω).toReal else 0) /
          (𝒟₀.card : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr h𝒟₀ne.card_pos), ← mul_comm (𝒟₀.card : ℝ), ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun D' hD' ↦ hplanted D' (h𝒟₀sub hD') _ (hO_adv_valid D' hD')
  have hsum_le := avg_accept_adv_le hκ0 hd1 h𝒟₀ne h𝒟₀bound μ A
  have h13 : (1 / 3 : ℝ) ≤ (q : ℝ) * (L : ℝ) / (d : ℝ) := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (L : ℝ))]
  rw [le_div_iff₀ hdpos] at h13
  linarith

end Cslib.MachineLearning.StatisticalQuery
