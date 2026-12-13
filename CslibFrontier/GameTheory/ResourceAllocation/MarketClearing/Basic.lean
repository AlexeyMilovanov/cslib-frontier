/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic definitions for smooth market-clearing mechanisms

This module defines smooth and regular market-clearing mechanisms (`IsSmoothMarketClearing`,
`IsRegularMarketClearing`), market-clearing prices and payoffs (`clearingPrice`,
`marketAllocation`, `marketPayoff`), competitive and Nash equilibria
(`IsMarketCompetitiveEquilibrium`, `IsMarketNashEquilibrium`), and the Johari–Tsitsiklis
worst-case elasticity efficiency bound `elasticityEfficiencyBound` ([Johari2007], §21.3,
Definitions 21.5–21.8 and Eq. (21.38)).

## Main definitions

* `Cslib.GameTheory.IsSmoothMarketClearing`: smooth market-clearing demand function `D(p, θ)`
  ([Johari2007], Definition 21.5).
* `Cslib.GameTheory.clearingPrice`, `Cslib.GameTheory.marketAllocation`,
  `Cslib.GameTheory.marketPayoff`: unique market-clearing price `p_D(θ)`, resulting allocation,
  and quasilinear payoff.
* `Cslib.GameTheory.IsMarketCompetitiveEquilibrium`: price-taking competitive equilibrium under `D`
  ([Johari2007], Definition 21.6).
* `Cslib.GameTheory.IsMarketNashEquilibrium`: price-anticipating Nash equilibrium under `D`
  ([Johari2007], Definition 21.7).
* `Cslib.GameTheory.IsRegularMarketClearing`: the mechanism class `𝒟` ([Johari2007],
  Definition 21.8).
* `Cslib.GameTheory.elasticityEfficiencyBound`: worst-case efficiency function
  `G(c) = (2 * √c + 1) / (√c + 1) ^ 2` ([Johari2007], Eq. (21.38) and Figure 21.1).

## References

* [Johari2007]
* [JohariTsitsiklis2009]
-/

public section

open Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Smooth market-clearing mechanisms and equilibria (Definitions 21.5–21.8) -/

/-- A **smooth market-clearing mechanism** ([Johari2007], §21.3, Definition 21.5) is a nonnegative
demand function `D : ℝ → ℝ → ℝ`, differentiable on `(0, ∞) × [0, ∞)`, such that for every user
count `R ≥ 2`, positive capacity `C > 0`, and nonzero nonnegative bid vector `θ : Fin R → ℝ`,
there exists a unique price `p > 0` clearing the market `∑ r, D p (θ r) = C`. -/
structure IsSmoothMarketClearing (D : ℝ → ℝ → ℝ) : Prop where
  /-- Joint differentiability of `(p, θ) ↦ D p θ` on `(0, ∞) × [0, ∞)`. -/
  differentiableOn : DifferentiableOn ℝ (Function.uncurry D) (Ioi 0 ×ˢ Ici 0)
  /-- Nonnegativity of demand on `(0, ∞) × [0, ∞)`. -/
  nonneg : ∀ p, 0 < p → ∀ θ, 0 ≤ θ → 0 ≤ D p θ
  /-- Existence and uniqueness of a positive market-clearing price for every `R ≥ 2`, `C > 0`, and
  nonzero `θ ≥ 0`. -/
  existsUnique_clearingPrice : ∀ (R : ℕ), 2 ≤ R → ∀ C, 0 < C → ∀ θ : Fin R → ℝ,
    (∀ r, 0 ≤ θ r) → (∃ r, θ r ≠ 0) → ∃! p, 0 < p ∧ ∑ r, D p (θ r) = C

open scoped Classical in
/-- The market-clearing price `p_D(θ)` solving `∑ i, D p (θ i) = C` with `p > 0` when such a price
exists, and `0` otherwise ([Johari2007], §21.3, Definition 21.5). -/
noncomputable def clearingPrice {ι : Type*} [Fintype ι] (D : ℝ → ℝ → ℝ) (C : ℝ) (θ : ι → ℝ) : ℝ :=
  if h : ∃ p, 0 < p ∧ ∑ i, D p (θ i) = C then Classical.choose h else 0

/-- Resource allocation `D(p_D(θ), θ_i)` assigned to user `i` at the market-clearing price
`clearingPrice D C θ` ([Johari2007], §21.3). -/
noncomputable def marketAllocation {ι : Type*} [Fintype ι] (D : ℝ → ℝ → ℝ) (C : ℝ)
    (θ : ι → ℝ) (i : ι) : ℝ :=
  D (clearingPrice D C θ) (θ i)

@[simp]
theorem marketAllocation_apply {ι : Type*} [Fintype ι] (D : ℝ → ℝ → ℝ) (C : ℝ)
    (θ : ι → ℝ) (i : ι) :
    marketAllocation D C θ i = D (clearingPrice D C θ) (θ i) := by
  unfold marketAllocation
  rfl

/-- Finite quasilinear payoff `U_i(D(p_D(θ), θ_i)) - p_D(θ) D(p_D(θ), θ_i)` of user `i` at a
nonzero strategy profile `θ` ([Johari2007], §21.3, Eq. (21.27)). -/
noncomputable def marketPayoff {ι : Type*} [Fintype ι] (D : ℝ → ℝ → ℝ) (G : KellyGame ι)
    (θ : ι → ℝ) (i : ι) : ℝ :=
  G.utility i (marketAllocation D G.capacity θ i) -
    clearingPrice D G.capacity θ * marketAllocation D G.capacity θ i

@[simp]
theorem marketPayoff_apply {ι : Type*} [Fintype ι] (D : ℝ → ℝ → ℝ) (G : KellyGame ι)
    (θ : ι → ℝ) (i : ι) :
    marketPayoff D G θ i =
      G.utility i (marketAllocation D G.capacity θ i) -
        clearingPrice D G.capacity θ * marketAllocation D G.capacity θ i := by
  unfold marketPayoff
  rfl

/-- A **competitive equilibrium** of a smooth market-clearing mechanism `D` on `G` ([Johari2007],
§21.3, Definition 21.6) is a nonzero nonnegative bid vector `θ` such that, taking the clearing
price `μ = clearingPrice D G.capacity θ` as fixed, each user `i` maximizes
`U_i(D(μ, t)) - μ D(μ, t)` over `t ≥ 0` at `t = θ_i`. -/
structure IsMarketCompetitiveEquilibrium {ι : Type*} [Fintype ι] (D : ℝ → ℝ → ℝ)
    (G : KellyGame ι) (θ : ι → ℝ) : Prop where
  /-- Bids are nonnegative. -/
  nonneg : ∀ i, 0 ≤ θ i
  /-- At least one bid is nonzero, so the market-clearing price is defined. -/
  exists_ne_zero : ∃ i, θ i ≠ 0
  /-- Each user maximizes its price-taking payoff given `μ = clearingPrice D G.capacity θ`. -/
  best_response : ∀ i (t : ℝ), 0 ≤ t →
    G.utility i (D (clearingPrice D G.capacity θ) t) -
      clearingPrice D G.capacity θ * D (clearingPrice D G.capacity θ) t ≤
    G.utility i (D (clearingPrice D G.capacity θ) (θ i)) -
      clearingPrice D G.capacity θ * D (clearingPrice D G.capacity θ) (θ i)

/-- A **price-anticipating Nash equilibrium** of a smooth market-clearing mechanism `D` on `G`
([Johari2007], §21.3, Definition 21.7) is a nonzero nonnegative bid vector `θ` such that no user
`i` can strictly increase its payoff by deviating to any `t ≥ 0`. Under Eq. (21.27) of
[Johari2007], a deviation that yields the composite zero vector `Function.update θ i t = 0` gives
payoff `-∞`, which never improves on the finite equilibrium payoff `marketPayoff D G θ i`. -/
structure IsMarketNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ℝ → ℝ → ℝ)
    (G : KellyGame ι) (θ : ι → ℝ) : Prop where
  /-- Bids are nonnegative. -/
  nonneg : ∀ i, 0 ≤ θ i
  /-- At least one bid is nonzero. -/
  exists_ne_zero : ∃ i, θ i ≠ 0
  /-- No unilateral deviation yielding a nonzero composite profile increases user `i`'s payoff
  (deviations to the composite zero profile have payoff `-∞` in Eq. (21.27)). -/
  best_response : ∀ i (t : ℝ), 0 ≤ t → (∃ j, Function.update θ i t j ≠ 0) →
    marketPayoff D G (Function.update θ i t) i ≤ marketPayoff D G θ i

/-- Equivalence of `IsMarketNashEquilibrium`'s `best_response` condition with the `WithBot ℝ`
formulation assigning `⊥` (`-∞`) to the composite zero profile ([Johari2007], Eq. (21.27)). -/
theorem isMarketNashEquilibrium_iff_withBot {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidablePred fun f : ι → ℝ => ∀ j, f j = 0]
    {D : ℝ → ℝ → ℝ} {G : KellyGame ι} {θ : ι → ℝ} :
    IsMarketNashEquilibrium D G θ ↔
      (∀ i, 0 ≤ θ i) ∧ (∃ i, θ i ≠ 0) ∧
        ∀ i (t : ℝ), 0 ≤ t →
          (if ∀ j, Function.update θ i t j = 0 then (⊥ : WithBot ℝ)
            else ↑(marketPayoff D G (Function.update θ i t) i)) ≤ ↑(marketPayoff D G θ i) := by
  refine ⟨fun h => ⟨h.nonneg, h.exists_ne_zero, fun i t ht => ?_⟩,
    fun ⟨h0, hne, hbr⟩ => ⟨h0, hne, fun i t ht hnz => ?_⟩⟩
  · split_ifs with hall
    · exact bot_le
    · push Not at hall
      exact WithBot.coe_le_coe.mpr (h.best_response i t ht hall)
  · have h := hbr i t ht
    obtain ⟨j, hj⟩ := hnz
    have hnot : ¬ ∀ k, Function.update θ i t k = 0 := fun hall => hj (hall j)
    split_ifs at h
    exact WithBot.coe_le_coe.mp h

/-- The class `𝒟` of **regular smooth market-clearing mechanisms** ([Johari2007], §21.3,
Definition 21.8; [JohariTsitsiklis2009]):
1. `D` is a smooth market-clearing mechanism (`IsSmoothMarketClearing D`, which includes
   nonnegativity `D(p, θ) ≥ 0`, Condition (iv)).
2. For every `R ≥ 2`, `C > 0`, admissible utility `u`, user `r`, and nonnegative `θ`, user `r`'s
   price-anticipating payoff is concave on `(0, ∞)` when `θ_{-r} = 0` and on `[0, ∞)` when
   `θ_{-r} ≠ 0`.
3. For every `p > 0` and desired allocation `d ≥ 0`, there exists a strategy `θ ≥ 0` achieving
   `D(p, θ) = d` (correcting the printed `θ > 0` typo at `d = 0` in [Johari2007], p. 553, which
   would exclude `D(p, θ) = θ p^{-1/c}` of Example 21.9 and `D(p, θ) = θ / B(p)` of
   Theorem 21.10(ii) and render `𝒟` empty). -/
structure IsRegularMarketClearing (D : ℝ → ℝ → ℝ) : Prop where
  /-- Condition (i) and (iv): `D` is a nonnegative smooth market-clearing mechanism. -/
  smooth : IsSmoothMarketClearing D
  /-- Condition (ii) when `θ_{-r} = 0`: price-anticipating payoff is concave on `(0, ∞)`. -/
  concaveOn_payoff_pos : ∀ (R : ℕ), 2 ≤ R → ∀ C, 0 < C → ∀ u, IsAdmissibleUtility u →
    ∀ (r : Fin R) (θ : Fin R → ℝ), (∀ s, s ≠ r → θ s = 0) →
      ConcaveOn ℝ (Ioi 0)
        (fun t => marketPayoff D ⟨C, fun _ => u⟩ (Function.update θ r t) r)
  /-- Condition (ii) when `θ_{-r} ≠ 0`: price-anticipating payoff is concave on `[0, ∞)`. -/
  concaveOn_payoff_nonneg : ∀ (R : ℕ), 2 ≤ R → ∀ C, 0 < C → ∀ u, IsAdmissibleUtility u →
    ∀ (r : Fin R) (θ : Fin R → ℝ), (∀ s, 0 ≤ θ s) → (∃ s, s ≠ r ∧ θ s ≠ 0) →
      ConcaveOn ℝ (Ici 0)
        (fun t => marketPayoff D ⟨C, fun _ => u⟩ (Function.update θ r t) r)
  /-- Condition (iii): at every positive price `p > 0`, every nonnegative demand `d ≥ 0` is
  attained by some strategy `θ ≥ 0`. -/
  surjective_demand : ∀ p, 0 < p → ∀ d, 0 ≤ d → ∃ θ, 0 ≤ θ ∧ D p θ = d

/-- The Johari–Tsitsiklis worst-case efficiency function `G(c) = (2 * √c + 1) / (√c + 1) ^ 2` for
inverse demand elasticity `c ≥ 1` ([Johari2007], §21.3, Eq. (21.38) and Figure 21.1). -/
noncomputable def elasticityEfficiencyBound (c : ℝ) : ℝ :=
  (2 * Real.sqrt c + 1) / (Real.sqrt c + 1) ^ 2

theorem elasticityEfficiencyBound_def (c : ℝ) :
    elasticityEfficiencyBound c = (2 * Real.sqrt c + 1) / (Real.sqrt c + 1) ^ 2 := by
  unfold elasticityEfficiencyBound
  rfl

@[simp]
theorem elasticityEfficiencyBound_one : elasticityEfficiencyBound 1 = 3 / 4 := by
  rw [elasticityEfficiencyBound_def, Real.sqrt_one]
  norm_num

/-- Equivalence with Eq. (21.38) of [Johari2007] (p. 558) for `c > 1`:
`G(c) = (2 c √c - 3 c + 1) / (c - 1) ^ 2`. -/
theorem elasticityEfficiencyBound_eq_of_one_lt {c : ℝ} (hc : 1 < c) :
    elasticityEfficiencyBound c = (2 * c * Real.sqrt c - 3 * c + 1) / (c - 1) ^ 2 := by
  rw [elasticityEfficiencyBound_def]
  set s := Real.sqrt c
  have hs_gt : 1 < s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hc
  have hs_sq : s ^ 2 = c := Real.sq_sqrt (by linarith)
  have hsub_ne : s - 1 ≠ 0 := by linarith
  have hadd_ne : s + 1 ≠ 0 := by linarith
  rw [← hs_sq]
  field_simp [hsub_ne, hadd_ne, (show s ^ 2 - 1 ≠ 0 by nlinarith)]
  ring

/-- `elasticityEfficiencyBound` (`G(c)`) is strictly decreasing on `[1, ∞)` ([Johari2007],
Figure 21.1, p. 558). -/
theorem elasticityEfficiencyBound_strictAntiOn :
    StrictAntiOn elasticityEfficiencyBound (Ici 1) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  rw [elasticityEfficiencyBound_def, elasticityEfficiencyBound_def]
  set s₁ := Real.sqrt c₁
  set s₂ := Real.sqrt c₂
  have hs₁_ge : 1 ≤ s₁ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hc₁
  have hs_lt : s₁ < s₂ := Real.sqrt_lt_sqrt (by linarith [mem_Ici.mp hc₁]) hlt
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (2 * s₁ + 1) * (s₂ + 1) ^ 2 - (2 * s₂ + 1) * (s₁ + 1) ^ 2 =
      (s₂ - s₁) * (2 * s₁ * s₂ + s₁ + s₂) := by ring
  have hpos : 0 < (s₂ - s₁) * (2 * s₁ * s₂ + s₁ + s₂) :=
    mul_pos (by linarith) (by nlinarith)
  linarith

theorem elasticityEfficiencyBound_le_three_fourths {c : ℝ} (hc : 1 ≤ c) :
    elasticityEfficiencyBound c ≤ 3 / 4 := by
  rw [← elasticityEfficiencyBound_one]
  exact elasticityEfficiencyBound_strictAntiOn.antitoneOn le_rfl hc hc

/-! ### Basic properties of `IsSmoothMarketClearing` and `clearingPrice` -/

namespace IsSmoothMarketClearing

variable {D : ℝ → ℝ → ℝ}

/-- Transport of unique market-clearing price existence from `Fin R` to any `[Fintype ι]` with
`2 ≤ Fintype.card ι`. -/
theorem existsUnique_clearingPrice_fintype {ι : Type*} [Fintype ι] (hD : IsSmoothMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    ∃! p, 0 < p ∧ ∑ i, D p (θ i) = C := by
  set e := Fintype.equivFin ι
  obtain ⟨i₀, hi₀⟩ := hne
  have hfin := hD.existsUnique_clearingPrice (Fintype.card ι) hcard C hC (θ ∘ e.symm)
    (fun r => hθ (e.symm r)) ⟨e i₀, by simp [hi₀]⟩
  have hsum_eq : ∀ p, (∑ r, D p ((θ ∘ e.symm) r)) = ∑ i, D p (θ i) := fun p =>
    e.symm.sum_comp (fun i => D p (θ i))
  simpa only [hsum_eq] using hfin

theorem clearingPrice_spec {ι : Type*} [Fintype ι] (hD : IsSmoothMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    0 < clearingPrice D C θ ∧ ∑ i, D (clearingPrice D C θ) (θ i) = C := by
  obtain ⟨p, hp, _⟩ := hD.existsUnique_clearingPrice_fintype hcard hC hθ hne
  have hex : ∃ q, 0 < q ∧ ∑ i, D q (θ i) = C := ⟨p, hp⟩
  unfold clearingPrice
  split_ifs
  exact Classical.choose_spec hex

theorem clearingPrice_pos {ι : Type*} [Fintype ι] (hD : IsSmoothMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    0 < clearingPrice D C θ :=
  (hD.clearingPrice_spec hcard hC hθ hne).1

theorem sum_marketAllocation_eq {ι : Type*} [Fintype ι] (hD : IsSmoothMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    ∑ i, marketAllocation D C θ i = C := by
  simpa only [marketAllocation_apply] using (hD.clearingPrice_spec hcard hC hθ hne).2

theorem clearingPrice_eq_iff {ι : Type*} [Fintype ι] (hD : IsSmoothMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) {p : ℝ} :
    clearingPrice D C θ = p ↔ 0 < p ∧ ∑ i, D p (θ i) = C := by
  obtain ⟨q, _, huniq⟩ := hD.existsUnique_clearingPrice_fintype hcard hC hθ hne
  have hspec := hD.clearingPrice_spec hcard hC hθ hne
  constructor
  · rintro rfl
    exact hspec
  · intro hp
    exact (huniq _ hspec).trans (huniq _ hp).symm

theorem isFeasibleAllocation_marketAllocation {ι : Type*} [Fintype ι]
    (hD : IsSmoothMarketClearing D) (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι}
    (hC : 0 < G.capacity) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    G.IsFeasibleAllocation (marketAllocation D G.capacity θ) :=
  ⟨fun i => by
      rw [marketAllocation_apply]
      exact hD.nonneg _ (hD.clearingPrice_pos hcard hC hθ hne) _ (hθ i),
    (hD.sum_marketAllocation_eq hcard hC hθ hne).le⟩

theorem continuousOn_price (hD : IsSmoothMarketClearing D) {θ : ℝ} (hθ : 0 ≤ θ) :
    ContinuousOn (fun p => D p θ) (Ioi 0) := by
  have hmaps : MapsTo (fun p : ℝ => (p, θ)) (Ioi 0) (Ioi 0 ×ˢ Ici 0) :=
    fun p hp => ⟨hp, hθ⟩
  exact hD.differentiableOn.continuousOn.comp (Continuous.prodMk_left θ).continuousOn hmaps

theorem differentiableAt_price_of_pos (hD : IsSmoothMarketClearing D) {p θ : ℝ}
    (hp : 0 < p) (hθ : 0 < θ) :
    DifferentiableAt ℝ (fun q => D q θ) p := by
  have hmem : Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ) ∈ 𝓝 (p, θ) :=
    prod_mem_nhds (Ioi_mem_nhds hp) (Ici_mem_nhds hθ)
  have hdiff : DifferentiableAt ℝ (Function.uncurry D) (p, θ) :=
    (hD.differentiableOn (p, θ) ⟨hp, hθ.le⟩).differentiableAt hmem
  have hpair : DifferentiableAt ℝ (fun q : ℝ => (q, θ)) p :=
    differentiableAt_id.prodMk (differentiableAt_const θ)
  exact hdiff.comp p hpair

end IsSmoothMarketClearing

end Cslib.GameTheory
