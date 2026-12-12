/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Pricing.PricedWardrop
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.MeasureTheory.Integral.IntervalPrimitive
import CslibFrontier.GameTheory.Congestion.Pricing.SurplusEnvelope
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Elastic-traffic oligopoly pricing and the `2 / 3` efficiency bound

When aggregate user utility `u` is smooth and concave with concave marginal utility `u'`, every
pure-strategy Oligopoly Equilibrium on parallel links with independent providers achieves at least
`2 / 3` of the optimal elastic social surplus ([Ozdaglar and Srikant, Section 22.2.6, Theorem 22.4,
p. 585][OzdaglarSrikant2007]; [Ozdaglar2008]).

## Main definitions

* `Cslib.GameTheory.SmoothConcaveMarginalUtility`: smoothness and concavity bundle for elastic
  utility `u` and its marginal utility `u'`.
* `Cslib.GameTheory.IsElasticPricedWardrop`, `elasticSocialSurplus`, `IsElasticSocialOptimum`,
  `IsElasticOligopolyEquilibrium`: elastic-traffic Wardrop equilibrium, social surplus, social
  optimum, and pure-strategy oligopoly equilibrium.

## Main results

* `Cslib.GameTheory.isElasticSocialOptimum_of_concave_kkt`,
  `Cslib.GameTheory.isElasticSocialOptimum_of_kkt`: first-order KKT sufficiency for elastic social
  optima.
* `Cslib.GameTheory.exists_isElasticPricedWardrop_of_socialOptimum`: existence of elastic priced
  Wardrop equilibria at arbitrary nonnegative prices.
* `Cslib.GameTheory.IsElasticOligopolyEquilibrium.mul_latencyDeriv_le_price`,
  `Cslib.GameTheory.IsElasticOligopolyEquilibrium.price_sub_mul_deriv_le_elastic`: Pigovian lower
  bound and elastic competitor-markup upper bound.
* `Cslib.GameTheory.elastic_oligopoly_surplus_two_thirds`,
  `Cslib.GameTheory.elastic_oligopoly_efficiency_ge_two_thirds`: tight `2 / 3` elastic-traffic
  efficiency bound ([OzdaglarSrikant2007], Theorem 22.4, p. 585; [Ozdaglar2008]).

## References

* [Ozdaglar2008]
* [OzdaglarSrikant2007]
-/

public section

namespace Cslib.GameTheory

open Filter Topology

section ElasticTraffic

/-- Regularity bundle for elastic aggregate user utility `u` with concave marginal utility `uDeriv`
and second derivative `uSecondDeriv` on `[0, ∞)` ([Ozdaglar and Srikant, Section 22.2.6,
pp. 584–585][OzdaglarSrikant2007]). Note that global monotonicity `uDeriv ≥ 0` on all of `[0, ∞)` is
intentionally not required, because a nonconstant concave nonincreasing function on `[0, ∞)`
(such as linear inverse demand `u'(X) = 1 - X`) eventually becomes negative for large `X`; at any
active Wardrop flow, `uDeriv (∑ i, x i) ≥ 0` holds automatically from nonnegative latencies and
prices. -/
structure SmoothConcaveMarginalUtility (u uDeriv uSecondDeriv : ℝ → ℝ) : Prop where
  zero_at_zero : u 0 = 0
  concaveOn : ConcaveOn ℝ (Set.Ici 0) u
  concaveOn_deriv : ConcaveOn ℝ (Set.Ici 0) uDeriv
  hasDerivAt : ∀ x, 0 ≤ x → HasDerivAt u (uDeriv x) x
  hasSecondDerivAt : ∀ x, 0 ≤ x → HasDerivAt uDeriv (uSecondDeriv x) x

/-- Priced **Wardrop equilibrium with elastic traffic** ([Ozdaglar and Srikant, Section 22.2.6,
p. 585][OzdaglarSrikant2007]): link flows are nonnegative, active links satisfy
`latency i (x i) + p i = uDeriv (∑ j, x j)`, and all links satisfy
`uDeriv (∑ j, x j) ≤ latency i (x i) + p i`. -/
@[expose] def IsElasticPricedWardrop {Link : Type*} [Fintype Link] (uDeriv : ℝ → ℝ)
    (latency : Link → ℝ → ℝ) (p x : Link → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧
    (∀ i, 0 < x i → latency i (x i) + p i = uDeriv (∑ j, x j)) ∧
    (∀ i, uDeriv (∑ j, x j) ≤ latency i (x i) + p i)

/-- **Elastic social surplus** `u (∑ i, x i) - ∑ i, latency i (x i) * x i` ([Ozdaglar and Srikant,
Section 22.2.6, p. 585][OzdaglarSrikant2007]). -/
@[expose] def elasticSocialSurplus {Link : Type*} [Fintype Link] (u : ℝ → ℝ)
    (latency : Link → ℝ → ℝ) (x : Link → ℝ) : ℝ :=
  u (∑ i, x i) - ∑ i, latency i (x i) * x i

/-- A nonnegative link flow `xS` is an **elastic social optimum** if it maximizes
`elasticSocialSurplus u latency` over all nonnegative flows `y ≥ 0`. -/
@[expose] def IsElasticSocialOptimum {Link : Type*} [Fintype Link] (u : ℝ → ℝ)
    (latency : Link → ℝ → ℝ) (xS : Link → ℝ) : Prop :=
  (∀ i, 0 ≤ xS i) ∧
    ∀ y : Link → ℝ, (∀ i, 0 ≤ y i) →
      elasticSocialSurplus u latency y ≤ elasticSocialSurplus u latency xS

/-- Pure-strategy **Oligopoly Equilibrium with elastic traffic** on parallel links where each link
is owned by an independent profit-maximizing provider ([Ozdaglar and Srikant, Section 22.2.6,
Theorem 22.4, p. 585][OzdaglarSrikant2007]; [Ozdaglar2008]). -/
@[expose] def IsElasticOligopolyEquilibrium {Link : Type*} [Fintype Link] [DecidableEq Link]
    (uDeriv : ℝ → ℝ) (latency : Link → ℝ → ℝ) (p x : Link → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧
    IsElasticPricedWardrop uDeriv latency p x ∧
    ∀ i p' x', 0 ≤ p' →
      IsElasticPricedWardrop uDeriv latency (Function.update p i p') x' →
      p' * x' i ≤ p i * x i

namespace SmoothConcaveMarginalUtility

variable {u uDeriv uSecondDeriv : ℝ → ℝ}

theorem continuousOn (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) :
    ContinuousOn u (Set.Ici 0) :=
  fun x hx => (hu.hasDerivAt x hx).continuousAt.continuousWithinAt

theorem continuousOn_deriv (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) :
    ContinuousOn uDeriv (Set.Ici 0) :=
  fun x hx => (hu.hasSecondDerivAt x hx).continuousAt.continuousWithinAt

/-- First-order concavity upper bound `u y ≤ u x + uDeriv x * (y - x)` on `[0, ∞)`. -/
theorem le_add_deriv_mul (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    u y ≤ u x + uDeriv x * (y - x) :=
  hu.concaveOn.le_add_mul_of_hasDerivWithinAt hx hy (hu.hasDerivAt x hx).hasDerivWithinAt

/-- First-order concavity upper bound `uDeriv y ≤ uDeriv x + uSecondDeriv x * (y - x)` on
`[0, ∞)`. -/
theorem deriv_le_add_secondDeriv_mul (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    uDeriv y ≤ uDeriv x + uSecondDeriv x * (y - x) :=
  hu.concaveOn_deriv.le_add_mul_of_hasDerivWithinAt hx hy
    (hu.hasSecondDerivAt x hx).hasDerivWithinAt

theorem antitoneOn_deriv (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) :
    AntitoneOn uDeriv (Set.Ici 0) := fun a ha b hb hab => hab.eq_or_lt.elim (fun h => h ▸ le_rfl)
  fun hlt => by
    have h1 := hu.le_add_deriv_mul ha hb
    have h2 := hu.le_add_deriv_mul hb ha
    linarith [nonpos_of_mul_nonpos_left (show (uDeriv b - uDeriv a) * (b - a) ≤ 0 by linarith)
      (sub_pos.mpr hlt)]

private theorem deriv_le (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : uDeriv b ≤ uDeriv a :=
  hu.antitoneOn_deriv ha (ha.trans hab) hab

theorem secondDeriv_nonpos (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {x : ℝ}
    (hx : 0 ≤ x) : uSecondDeriv x ≤ 0 := by
  have hd : HasDerivAt (fun t => -uDeriv (x + t)) (-uSecondDeriv x) 0 :=
    (HasDerivAt.comp_const_add x 0 (by simpa using hu.hasSecondDerivAt x hx)).neg
  have h0 : 0 ≤ -uSecondDeriv x := nonneg_of_hasDerivAt_of_forall_pos one_pos hd fun t ht0 _ => by
    simpa only [add_zero, neg_le_neg_iff] using hu.deriv_le hx (by linarith)
  linarith

theorem sub_mul_deriv_nonneg (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ u x - uDeriv x * x := by
  have h0 := hu.le_add_deriv_mul hx le_rfl
  rw [hu.zero_at_zero] at h0
  linarith

/-- Second-order concavity upper bound on `u y` via `ConcaveOn` of `u` and `uDeriv`: for `0 ≤ x`
and `0 ≤ y`,
`u y ≤ (u x - uDeriv x * x) + uDeriv x * y + (uSecondDeriv x / 2) * max 0 (y - x) ^ 2`. -/
theorem le_quadratic_upper (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    u y ≤ (u x - uDeriv x * x) + uDeriv x * y + (uSecondDeriv x / 2) * max 0 (y - x) ^ 2 := by
  rcases le_or_gt y x with hyx | hxy
  · rw [max_eq_left (by linarith)]
    linarith [hu.le_add_deriv_mul hx hy]
  · rw [max_eq_right (by linarith)]
    have hint_u : IntervalIntegrable uDeriv MeasureTheory.volume x y :=
      (hu.continuousOn_deriv.mono fun t ht => by
        rw [Set.uIcc_of_le hxy.le] at ht
        exact hx.trans ht.1).intervalIntegrable
    have hftc_u : ∫ t in x..y, uDeriv t = u y - u x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [Set.uIcc_of_le hxy.le] at ht
        exact hu.hasDerivAt t (hx.trans ht.1)) hint_u
    have hint_lin : IntervalIntegrable (fun t => uSecondDeriv x * (t - x))
        MeasureTheory.volume x y :=
      (continuous_const.mul (continuous_id'.sub continuous_const)).intervalIntegrable x y
    have hmono := intervalIntegral.integral_mono_on hxy.le hint_u
      (intervalIntegrable_const.add hint_lin) fun t ht =>
      hu.deriv_le_add_secondDeriv_mul hx (hx.trans ht.1)
    rw [hftc_u, intervalIntegral.integral_add intervalIntegrable_const hint_lin,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable x y)
        intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id] at hmono
    simp only [smul_eq_mul] at hmono
    linarith

/-- Envelope upper bound on `u y - m * y` when `m ≤ uDeriv x` and `U₂ = -uSecondDeriv x > 0`. -/
theorem le_envelope_upper (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {x y m : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm_le : m ≤ uDeriv x) (hU2_pos : 0 < -uSecondDeriv x) :
    u y - m * y ≤ (u x - uDeriv x * x) + (uDeriv x - m) * x +
      (uDeriv x - m) ^ 2 / (2 * (-uSecondDeriv x)) := by
  have hquad := hu.le_quadratic_upper hx hy
  rcases le_or_gt y x with hyx | hxy
  · rw [max_eq_left (by linarith)] at hquad
    have h1 : (uDeriv x - m) * (y - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (uDeriv x - m) ^ 2 / (2 * (-uSecondDeriv x)) := by positivity
    linarith
  · rw [max_eq_right (by linarith)] at hquad
    have hsq : (uDeriv x - m) * (y - x) + (uSecondDeriv x / 2) * (y - x) ^ 2 ≤
        (uDeriv x - m) ^ 2 / (2 * (-uSecondDeriv x)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (-uSecondDeriv x * (y - x) - (uDeriv x - m))]
    linarith

/-- When `uDeriv` strictly decreases above `X ≥ 0`, every small drop `μ ∈ (0, b_u)` is realized by
a step `step0 ∈ (0, B]` with `uDeriv X - uDeriv (X + step0) = μ` and slope lower bound
`μ * (-uSecondDeriv X + δ')⁻¹ ≤ step0`. -/
private theorem exists_add_step_of_strictAnti_deriv
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv) {X δ' B : ℝ}
    (hX0 : 0 ≤ X) (hstrict : ∀ t > 0, uDeriv (X + t) ≠ uDeriv X) (hδ' : 0 < δ') (hB : 0 < B) :
    ∃ b_u > 0, ∀ μ, 0 < μ → μ < b_u →
      ∃ step0, 0 < step0 ∧ step0 ≤ B ∧ uDeriv X - uDeriv (X + step0) = μ ∧
        μ * (-uSecondDeriv X + δ')⁻¹ ≤ step0 := by
  have hU2d_pos : 0 < -uSecondDeriv X + δ' := by linarith [hu.secondDeriv_nonpos hX0]
  have hev_u : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      t⁻¹ • (-uDeriv (X + t) - -uDeriv X) < -uSecondDeriv X + δ' :=
    (hu.hasSecondDerivAt X hX0).neg.tendsto_slope_zero_right.eventually
      (eventually_lt_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_u
  obtain ⟨η_u, hη_u, hball_u⟩ := hev_u
  let r0 : ℝ := min (η_u / 2) B
  have hr0_pos : 0 < r0 := lt_min (half_pos hη_u) hB
  have hu_drop : 0 < uDeriv X - uDeriv (X + r0) :=
    sub_pos.mpr ((hu.deriv_le hX0 (by linarith)).lt_of_ne (hstrict r0 hr0_pos))
  refine ⟨uDeriv X - uDeriv (X + r0), hu_drop, fun μ hμ0 hμ_lt => ?_⟩
  have hg_mono : MonotoneOn (fun t => uDeriv X - uDeriv (X + t)) (Set.Icc 0 r0) :=
    fun a ha b hb hab => sub_le_sub_left (hu.deriv_le (by linarith [ha.1]) (by linarith)) _
  have hg_cont : ContinuousOn (fun t => uDeriv X - uDeriv (X + t)) (Set.Icc 0 r0) :=
    continuousOn_const.sub (hu.continuousOn_deriv.comp
      (continuous_const.add continuous_id).continuousOn fun t ht =>
        Set.mem_Ici.mpr (by linarith [ht.1]))
  obtain ⟨step0, hstep0_pos, hstep0_le, hud_s0, _⟩ :=
    exists_pos_step_eq_of_monotoneOn hr0_pos hμ0 hg_mono hg_cont (by simp) hμ_lt.le
  refine ⟨step0, hstep0_pos, hstep0_le.trans (min_le_right _ _), hud_s0, ?_⟩
  have hdist : dist step0 0 < η_u := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hstep0_pos]
    exact (hstep0_le.trans (min_le_left _ _)).trans_lt (half_lt_self hη_u)
  have hsl := hball_u hdist hstep0_pos
  have hnum : -uDeriv (X + step0) - -uDeriv X = μ := by linarith
  rw [smul_eq_mul, hnum, inv_mul_lt_iff₀ hstep0_pos] at hsl
  rw [← div_eq_mul_inv, div_le_iff₀ hU2d_pos]
  linarith

end SmoothConcaveMarginalUtility

/-- Elastic social surplus is nonnegative at any elastic priced Wardrop equilibrium with
nonnegative prices. -/
theorem IsElasticPricedWardrop.socialSurplus_nonneg {Link : Type*} [Fintype Link]
    {u uDeriv uSecondDeriv : ℝ → ℝ} (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency : Link → ℝ → ℝ} {p x : Link → ℝ}
    (hw : IsElasticPricedWardrop uDeriv latency p x) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ elasticSocialSurplus u latency x := by
  have hX0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hw.1 i
  have hdu := hu.sub_mul_deriv_nonneg hX0
  have hid : uDeriv (∑ i, x i) * (∑ i, x i) - ∑ i, latency i (x i) * x i = ∑ i, p i * x i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => (hw.1 i).eq_or_lt.elim (fun h0 => by simp [← h0])
      fun hi => by nlinarith [hw.2.1 i hi]
  have hrev : 0 ≤ ∑ i, p i * x i := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hw.1 i)
  simp only [elasticSocialSurplus]
  linarith

/-- First-order KKT sufficiency for an elastic social optimum under concave differentiable utility
(without requiring concave marginal utility `u'`). -/
theorem isElasticSocialOptimum_of_concave_kkt {Link : Type*} [Fintype Link]
    {u uDeriv : ℝ → ℝ} (hu_conc : ConcaveOn ℝ (Set.Ici 0) u)
    (hu_deriv : ∀ t, 0 ≤ t → HasDerivAt u (uDeriv t) t)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {x : Link → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hle : ∀ i, uDeriv (∑ j, x j) ≤ latency i (x i) + x i * latencyDeriv i (x i))
    (heq : ∀ i, 0 < x i → latency i (x i) + x i * latencyDeriv i (x i) = uDeriv (∑ j, x j)) :
    IsElasticSocialOptimum u latency x := by
  refine ⟨hx0, fun y hy0 => ?_⟩
  let X : ℝ := ∑ i, x i
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun i _ => hx0 i
  have hu_ub : u (∑ i, y i) ≤ u X + ∑ i, uDeriv X * (y i - x i) := by
    have h1 := hu_conc.le_add_mul_of_hasDerivWithinAt (x := X) (y := ∑ i, y i)
      (Set.mem_Ici.mpr hX0) (Set.mem_Ici.mpr (Finset.sum_nonneg fun i _ => hy0 i))
      (hu_deriv X hX0).hasDerivWithinAt
    rwa [← Finset.sum_sub_distrib, Finset.mul_sum] at h1
  have hl_lb : ∑ i, (latency i (x i) * x i +
        (latency i (x i) + x i * latencyDeriv i (x i)) * (y i - x i)) ≤
      ∑ i, latency i (y i) * y i :=
    Finset.sum_le_sum fun i _ => by
      nlinarith [mul_le_mul_of_nonneg_right (hl.add_deriv_mul_le i (hx0 i) (hy0 i)) (hy0 i),
        mul_nonneg (hl.latencyDeriv_nonneg i (hx0 i)) (sq_nonneg (y i - x i))]
  have hsum_nonpos : ∑ i, (uDeriv X - latency i (x i) - x i * latencyDeriv i (x i)) *
      (y i - x i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => (hx0 i).eq_or_lt.elim
      (fun h0 => by
        have hi_le := hle i
        rw [← h0] at hi_le ⊢
        rw [sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hy0 i))
      fun hi => by
        rw [show uDeriv X - latency i (x i) - x i * latencyDeriv i (x i) = 0 by linarith [heq i hi],
          zero_mul]
  have hsplit : ∑ i, (uDeriv X - latency i (x i) - x i * latencyDeriv i (x i)) * (y i - x i) =
      (∑ i, uDeriv X * (y i - x i)) -
        ∑ i, (latency i (x i) + x i * latencyDeriv i (x i)) * (y i - x i) := by
    sum_ring
  rw [Finset.sum_add_distrib] at hl_lb
  simp only [elasticSocialSurplus]
  linarith

/-- First-order KKT sufficiency for an elastic social optimum: if `x ≥ 0` satisfies
`uDeriv (∑ j, x j) ≤ latency i (x i) + x i * latencyDeriv i (x i)` on all links with equality on
active links (`0 < x i`), then `x` maximizes `elasticSocialSurplus u latency`. -/
theorem isElasticSocialOptimum_of_kkt {Link : Type*} [Fintype Link]
    {u uDeriv uSecondDeriv : ℝ → ℝ} (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {x : Link → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hle : ∀ i, uDeriv (∑ j, x j) ≤ latency i (x i) + x i * latencyDeriv i (x i))
    (heq : ∀ i, 0 < x i → latency i (x i) + x i * latencyDeriv i (x i) = uDeriv (∑ j, x j)) :
    IsElasticSocialOptimum u latency x :=
  isElasticSocialOptimum_of_concave_kkt hu.concaveOn hu.hasDerivAt hl hx0 hle heq

/-- Coercivity from existence of an elastic social optimum: when `uDeriv 0 > 0`, every link `i`
admits `b > 0` with `uDeriv b ≤ latency i b`. -/
private theorem exists_deriv_le_latency_of_socialOptimum {Link : Type*} [Fintype Link]
    {u uDeriv uSecondDeriv : ℝ → ℝ} (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {xS : Link → ℝ} (hopt : IsElasticSocialOptimum u latency xS) (hu0_pos : 0 < uDeriv 0)
    (i : Link) :
    ∃ b : ℝ, 0 < b ∧ uDeriv b ≤ latency i b := by
  classical
  by_cases hlat_pos : ∃ t₁ : ℝ, 0 < t₁ ∧ 0 < latency i t₁
  · obtain ⟨t₁, ht₁, hlt₁⟩ := hlat_pos
    have hd₁ : 0 < latencyDeriv i t₁ := (hl.deriv_pos_of_latency_pos i ht₁.le hlt₁).2
    let b : ℝ := t₁ + uDeriv 0 / latencyDeriv i t₁
    have hb_pos : 0 < b := by positivity
    have htan := hl.add_deriv_mul_le i ht₁.le hb_pos.le
    have hmul : latencyDeriv i t₁ * (b - t₁) = uDeriv 0 := by
      simp only [b, add_sub_cancel_left, mul_div_cancel₀ _ hd₁.ne']
    exact ⟨b, hb_pos, by linarith [hu.deriv_le le_rfl hb_pos.le]⟩
  · push Not at hlat_pos
    have hlat_z : ∀ t, 0 ≤ t → latency i t = 0 := fun t ht =>
      ht.eq_or_lt.elim (fun h0 => h0 ▸ hl.zero_at_zero i)
        fun ht_pos => le_antisymm (hlat_pos t ht_pos) (hl.latency_nonneg i ht)
    by_cases hdec : ∃ c : ℝ, 0 < c ∧ uDeriv c < uDeriv 0
    · obtain ⟨c, hc_pos, huc_lt⟩ := hdec
      have hd2 : 0 < -uSecondDeriv c := by
        nlinarith [hu.deriv_le_add_secondDeriv_mul hc_pos.le le_rfl]
      let b : ℝ := c + uDeriv 0 / (-uSecondDeriv c)
      have hb_pos : 0 < b := by positivity
      have htan := hu.deriv_le_add_secondDeriv_mul hc_pos.le hb_pos.le
      have hmul : (-uSecondDeriv c) * (b - c) = uDeriv 0 := by
        simp only [b, add_sub_cancel_left, mul_div_cancel₀ _ hd2.ne']
      exact ⟨b, hb_pos, by rw [hlat_z b hb_pos.le]; linarith⟩
    · exfalso
      push Not at hdec
      let M : ℝ := elasticSocialSurplus u latency xS
      let b : ℝ := (max 0 M + 1) / uDeriv 0
      have hb_pos : 0 < b := div_pos (by positivity) hu0_pos
      have hud_eq : uDeriv b = uDeriv 0 :=
        le_antisymm (hu.deriv_le le_rfl hb_pos.le) (hdec b hb_pos)
      have hu_le_M : u b ≤ M := by
        let y : Link → ℝ := Function.update 0 i b
        have hy0 : ∀ k, 0 ≤ y k := fun k => by by_cases hki : k = i <;> simp [y, hki, hb_pos.le]
        have hsum_y : ∑ k, y k = b := by simp [y, Finset.sum_update_of_mem]
        have hlat_y : ∑ k, latency k (y k) * y k = 0 := Finset.sum_eq_zero fun k _ => by
          by_cases hki : k = i <;> simp [y, hki, hlat_z b hb_pos.le]
        simpa only [M, elasticSocialSurplus, hsum_y, hlat_y, sub_zero] using hopt.2 y hy0
      have hsub := hu.sub_mul_deriv_nonneg hb_pos.le
      rw [hud_eq, mul_div_cancel₀ _ hu0_pos.ne'] at hsub
      linarith [le_max_right 0 M]

/-- **Existence of an elastic priced Wardrop equilibrium** at any nonnegative price vector `p'`
whenever an elastic social optimum exists. -/
theorem exists_isElasticPricedWardrop_of_socialOptimum {Link : Type*} [Fintype Link]
    {u uDeriv uSecondDeriv : ℝ → ℝ} (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {xS : Link → ℝ} (hopt : IsElasticSocialOptimum u latency xS)
    (p' : Link → ℝ) (hp'0 : ∀ i, 0 ≤ p' i) :
    ∃ x', IsElasticPricedWardrop uDeriv latency p' x' := by
  by_cases hne : Nonempty Link
  · rcases le_or_gt (uDeriv 0) 0 with hu0_le | hu0_pos
    · refine ⟨0, fun _ => le_rfl, fun _ h => (lt_irrefl 0 h).elim, fun i => ?_⟩
      simp only [Pi.zero_apply, Finset.sum_const_zero, hl.zero_at_zero i, zero_add]
      exact hu0_le.trans (hp'0 i)
    choose b hb using exists_deriv_le_latency_of_socialOptimum hu hl hopt hu0_pos
    let B : ℝ := (∑ k, b k) + 1
    have hB_pos : 0 < B :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => (hb k).1.le) one_pos
    let termPot : Link → ℝ → ℝ := fun k w =>
      (∫ t in (0 : ℝ)..w, latency k (max 0 t)) + p' k * w
    have hterm_deriv : ∀ k w, HasDerivAt (termPot k) (latency k (max 0 w) + p' k) w := fun k w =>
      (MeasureTheory.hasDerivAt_integral_comp_max_zero (hl.continuousOn k) w).add
        (by simpa only [mul_one] using (hasDerivAt_id' w).const_mul (p' k))
    let uPot : ℝ → ℝ := fun w => ∫ t in (0 : ℝ)..w, uDeriv (max 0 t)
    have huPot_deriv : ∀ w, HasDerivAt uPot (uDeriv (max 0 w)) w :=
      MeasureTheory.hasDerivAt_integral_comp_max_zero hu.continuousOn_deriv
    let pot : (Link → ℝ) → ℝ := fun y => (∑ k, termPot k (y k)) - uPot (∑ k, y k)
    have hpot_cont : Continuous pot :=
      (continuous_finsetSum Finset.univ fun k _ =>
        (continuous_iff_continuousAt.mpr fun w => (hterm_deriv k w).continuousAt).comp
          (continuous_apply k)).sub
      ((continuous_iff_continuousAt.mpr fun w => (huPot_deriv w).continuousAt).comp
        (continuous_finsetSum Finset.univ fun k _ => continuous_apply k))
    obtain ⟨x', hx'Feas, hx'min⟩ := (isCompact_feasiblePricedFlows (d := B)).exists_isMinOn
      ⟨0, fun _ => le_rfl, by simp [hB_pos.le]⟩ hpot_cont.continuousOn
    let X : ℝ := ∑ k, x' k
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun k _ => hx'Feas.1 k
    have hdir : ∀ v : Link → ℝ, HasDerivAt (fun t : ℝ => pot (x' + t • v))
        (∑ k, (latency k (x' k) + p' k - uDeriv X) * v k) 0 := fun v => by
      have h1 : HasDerivAt (fun t : ℝ => ∑ k, termPot k (x' k + t * v k))
          (∑ k, (latency k (x' k) + p' k) * v k) 0 := HasDerivAt.fun_sum fun k _ => by
        simpa only [zero_mul, add_zero, one_mul, Function.comp_def, max_eq_right (hx'Feas.1 k)]
          using (hterm_deriv k (x' k + 0 * v k)).comp 0
            (((hasDerivAt_id' (0 : ℝ)).mul_const (v k)).const_add (x' k))
      have h2 : HasDerivAt (fun t : ℝ => uPot (X + t * ∑ k, v k)) (uDeriv X * ∑ k, v k) 0 := by
        simpa only [zero_mul, add_zero, one_mul, Function.comp_def, max_eq_right hX0] using
          (huPot_deriv (X + 0 * ∑ k, v k)).comp 0
            (((hasDerivAt_id' (0 : ℝ)).mul_const (∑ k, v k)).const_add X)
      have hfun : (fun t : ℝ => pot (x' + t • v)) =
          fun t => (∑ k, termPot k (x' k + t * v k)) - uPot (X + t * ∑ k, v k) := by
        ext t
        simp only [pot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, X]
      rw [hfun]
      convert h1.sub h2 using 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    obtain ⟨hswap, hact_le, hinc⟩ :=
      firstOrder_of_isMinOn_feasiblePricedFlow_of_hasDerivAt hx'Feas (fun y hy => hx'min hy) hdir
    have hall_ge : ∀ j, uDeriv X ≤ latency j (x' j) + p' j := by
      rcases hx'Feas.2.lt_or_eq with hlt_B | heq_B
      · exact fun j => by linarith [hinc hlt_B j]
      · obtain ⟨i₀, hi₀_gt⟩ : ∃ i₀, b i₀ < x' i₀ := by
          by_contra! hle_all
          have hsum_le : ∑ k, x' k ≤ ∑ k, b k := Finset.sum_le_sum fun k _ => hle_all k
          simp only [B] at heq_B
          linarith
        have hbi₀_le_X : b i₀ ≤ X := by
          have h1 := Finset.single_le_sum (fun k _ => (hb k).1.le) (Finset.mem_univ i₀)
          change ∑ k, x' k = B at heq_B
          simp only [B, X] at heq_B ⊢
          linarith
        have hi₀_ge : uDeriv X ≤ latency i₀ (x' i₀) + p' i₀ := by
          linarith [(hb i₀).2, hp'0 i₀, hu.deriv_le (hb i₀).1.le hbi₀_le_X,
            hl.latency_le i₀ (hb i₀).1.le hi₀_gt.le]
        exact fun j => by linarith [hswap i₀ j ((hb i₀).1.trans hi₀_gt)]
    exact ⟨x', hx'Feas.1, fun i hi => le_antisymm (by linarith [hact_le i hi]) (hall_ge i), hall_ge⟩
  · rw [not_nonempty_iff] at hne
    exact ⟨0, fun i => hne.elim i, fun i => hne.elim i, fun i => hne.elim i⟩

/-- One perturbation of link `i` in an elastic Oligopoly Equilibrium: if `x'` is nonnegative,
`latency i (x' i) ≤ c`, `uDeriv (∑ k, x' k) = c`, and every other link `k ≠ i` satisfies
`c ≤ latency k (x' k) + p k` with equality when `0 < x' k`, then pricing `i` at
`c - latency i (x' i)` yields an elastic Wardrop equilibrium, so
`(c - latency i (x' i)) * x' i ≤ p i * x i`. -/
private theorem IsElasticOligopolyEquilibrium.revenue_le_of_shift {Link : Type*} [Fintype Link]
    [DecidableEq Link] {uDeriv : ℝ → ℝ} {latency : Link → ℝ → ℝ} {p x : Link → ℝ}
    (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x) {i : Link} {c : ℝ} {x' : Link → ℝ}
    (hx'0 : ∀ k, 0 ≤ x' k) (hc_i : latency i (x' i) ≤ c) (hu_eq : uDeriv (∑ k, x' k) = c)
    (hcomp : ∀ k, k ≠ i → c ≤ latency k (x' k) + p k ∧
      (0 < x' k → latency k (x' k) + p k = c)) :
    (c - latency i (x' i)) * x' i ≤ p i * x i := by
  refine hoe.2.2 i (c - latency i (x' i)) x' (sub_nonneg.mpr hc_i)
    ⟨hx'0, fun k hxk => ?_, fun k => ?_⟩
  all_goals
    rw [hu_eq]
    by_cases hki : k = i
    · subst hki
      simp
    simp only [Function.update_of_ne hki]
  · exact (hcomp k hki).2 hxk
  · exact (hcomp k hki).1

/-- **Elastic downward-flow markup bound**: `x i * latencyDeriv i (x i) ≤ p i` at any elastic
Oligopoly Equilibrium. -/
theorem IsElasticOligopolyEquilibrium.mul_latencyDeriv_le_price {Link : Type*} [Fintype Link]
    [DecidableEq Link] {u uDeriv uSecondDeriv : ℝ → ℝ}
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x) (i : Link) :
    x i * latencyDeriv i (x i) ≤ p i := by
  rcases (hoe.2.1.1 i).eq_or_lt with hxi0 | hxi
  · rw [← hxi0, zero_mul]
    exact hoe.1 i
  let X : ℝ := ∑ k, x k
  have hX_ge_xi : x i ≤ X := Finset.single_le_sum (fun k _ => hoe.2.1.1 k) (Finset.mem_univ i)
  let cStar : ℝ := uDeriv X
  have hi_eff : latency i (x i) + p i = cStar := hoe.2.1.2.1 i hxi
  have hstay : ∀ k, cStar ≤ latency k (x k) + p k ∧ (0 < x k → latency k (x k) + p k = cStar) :=
    fun k => ⟨hoe.2.1.2.2 k, hoe.2.1.2.1 k⟩
  -- Subcase 1: `uDeriv` is flat immediately below `X`.
  by_cases hflat_u : ∃ δ₀, 0 < δ₀ ∧ δ₀ < x i ∧ uDeriv (X - δ₀) = cStar
  · obtain ⟨δ₀, hδ₀, hδ₀x, hud_flat⟩ := hflat_u
    refine mul_deriv_le_of_frequently (hl.hasDerivAt i (x i) hxi.le) (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ ⟨hδ0, hδδ₀⟩
    have hδx : δ < x i := hδδ₀.trans hδ₀x
    have hud_eq : uDeriv (X - δ) = cStar := le_antisymm
      (hud_flat ▸ hu.deriv_le (by linarith) (by linarith)) (hu.deriv_le (by linarith) (by linarith))
    have hbest := hoe.revenue_le_of_shift (i := i) (c := cStar)
      (x' := Function.update x i (x i - δ))
      (fun k => by
        simp only [Function.update_apply]
        split_ifs <;> linarith [hoe.2.1.1 k])
      (by
        simp only [Function.update_self]
        linarith [hl.latency_le i (by linarith) (show x i - δ ≤ x i by linarith), hoe.1 i])
      (by simpa only [X, sub_eq_add_neg, sum_update_add_eq] using hud_eq)
      (fun k hki => by simpa [hki] using hstay k)
    simp only [Function.update_self, ← hi_eff] at hbest
    exact div_mul_le_of_mul_le hδ0 (by nlinarith)
  -- Subcase 2: some tied competitor `q ≠ i` is flat above `x q`.
  let Q0 : Finset Link := Finset.univ.filter fun q => q ≠ i ∧ latency q (x q) + p q = cStar
  by_cases hflat_q : ∃ q ∈ Q0, ∃ δ₀ > 0, latency q (x q + δ₀) = latency q (x q)
  · obtain ⟨q, hqQ0, δ₀, hδ₀, hlat_flat⟩ := hflat_q
    obtain ⟨hqi, hq_cost⟩ := (Finset.mem_filter.mp hqQ0).2
    refine mul_deriv_le_of_frequently (hl.hasDerivAt i (x i) hxi.le) (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hxi hδ₀)] with δ ⟨hδ0, hδ⟩
    have hδx : δ < x i := hδ.trans_le (min_le_left _ _)
    have hδδ₀ : δ ≤ δ₀ := (hδ.trans_le (min_le_right _ _)).le
    have hlat_q : latency q (x q + δ) = latency q (x q) := le_antisymm
      (hlat_flat ▸ hl.latency_le q (by linarith [hoe.2.1.1 q]) (by linarith))
      (hl.latency_le q (hoe.2.1.1 q) (by linarith))
    have hbest := hoe.revenue_le_of_shift (i := i) (c := cStar)
      (x' := Function.update (Function.update x i (x i - δ)) q (x q + δ))
      (nonneg_update_sub_add hoe.2.1.1 hδ0.le hδx.le)
      (by
        simp only [Function.update_of_ne hqi.symm, Function.update_self]
        linarith [hl.latency_le i (by linarith) (show x i - δ ≤ x i by linarith), hoe.1 i])
      (by rw [Fintype.sum_update_sub_add_eq x hqi.symm δ])
      (fun k hki => by
        rcases eq_or_ne k q with rfl | hkq
        · simp only [Function.update_self, hlat_q]
          exact ⟨hq_cost.ge, fun _ => hq_cost⟩
        · simpa [hki, hkq] using hstay k)
    simp only [Function.update_of_ne hqi.symm, Function.update_self, ← hi_eff] at hbest
    exact div_mul_le_of_mul_le hδ0 (by nlinarith)
  -- Subcase 3: `uDeriv` strictly increases below `X` and every `q ∈ Q0` strictly increases above.
  push Not at hflat_u hflat_q
  refine mul_deriv_le_of_forall_pos_sub hxi (hl.hasDerivAt i (x i) hxi.le) fun η hη => ?_
  let B : ℝ := min η (x i) / 2
  have hB : 0 < B := half_pos (lt_min hη hxi)
  have hB_lt_xi : B < x i := (half_lt_self (lt_min hη hxi)).trans_le (min_le_right _ _)
  have hu_inc : 0 < uDeriv (X - B) - cStar := sub_pos.mpr
    ((hu.deriv_le (by linarith) (by linarith)).lt_of_ne (hflat_u B hB hB_lt_xi).symm)
  obtain ⟨b_Q, hb_Q, hadd⟩ := exists_add_steps_of_monotoneOn Q0 (fun q _ => hoe.2.1.1 q)
    (fun q _ => hl.monotoneOn q) (fun q _ => hl.continuousOn q)
    (fun q hq t ht => (hl.latency_le q (hoe.2.1.1 q) (by linarith)).lt_of_ne
      (hflat_q q hq t ht).symm) hB
  let remSet : Finset Link := Finset.univ.filter fun r => r ≠ i ∧ r ∉ Q0
  obtain ⟨b_rem, hb_rem, hrem_lt⟩ := exists_pos_lt_finset remSet
    (f := fun r => latency r (x r) + p r - cStar) fun r hr => sub_pos.mpr <|
      (hoe.2.1.2.2 r).lt_of_ne fun heq => (Finset.mem_filter.mp hr).2.2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.1, heq.symm⟩)
  let μ : ℝ := min (min (uDeriv (X - B) - cStar) b_Q) b_rem / 2
  have hμ0 : 0 < μ := half_pos (lt_min (lt_min hu_inc hb_Q) hb_rem)
  have hμlt : μ < min (min (uDeriv (X - B) - cStar) b_Q) b_rem :=
    half_lt_self (lt_min (lt_min hu_inc hb_Q) hb_rem)
  have hg_mono : MonotoneOn (fun t => uDeriv (X - t) - cStar) (Set.Icc 0 B) := fun a ha b hb hab =>
    sub_le_sub_right (hu.deriv_le (by linarith [hb.2, hB_lt_xi, hX_ge_xi]) (by linarith)) _
  have hg_cont : ContinuousOn (fun t => uDeriv (X - t) - cStar) (Set.Icc 0 B) :=
    (hu.continuousOn_deriv.comp (continuous_sub_left X).continuousOn fun t ht =>
      Set.mem_Ici.mpr (by linarith [ht.2, hB_lt_xi, hX_ge_xi])).sub continuousOn_const
  obtain ⟨step0, hstep0_pos, hstep0_le, hud_s0, _⟩ := exists_pos_step_eq_of_monotoneOn hB hμ0
    hg_mono hg_cont (by simp [cStar]) (hμlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  obtain ⟨step, hstep, hsum_lt⟩ :=
    hadd μ hμ0 (hμlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  let Δ : ℝ := step0 + ∑ q ∈ Q0, step q
  have hΔ0 : 0 < Δ :=
    add_pos_of_pos_of_nonneg hstep0_pos (Finset.sum_nonneg fun q hq => (hstep q hq).1.le)
  have hΔ_lt : Δ < min η (x i) := by
    simp only [Δ, B] at hstep0_le hsum_lt ⊢
    linarith
  have hΔx : Δ < x i := hΔ_lt.trans_le (min_le_right _ _)
  let x' : Link → ℝ := fun k =>
    if k = i then x i - Δ else if k ∈ Q0 then x k + step k else x k
  have hi_not_Q0 : i ∉ Q0 := fun hiQ => (Finset.mem_filter.mp hiQ).2.1 rfl
  have hx'sum : ∑ k, x' k = X - step0 := by
    have h1 : ∀ k, x' k = x k + ((if k = i then -Δ else 0) + if k ∈ Q0 then step k else 0) :=
      fun k => by
        by_cases hki : k = i
        · subst hki
          simp [x', hi_not_Q0, sub_eq_add_neg]
        · by_cases hkQ : k ∈ Q0 <;> simp [x', hki, hkQ]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_ite_mem, Finset.univ_inter, Δ, X]
    ring
  have hbest := hoe.revenue_le_of_shift (i := i) (c := cStar + μ) (x' := x')
    (fun k => by
      simp only [x']
      split_ifs with hk1 hk2
      · linarith
      · linarith [hoe.2.1.1 k, (hstep k hk2).1]
      · exact hoe.2.1.1 k)
    (by
      simp only [x', ↓reduceIte]
      linarith [hl.latency_le i (by linarith) (show x i - Δ ≤ x i by linarith), hoe.1 i])
    (by rw [hx'sum]; linarith)
    (fun k hki => by
      by_cases hkQ : k ∈ Q0
      · have heq : latency k (x' k) + p k = cStar + μ := by
          simp only [x', hki, hkQ, ↓reduceIte]
          linarith [(Finset.mem_filter.mp hkQ).2.2, (hstep k hkQ).2]
        exact ⟨heq.ge, fun _ => heq⟩
      · have hkr : k ∈ remSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hkQ⟩
        simp only [x', hki, hkQ, ↓reduceIte]
        exact ⟨by linarith [(hμlt.trans_le (min_le_right _ _)).trans (hrem_lt k hkr)],
          fun hxk => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hoe.2.1.2.1 k hxk⟩)
            hkQ⟩)
  simp only [x', ↓reduceIte, ← hi_eff] at hbest
  exact ⟨Δ, hΔ0, hΔ_lt.trans_le (min_le_left _ _), hΔx,
    div_mul_le_of_mul_le hΔ0 (by nlinarith [mul_nonneg hμ0.le (show 0 ≤ x i - Δ by linarith)])⟩

/-- If `0 < uDeriv (∑ k, x k)` at an elastic Oligopoly Equilibrium (with an elastic social
optimum), every link `j` earns strictly positive revenue `0 < p j * x j`. -/
private theorem IsElasticOligopolyEquilibrium.revenue_pos_of_uDeriv_pos {Link : Type*}
    [Fintype Link] [DecidableEq Link] {u uDeriv uSecondDeriv : ℝ → ℝ}
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS)
    (hK_pos : 0 < uDeriv (∑ k, x k)) (j : Link) :
    0 < p j * x j := by
  let K : ℝ := uDeriv (∑ k, x k)
  refine lt_of_le_of_ne (mul_nonneg (hoe.1 j) (hoe.2.1.1 j)) fun hzero_j => ?_
  let p' : ℝ := K / 2
  have hp'0 : ∀ k, 0 ≤ Function.update p j p' k := fun k => by
    simp only [Function.update_apply, p']
    split_ifs <;> linarith [hoe.1 k]
  obtain ⟨x', hw'⟩ := exists_isElasticPricedWardrop_of_socialOptimum hu hl hopt _ hp'0
  have hxj'_pos : 0 < x' j := by
    by_contra! hle0
    have hxj'0 : x' j = 0 := le_antisymm hle0 (hw'.1 j)
    have hud_le : uDeriv (∑ k, x' k) ≤ K / 2 := by
      simpa only [hxj'0, hl.zero_at_zero j, Function.update_self, p', zero_add] using hw'.2.2 j
    have hX_lt : ∑ k, x k < ∑ k, x' k := by
      by_contra! hge
      linarith [hu.deriv_le (Finset.sum_nonneg fun k _ => hw'.1 k) hge]
    have hle_each : ∀ q, x' q ≤ x q := fun q => (hw'.1 q).eq_or_lt.elim
      (fun h0 => h0 ▸ hoe.2.1.1 q) fun hxq => by
        have hqj : q ≠ j := fun heq => by
          subst heq
          linarith
        have hq_eff := hw'.2.1 q hxq
        simp only [Function.update_of_ne hqj] at hq_eff
        by_contra! hgt_q
        linarith [hoe.2.1.2.2 q, hl.latency_le q (hoe.2.1.1 q) hgt_q.le]
    have hsum_le : ∑ k, x' k ≤ ∑ k, x k := Finset.sum_le_sum fun k _ => hle_each k
    linarith
  have hbest := hoe.2.2 j p' x' (half_pos hK_pos).le hw'
  simp only [p', ← hzero_j] at hbest
  linarith [mul_pos (half_pos hK_pos) hxj'_pos]

/-- **Elastic zero-revenue OE optimality**: if `p i * x i = 0` on every link at an elastic Oligopoly
Equilibrium and an elastic social optimum exists, then `x` is an elastic social optimum. -/
theorem IsElasticOligopolyEquilibrium.isElasticSocialOptimum_of_forall_mul_eq_zero
    {Link : Type*} [Fintype Link] [DecidableEq Link] {u uDeriv uSecondDeriv : ℝ → ℝ}
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS) (hzero : ∀ i, p i * x i = 0) :
    IsElasticSocialOptimum u latency x := by
  by_cases hne : Nonempty Link
  · rcases le_or_gt (uDeriv 0) 0 with hu0_le | hu0_pos
    · refine ⟨hoe.2.1.1, fun y hy0 => ?_⟩
      have hY0 : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => hy0 i
      have huY : u (∑ i, y i) ≤ 0 := by
        have h1 := hu.le_add_deriv_mul le_rfl hY0
        rw [hu.zero_at_zero, sub_zero, zero_add] at h1
        exact h1.trans (mul_nonpos_of_nonpos_of_nonneg hu0_le hY0)
      have hlatY : 0 ≤ ∑ i, latency i (y i) * y i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hl.latency_nonneg i (hy0 i)) (hy0 i)
      have hsurpY : elasticSocialSurplus u latency y ≤ 0 := by
        simp only [elasticSocialSurplus]
        linarith
      exact hsurpY.trans (hoe.2.1.socialSurplus_nonneg hu hoe.1)
    have hlat_z : ∀ j, latency j (x j) = 0 := fun j =>
      (hl.latency_nonneg j (hoe.2.1.1 j)).eq_or_lt.elim Eq.symm fun hpos => by
        obtain ⟨hxj, hdj⟩ := hl.deriv_pos_of_latency_pos j (hoe.2.1.1 j) hpos
        linarith [mul_pos ((mul_pos hxj hdj).trans_le (hoe.mul_latencyDeriv_le_price hu hl j)) hxj,
          hzero j]
    have hmul_z : ∀ j, x j * latencyDeriv j (x j) = 0 := fun j =>
      (hoe.2.1.1 j).eq_or_lt.elim (fun h0 => by simp [← h0])
        fun hxj => by rw [(hl.latency_eq_zero_iff_deriv_eq_zero j hxj).mp (hlat_z j), mul_zero]
    obtain ⟨j₀, hxj₀⟩ : ∃ j₀, 0 < x j₀ := by
      by_contra! hall
      have hsum0 : ∑ k, x k = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (hoe.2.1.1 k)
      obtain ⟨i₀⟩ := hne
      linarith [hoe.revenue_pos_of_uDeriv_pos hu hl hopt (hsum0 ▸ hu0_pos) i₀, hzero i₀]
    have hpj₀ : p j₀ = 0 := (mul_eq_zero.mp (hzero j₀)).resolve_right hxj₀.ne'
    have hud_zero : uDeriv (∑ k, x k) = 0 := by linarith [hoe.2.1.2.1 j₀ hxj₀, hlat_z j₀]
    exact isElasticSocialOptimum_of_kkt hu hl hoe.2.1.1
      (fun i => by rw [hud_zero, hlat_z i, hmul_z i, add_zero])
      (fun i _ => by rw [hud_zero, hlat_z i, hmul_z i, add_zero])
  · rw [not_nonempty_iff] at hne
    exact ⟨hoe.2.1.1, fun y _ => by simp [elasticSocialSurplus]⟩

/-- **Interior positivity for elastic Oligopoly Equilibria**: if some link has `0 < p i₀ * x i₀` and
an elastic social optimum exists, then `0 < p j` and `0 < x j` on **every** link `j`. -/
theorem IsElasticOligopolyEquilibrium.price_pos_and_flow_pos {Link : Type*} [Fintype Link]
    [DecidableEq Link] {u uDeriv uSecondDeriv : ℝ → ℝ}
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) (j : Link) :
    0 < p j ∧ 0 < x j := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hpi₀ : 0 < p i₀ := pos_of_mul_pos_left hi₀ (hoe.2.1.1 i₀)
  have hxi₀ : 0 < x i₀ := pos_of_mul_pos_right hi₀ (hoe.1 i₀)
  have hK_pos : 0 < uDeriv (∑ k, x k) := by
    linarith [hoe.2.1.2.1 i₀ hxi₀, hl.latency_nonneg i₀ hxi₀.le]
  have hprod := hoe.revenue_pos_of_uDeriv_pos hu hl hopt hK_pos j
  exact ⟨pos_of_mul_pos_left hprod (hoe.2.1.1 j), pos_of_mul_pos_right hprod (hoe.1 j)⟩

/-- **Elastic zero-derivative competitor markup bound**: if `0 < p k * x k` on some link and some
competitor `q ≠ i` has `latencyDeriv q (x q) = 0`, then `p i = x i * latencyDeriv i (x i)`. -/
theorem IsElasticOligopolyEquilibrium.price_eq_mul_deriv_of_comp_deriv_zero {Link : Type*}
    [Fintype Link] [DecidableEq Link] {u uDeriv uSecondDeriv : ℝ → ℝ}
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) {i q : Link}
    (hqi : q ≠ i) (hq_deriv : latencyDeriv q (x q) = 0) :
    p i = x i * latencyDeriv i (x i) := by
  refine le_antisymm ?_ (hoe.mul_latencyDeriv_le_price hu hl i)
  have hxpos : ∀ k, 0 < x k := fun k => (hoe.price_pos_and_flow_pos hu hl hopt hpos k).2
  obtain ⟨hpi, hxi⟩ := hoe.price_pos_and_flow_pos hu hl hopt hpos i
  have hlat_q0 : latency q (x q) = 0 :=
    (hl.latency_eq_zero_iff_deriv_eq_zero q (hxpos q)).mpr hq_deriv
  let K : ℝ := uDeriv (∑ k, x k)
  have hi_eff : latency i (x i) + p i = K := hoe.2.1.2.1 i hxi
  have hq_eff : latency q (x q) + p q = K := hoe.2.1.2.1 q (hxpos q)
  have hp_le : p i ≤ x i * latencyDeriv i (x i) + 0 := by
    refine le_mul_deriv_add_of_forall_pos_add (hl.hasDerivAt i (x i) hxi.le) fun ε η hε hη => ?_
    obtain ⟨δ, hδ0, hδη, hδxq, hlat_i_lt, hlat_q_sub⟩ :=
      hl.exists_zero_swap_step (K := K) i hxi.le (hxpos q) hlat_q0 (by linarith) hη
    have hbest := hoe.revenue_le_of_shift (i := i) (c := K)
      (x' := Function.update (Function.update x q (x q - δ)) i (x i + δ))
      (nonneg_update_sub_add hoe.2.1.1 hδ0.le hδxq.le)
      (by simpa using hlat_i_lt.le)
      (by rw [Fintype.sum_update_sub_add_eq x hqi δ])
      (fun k hki => by
        have heq : latency k (Function.update (Function.update x q (x q - δ)) i (x i + δ) k) +
            p k = K := by
          rcases eq_or_ne k q with rfl | hkq
          · simp only [Function.update_of_ne hqi, Function.update_self, hlat_q_sub]
            linarith
          · simp only [Function.update_of_ne hki, Function.update_of_ne hkq]
            exact hoe.2.1.2.1 k (hxpos k)
        exact ⟨heq.ge, fun _ => heq⟩)
    simp only [Function.update_self, ← hi_eff] at hbest
    exact ⟨δ, hδ0, hδη, (zero_add ε).symm ▸ le_div_mul_add_of_mul_le hδ0 hε.le (by nlinarith)⟩
  linarith

/-- **Elastic positive-derivative competitor markup bound**: when every competitor `q ≠ i` has
`0 < latencyDeriv q (x q)`,
`(p i - x i * latencyDeriv i (x i)) * (1 + (-uSecondDeriv X) * ∑ q ∈ univ.erase i,
(latencyDeriv q (x q))⁻¹) ≤ (-uSecondDeriv X) * x i` (where `X = ∑ k, x k`). -/
theorem IsElasticOligopolyEquilibrium.price_sub_mul_deriv_le_elastic {Link : Type*} [Fintype Link]
    [DecidableEq Link] {u uDeriv uSecondDeriv : ℝ → ℝ}
    (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS)
    (hpos : ∃ i₀, 0 < p i₀ * x i₀) (i : Link)
    (hcomp_pos : ∀ q, q ≠ i → 0 < latencyDeriv q (x q)) :
    (p i - x i * latencyDeriv i (x i)) *
      (1 + (-uSecondDeriv (∑ k, x k)) *
        ∑ q ∈ Finset.univ.erase i, (latencyDeriv q (x q))⁻¹) ≤
      (-uSecondDeriv (∑ k, x k)) * x i := by
  obtain ⟨hpi, hxi⟩ := hoe.price_pos_and_flow_pos hu hl hopt hpos i
  have hxpos : ∀ q, 0 < x q := fun q => (hoe.price_pos_and_flow_pos hu hl hopt hpos q).2
  let X : ℝ := ∑ k, x k
  have hX_pos : 0 < X :=
    hxi.trans_le (Finset.single_le_sum (fun k _ => hoe.2.1.1 k) (Finset.mem_univ i))
  let cStar : ℝ := uDeriv X
  have hi_eff : latency i (x i) + p i = cStar := hoe.2.1.2.1 i hxi
  let U2 : ℝ := -uSecondDeriv X
  have hU2_nn : 0 ≤ U2 := by
    simp only [U2]
    linarith [hu.secondDeriv_nonpos hX_pos.le]
  let compSet : Finset Link := Finset.univ.erase i
  let Sinv : ℝ := ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹
  have hSinv_nn : 0 ≤ Sinv := Finset.sum_nonneg fun q hq =>
    inv_nonneg.mpr (hcomp_pos q (Finset.mem_erase.mp hq).1).le
  have hdenom_pos : 0 < 1 + U2 * Sinv := by positivity
  suffices hub : p i ≤ x i * latencyDeriv i (x i) + (U2 * x i) / (1 + U2 * Sinv) by
    exact (le_div_iff₀ hdenom_pos).mp (by linarith)
  -- Subcase 1: `uDeriv` is flat immediately above `X`.
  by_cases hflat_u : ∃ δ₀ > 0, uDeriv (X + δ₀) = cStar
  · obtain ⟨δ₀, hδ₀, hud_flat⟩ := hflat_u
    have hp_le0 : p i ≤ x i * latencyDeriv i (x i) + 0 := by
      refine le_mul_deriv_add_of_forall_pos_add (hl.hasDerivAt i (x i) hxi.le) fun ε η hε hη => ?_
      obtain ⟨δ, hδ0, hδη, hδδ₀, hlat_lt⟩ :=
        hl.exists_step_lt i hxi.le hδ₀ (show latency i (x i) < cStar by linarith) hη
      have hud_eq : uDeriv (X + δ) = cStar := le_antisymm
        (hu.deriv_le hX_pos.le (by linarith)) (hud_flat ▸ hu.deriv_le (by linarith) (by linarith))
      have hbest := hoe.revenue_le_of_shift (i := i) (c := cStar)
        (x' := Function.update x i (x i + δ))
        (fun k => by
          simp only [Function.update_apply]
          split_ifs <;> linarith [hoe.2.1.1 k])
        (by simpa using hlat_lt.le) (by rwa [sum_update_add_eq])
        (fun k hki => by
          simp only [Function.update_of_ne hki]
          exact ⟨hoe.2.1.2.2 k, fun _ => hoe.2.1.2.1 k (hxpos k)⟩)
      simp only [Function.update_self, ← hi_eff] at hbest
      exact ⟨δ, hδ0, hδη, (zero_add ε).symm ▸ le_div_mul_add_of_mul_le hδ0 hε.le (by nlinarith)⟩
    linarith [div_nonneg (mul_nonneg hU2_nn hxi.le) hdenom_pos.le]
  -- Subcase 2: `uDeriv` strictly decreases above `X`.
  push Not at hflat_u
  refine le_mul_deriv_add_of_forall_pos_add (hl.hasDerivAt i (x i) hxi.le) fun ε η hε hη => ?_
  let δ' : ℝ := ε / (2 * x i + 1)
  have hδ'_pos : 0 < δ' := div_pos hε (by positivity)
  have hU2d_pos : 0 < U2 + δ' := by linarith
  have hfrac_close : ((U2 + δ') * x i) / (1 + (U2 + δ') * Sinv) ≤
      (U2 * x i) / (1 + U2 * Sinv) + ε / 2 := by
    have hd1 : 0 < 1 + (U2 + δ') * Sinv := by positivity
    have hdiff : ((U2 + δ') * x i) / (1 + (U2 + δ') * Sinv) -
        (U2 * x i) / (1 + U2 * Sinv) =
        (δ' * x i) / ((1 + (U2 + δ') * Sinv) * (1 + U2 * Sinv)) := by
      field_simp
      ring
    have hle1 : (δ' * x i) / ((1 + (U2 + δ') * Sinv) * (1 + U2 * Sinv)) ≤ δ' * x i :=
      div_le_self (mul_nonneg hδ'_pos.le hxi.le) (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (mul_nonneg hU2d_pos.le hSinv_nn))
        (le_add_of_nonneg_right (mul_nonneg hU2_nn hSinv_nn)))
    have hle2 : δ' * x i ≤ ε / 2 := by
      simp only [δ']
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith
  obtain ⟨η₁, hη₁, hlt_i⟩ :=
    hl.exists_radius_add_lt i hxi.le (by linarith : latency i (x i) < latency i (x i) + p i / 2)
  let B : ℝ := min η η₁ / 2
  have hB : 0 < B := half_pos (lt_min hη hη₁)
  obtain ⟨b_u, hb_u, hu_step⟩ := hu.exists_add_step_of_strictAnti_deriv hX_pos.le hflat_u hδ'_pos hB
  obtain ⟨b_sub, hb_sub, hsub⟩ := hl.exists_sub_steps_of_deriv_pos compSet (fun q _ => hxpos q)
    (fun q hq => hcomp_pos q (Finset.mem_erase.mp hq).1) hB
  let μ : ℝ := min (min b_u b_sub) (min (p i / 4) (ε / 2)) / 2
  have hμ0 : 0 < μ :=
    half_pos (lt_min (lt_min hb_u hb_sub) (lt_min (by positivity) (by positivity)))
  have hμlt : μ < min (min b_u b_sub) (min (p i / 4) (ε / 2)) :=
    half_lt_self (lt_min (lt_min hb_u hb_sub) (lt_min (by positivity) (by positivity)))
  obtain ⟨step0, hstep0_pos, hstep0_le, hud_s0, hstep0_ge⟩ :=
    hu_step μ hμ0 (hμlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨step, hstep, hsum_lt, hsum_ge⟩ :=
    hsub μ hμ0 (hμlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  let Δ : ℝ := step0 + ∑ q ∈ compSet, step q
  have hΔ0 : 0 < Δ :=
    add_pos_of_pos_of_nonneg hstep0_pos (Finset.sum_nonneg fun q hq => (hstep q hq).1.le)
  have hΔ_lt : Δ < min η η₁ := by
    simp only [Δ, B] at hstep0_le hsum_lt ⊢
    linarith
  have hlat_i_inc : latency i (x i + Δ) < latency i (x i) + p i / 2 :=
    hlt_i Δ hΔ0 (hΔ_lt.trans_le (min_le_right _ _))
  have hμ_pi4 : μ ≤ p i / 4 := hμlt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ_ε2 : μ < ε / 2 := hμlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let x' : Link → ℝ := Function.update (fun k => x k - step k) i (x i + Δ)
  have hx'sum : ∑ k, x' k = X + step0 := by
    simp only [x', X, Δ, compSet, Finset.sum_update_of_mem (Finset.mem_univ i),
      Finset.sdiff_singleton_eq_erase, Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ x (Finset.mem_univ i)]
    ring
  have hbest := hoe.revenue_le_of_shift (i := i) (c := cStar - μ) (x' := x')
    (fun k => by
      rcases eq_or_ne k i with rfl | hki
      · simp only [x', Function.update_self]
        linarith
      · simp only [x', Function.update_of_ne hki]
        linarith [(hstep k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)).2.1])
    (by simp only [x', Function.update_self, ← hi_eff]; linarith)
    (by rw [hx'sum]; linarith)
    (fun k hki => by
      have heq : latency k (x' k) + p k = cStar - μ := by
        simp only [x', Function.update_of_ne hki]
        linarith [hoe.2.1.2.1 k (hxpos k),
          (hstep k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)).2.2]
      exact ⟨heq.ge, fun _ => heq⟩)
  simp only [x', Function.update_self, ← hi_eff] at hbest
  have hμxi : μ * x i ≤ (((U2 + δ') * x i) / (1 + (U2 + δ') * Sinv)) * Δ := by
    have hΔ_ge : μ * ((U2 + δ')⁻¹ + Sinv) ≤ Δ := by
      simp only [Δ, U2]
      linarith
    have hid_inv : ((U2 + δ')⁻¹ + Sinv) * (U2 + δ') = 1 + (U2 + δ') * Sinv := by
      field_simp [hU2d_pos.ne']
    rw [div_mul_eq_mul_div ((U2 + δ') * x i),
      le_div_iff₀ (by positivity : 0 < 1 + (U2 + δ') * Sinv), ← hid_inv]
    nlinarith [mul_le_mul_of_nonneg_right hΔ_ge (by positivity : (0 : ℝ) ≤ (U2 + δ') * x i)]
  refine ⟨Δ, hΔ0, hΔ_lt.trans_le (min_le_left _ _), ?_⟩
  rw [div_mul_eq_mul_div]
  have hdiv : p i - ((U2 * x i) / (1 + U2 * Sinv) + ε) ≤
      (latency i (x i + Δ) - latency i (x i)) * (x i + Δ) / Δ :=
    (le_div_iff₀ hΔ0).2 (by nlinarith)
  linarith

/-- **Ozdaglar `2 / 3` Elastic-Traffic Oligopoly Efficiency Bound** ([Ozdaglar and Srikant,
Theorem 22.4, p. 585][OzdaglarSrikant2007]; [Ozdaglar2008]): on any parallel-link network where each
link is owned by an independent provider, if latencies satisfy `SmoothConvexLatencies` and aggregate
user utility `u` satisfies `SmoothConcaveMarginalUtility`, then for every pure-strategy elastic
Oligopoly Equilibrium `(p, x)` and every elastic social optimum `xS`,
`2 * elasticSocialSurplus u latency xS ≤ 3 * elasticSocialSurplus u latency x`. -/
theorem elastic_oligopoly_surplus_two_thirds {Link : Type*} [Fintype Link] [DecidableEq Link]
    {u uDeriv uSecondDeriv : ℝ → ℝ} (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS) :
    2 * elasticSocialSurplus u latency xS ≤ 3 * elasticSocialSurplus u latency x := by
  by_cases hne : Nonempty Link
  · have of_opt (hx_opt : IsElasticSocialOptimum u latency x) :
        2 * elasticSocialSurplus u latency xS ≤ 3 * elasticSocialSurplus u latency x := by
      linarith [hx_opt.2 xS hopt.1, hoe.2.1.socialSurplus_nonneg hu hoe.1]
    by_cases hpos : ∃ i₀, 0 < p i₀ * x i₀
    · have hall_pos := hoe.price_pos_and_flow_pos hu hl hopt hpos
      let X : ℝ := ∑ k, x k
      let U1 : ℝ := uDeriv X
      let U2 : ℝ := -uSecondDeriv X
      have hX0 : 0 ≤ X := Finset.sum_nonneg fun k _ => hoe.2.1.1 k
      have hU2_nn : 0 ≤ U2 := by
        simp only [U2]
        linarith [hu.secondDeriv_nonpos hX0]
      let mc : Link → ℝ := fun k => latency k (x k) + x k * latencyDeriv k (x k)
      obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ mc Finset.univ_nonempty
      let m : ℝ := mc i₀
      have hm0 : 0 ≤ m := add_nonneg (hl.latency_nonneg i₀ (hoe.2.1.1 i₀))
        (mul_nonneg (hoe.2.1.1 i₀) (hl.latencyDeriv_nonneg i₀ (hoe.2.1.1 i₀)))
      have heff_all : ∀ k, latency k (x k) + p k = U1 := fun k => hoe.2.1.2.1 k (hall_pos k).2
      have hmc_le : ∀ k, mc k ≤ U1 := fun k => by
        rw [← heff_all k]
        linarith [hoe.mul_latencyDeriv_le_price hu hl k]
      let dU : ℝ := U1 - m
      have hdU0 : 0 ≤ dU := sub_nonneg.mpr (hmc_le i₀)
      have of_eq (hdU_z : U1 = m) :
          2 * elasticSocialSurplus u latency xS ≤ 3 * elasticSocialSurplus u latency x := by
        have hmc_eq : ∀ k, mc k = U1 := fun k =>
          le_antisymm (hmc_le k) (hdU_z ▸ hi₀_min k (Finset.mem_univ k))
        exact of_opt (isElasticSocialOptimum_of_kkt hu hl hoe.2.1.1
          (fun k => (hmc_eq k).ge) (fun k _ => hmc_eq k))
      by_cases hcomp_z : ∃ q, q ≠ i₀ ∧ latencyDeriv q (x q) = 0
      · obtain ⟨q, hqi₀, hq_z⟩ := hcomp_z
        exact of_eq (by
          simp only [U1, ← heff_all i₀, m, mc,
            hoe.price_eq_mul_deriv_of_comp_deriv_zero hu hl hopt hpos hqi₀ hq_z])
      push Not at hcomp_z
      have hcomp_pos : ∀ q, q ≠ i₀ → 0 < latencyDeriv q (x q) := fun q hq =>
        lt_of_le_of_ne (hl.latencyDeriv_nonneg q (hoe.2.1.1 q)) (Ne.symm (hcomp_z q hq))
      have hmarkup := hoe.price_sub_mul_deriv_le_elastic hu hl hopt hpos i₀ hcomp_pos
      have hdU_eq_diff : dU = p i₀ - x i₀ * latencyDeriv i₀ (x i₀) := by
        simp only [dU, ← heff_all i₀, m, mc]
        ring
      rcases hU2_nn.eq_or_lt with hU2_z | hU2_pos
      · change (p i₀ - x i₀ * latencyDeriv i₀ (x i₀)) *
          (1 + U2 * ∑ q ∈ Finset.univ.erase i₀, (latencyDeriv q (x q))⁻¹) ≤ U2 * x i₀ at hmarkup
        rw [← hU2_z, zero_mul, add_zero, zero_mul, ← hdU_eq_diff, mul_one] at hmarkup
        exact of_eq (le_antisymm (sub_nonpos.mp hmarkup) (hmc_le i₀))
      · let Δu : ℝ := u X - U1 * X
        have hΔu_nn : 0 ≤ Δu := hu.sub_mul_deriv_nonneg hX0
        have hsplit (z : Link → ℝ) : elasticSocialSurplus u latency z =
            (u (∑ k, z k) - m * ∑ k, z k) + ∑ k, (m * z k - z k * latency k (z k)) := by
          sum_ring [elasticSocialSurplus]
        have hxS_env : elasticSocialSurplus u latency xS ≤
            Δu + dU * X + dU ^ 2 / (2 * U2) +
              ∑ k, linkSurplusEnvelope m (latency k (x k))
                (x k * latencyDeriv k (x k)) (latencyDeriv k (x k)) := by
          rw [hsplit xS]
          have hYS0 : 0 ≤ ∑ k, xS k := Finset.sum_nonneg fun k _ => hopt.1 k
          have hu_env := hu.le_envelope_upper hX0 hYS0 (hmc_le i₀) hU2_pos
          have hl_env := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
            linkSurplusEnvelope_ge hl k (hoe.2.1.1 k) (hopt.1 k) hm0 (hi₀_min k (Finset.mem_univ k))
          linarith
        have hx_decomp : elasticSocialSurplus u latency x =
            Δu + dU * X + ∑ k, (m * x k - x k * latency k (x k)) := by
          rw [hsplit x]
          simp only [Δu, dU, U1, X]
          ring
        let compSet : Finset Link := Finset.univ.erase i₀
        have hxi₀_lb : dU / U2 + dU * ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹ ≤ x i₀ := by
          change (p i₀ - x i₀ * latencyDeriv i₀ (x i₀)) *
            (1 + U2 * ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹) ≤ U2 * x i₀ at hmarkup
          rw [← hdU_eq_diff] at hmarkup
          rw [div_add' _ _ _ hU2_pos.ne', div_le_iff₀ hU2_pos]
          linarith
        have hdU_budget : ∑ q ∈ compSet, (dU ^ 2 / latencyDeriv q (x q) + dU * x q) ≤
            dU * X - dU ^ 2 / U2 := by
          have hlhs : dU * (dU / U2 + dU * ∑ q ∈ compSet, (latencyDeriv q (x q))⁻¹) =
              dU ^ 2 / U2 + ∑ q ∈ compSet, dU ^ 2 / latencyDeriv q (x q) := by
            sum_ring
          have hX_split : X = x i₀ + ∑ q ∈ compSet, x q :=
            (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)).symm
          rw [hX_split, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
          linarith [mul_le_mul_of_nonneg_left hxi₀_lb hdU0]
        have hsum_bound := sum_linkSurplusEnvelope_bound (dU := dU) hl hoe.2.1.1 hm0
          (by norm_num : (2 : ℝ) ≤ 5) compSet (fun k => hi₀_min k (Finset.mem_univ k))
          (fun k hk => by
            have hki : k = i₀ := by simpa [compSet] using hk
            subst hki
            rfl)
          (fun q hq => hcomp_pos q (Finset.mem_erase.mp hq).1)
          (fun q _ => by linarith [hmc_le q])
        have h2U2 : 2 * (dU ^ 2 / (2 * U2)) = dU ^ 2 / U2 := by
          rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
        linarith
    · push Not at hpos
      exact of_opt (hoe.isElasticSocialOptimum_of_forall_mul_eq_zero hu hl hopt fun i =>
        le_antisymm (hpos i) (mul_nonneg (hoe.1 i) (hoe.2.1.1 i)))
  · rw [not_nonempty_iff] at hne
    simp [elasticSocialSurplus, hu.zero_at_zero]

/-- Ratio form of **Theorem 22.4** ([Ozdaglar and Srikant, Theorem 22.4,
p. 585][OzdaglarSrikant2007]): `2 / 3 ≤ S_u(x) / S_u(xS)` when `0 < S_u(xS)`. -/
theorem elastic_oligopoly_efficiency_ge_two_thirds {Link : Type*} [Fintype Link] [DecidableEq Link]
    {u uDeriv uSecondDeriv : ℝ → ℝ} (hu : SmoothConcaveMarginalUtility u uDeriv uSecondDeriv)
    {latency latencyDeriv : Link → ℝ → ℝ} (hl : SmoothConvexLatencies latency latencyDeriv)
    {p x xS : Link → ℝ} (hoe : IsElasticOligopolyEquilibrium uDeriv latency p x)
    (hopt : IsElasticSocialOptimum u latency xS)
    (hpos : 0 < elasticSocialSurplus u latency xS) :
    (2 : ℝ) / 3 ≤ elasticSocialSurplus u latency x / elasticSocialSurplus u latency xS := by
  rw [div_le_div_iff₀ (by positivity) hpos]
  linarith [elastic_oligopoly_surplus_two_thirds hu hl hoe hopt]

end ElasticTraffic

end Cslib.GameTheory
