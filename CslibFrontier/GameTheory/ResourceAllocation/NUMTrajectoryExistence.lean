/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax
public import CslibFrontier.GameTheory.ResourceAllocation.ProjectedEuler.CompactSelection
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global trajectory existence and uniqueness for projected dual congestion control

This module closes the Carathéodory trajectory well-posedness gap for Section 22.1 of
[OzdaglarSrikant2007] (pp. 575–578; Eqs. (22.13)–(22.15) and (22.21)), building on the shared
projected Euler existence and monotonicity engine in `ProjectedEuler.Basic` and
`ProjectedEuler.CompactSelection`:

1. **Clamped myopic rate map**: `clampedMyopicRate` constructs a continuous bounded myopic rate
   response on `[0, X]` for any strictly concave admissible utility, with first-order variational
   inequality (`utility_sub_clampedMyopicRate_le`) and rate-uniqueness at equal route prices
   (`myopic_rate_eq_of_routePrice_eq`).
2. **Wireline fixed-bid and myopic global existence, uniqueness, and unconditional convergence**:
   * **Fixed bids** (`x_r = w_r / q_r`, Eqs. (22.13)–(22.14)):
     `NetworkUtilityModel.exists_isDualPriceTrajectory_of_fixedBids`,
     `IsDualPriceTrajectory.eqOn_of_fixedBids`, and
     `exists_isDualPriceTrajectory_tendsto_of_fixedBids` yield unconditional global existence,
     uniqueness, and convergence on `[0, ∞)` from every nonnegative initial price `p₀` with
     strictly positive route prices `0 < M.routePrice p₀ r`.
   * **Myopic rate control** (`U'_r(x_r) ≤ q_r` with equality at `0 < x_r`, Eqs. (22.13), (22.15)):
     using `clampedMyopicRate` and the shared route-price barrier
     `NetworkUtilityModel.routePrice_ge_of_clampedMyopic`,
     `NetworkUtilityModel.exists_isDualPriceTrajectory_of_myopic`,
     `IsDualPriceTrajectory.eqOn_of_myopic`, and
     `exists_isDualPriceTrajectory_tendsto_of_myopic` yield unconditional global existence,
     uniqueness, and convergence for arbitrary strictly concave admissible utilities without
     requiring strong concavity or Lipschitz inverse demand.

## Main definitions

* `Cslib.GameTheory.clampedMyopicRate`: bounded continuous myopic rate response on `[0, X]` for a
  strictly concave admissible utility.

## Main results

* `Cslib.GameTheory.NetworkUtilityModel.exists_isDualPriceTrajectory_of_fixedBids`,
  `IsDualPriceTrajectory.eqOn_of_fixedBids`,
  `exists_isDualPriceTrajectory_tendsto_of_fixedBids`: unconditional fixed-bid well-posedness and
  convergence ([OzdaglarSrikant2007], §22.1, Eqs. (22.13)–(22.14), pp. 575–576).
* `Cslib.GameTheory.NetworkUtilityModel.exists_isDualPriceTrajectory_of_myopic`,
  `IsDualPriceTrajectory.eqOn_of_myopic`,
  `exists_isDualPriceTrajectory_tendsto_of_myopic`: unconditional myopic well-posedness and
  convergence ([OzdaglarSrikant2007], §22.1, Eqs. (22.13), (22.15), pp. 575–576).

## References

* [OzdaglarSrikant2007]
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Clamped myopic rate map for strictly concave admissible utilities -/

open Classical in
/-- Bounded myopic rate response on `[0, X]` for a strictly concave admissible utility `u`:
* returns `0` when `derivWithin u (Ici 0) 0 ≤ q`,
* returns `X` when `q ≤ derivWithin u (Ici 0) X`, and
* returns the unique `x ∈ [0, X]` solving `derivWithin u (Ici 0) x = q` otherwise. -/
noncomputable def clampedMyopicRate (u : ℝ → ℝ) (X q : ℝ) : ℝ :=
  if derivWithin u (Ici 0) 0 ≤ q then 0
  else if q ≤ derivWithin u (Ici 0) X then X
  else if h : ∃ x ∈ Icc (0 : ℝ) X, derivWithin u (Ici 0) x = q then Classical.choose h else 0

theorem clampedMyopicRate_spec {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {X : ℝ} (hX : 0 ≤ X) (q : ℝ) :
    let x := clampedMyopicRate u X q
    x ∈ Icc (0 : ℝ) X ∧
    derivWithin u (Ici 0) x = max (derivWithin u (Ici 0) X) (min q (derivWithin u (Ici 0) 0)) := by
  classical
  have hcont : ContinuousOn (derivWithin u (Ici 0)) (Icc 0 X) :=
    hu.continuousOn_derivWithin.mono Icc_subset_Ici_self
  have hle_end : derivWithin u (Ici 0) X ≤ derivWithin u (Ici 0) 0 :=
    hu.derivWithin_antitoneOn le_rfl hX hX
  dsimp only [clampedMyopicRate]
  split_ifs with hhi hlo hex
  · refine ⟨⟨le_rfl, hX⟩, ?_⟩
    rw [min_eq_right hhi, max_eq_right hle_end]
  · refine ⟨⟨hX, le_rfl⟩, ?_⟩
    rw [min_eq_left (not_le.mp hhi).le, max_eq_left hlo]
  · obtain ⟨hmem, heq⟩ := Classical.choose_spec hex
    refine ⟨hmem, ?_⟩
    rw [heq, min_eq_left (not_le.mp hhi).le, max_eq_right (not_le.mp hlo).le]
  · exfalso
    exact hex (intermediate_value_Icc' hX hcont ⟨(not_le.mp hlo).le, (not_le.mp hhi).le⟩)

theorem continuous_clampedMyopicRate {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    (hstrict : StrictConcaveOn ℝ (Ici 0) u) {X : ℝ} (hX : 0 ≤ X) :
    Continuous (clampedMyopicRate u X) := by
  have hanti := hstrict.strictAntiOn_derivWithin hu.differentiableOn
  rw [Metric.continuous_iff]
  intro q ε hε
  obtain ⟨η, hη_pos, hmod⟩ := uniform_modulus_of_strictAntiOn hanti hX hε
  refine ⟨η, hη_pos, fun q' hq' => ?_⟩
  rw [Real.dist_eq] at hq' ⊢
  obtain ⟨hmem, heq⟩ := clampedMyopicRate_spec hu hX q
  obtain ⟨hmem', heq'⟩ := clampedMyopicRate_spec hu hX q'
  have hclamp_lip : ∀ a b lo hi : ℝ,
      |max lo (min a hi) - max lo (min b hi)| ≤ |a - b| := fun a b lo hi =>
    calc |max lo (min a hi) - max lo (min b hi)|
        ≤ max |lo - lo| |min a hi - min b hi| := abs_max_sub_max_le_max lo (min a hi) lo (min b hi)
      _ = |min a hi - min b hi| := by simp
      _ ≤ max |a - b| |hi - hi| := abs_min_sub_min_le_max a hi b hi
      _ = |a - b| := by simp
  have hg_lt : |derivWithin u (Ici 0) (clampedMyopicRate u X q') -
      derivWithin u (Ici 0) (clampedMyopicRate u X q)| < η := by
    rw [heq', heq]
    exact (hclamp_lip q' q _ _).trans_lt hq'
  exact hmod _ hmem' _ hmem hg_lt

theorem clampedMyopicRate_eq_cap_of_lt {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {X q : ℝ} (hX : 0 ≤ X) (hlt : q < derivWithin u (Ici 0) X) :
    clampedMyopicRate u X q = X := by
  have hle_end : derivWithin u (Ici 0) X ≤ derivWithin u (Ici 0) 0 :=
    hu.derivWithin_antitoneOn le_rfl hX hX
  dsimp only [clampedMyopicRate]
  rw [ite_eq_right (not_le.mpr (hlt.trans_le hle_end)), ite_eq_left hlt.le]

theorem clampedMyopicRate_myopic_of_ge {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {X q : ℝ} (hX : 0 ≤ X) (hge : derivWithin u (Ici 0) X ≤ q) :
    derivWithin u (Ici 0) (clampedMyopicRate u X q) ≤ q ∧
      (0 < clampedMyopicRate u X q → derivWithin u (Ici 0) (clampedMyopicRate u X q) = q) := by
  obtain ⟨_, heq⟩ := clampedMyopicRate_spec hu hX q
  constructor
  · rw [heq]
    exact max_le hge (min_le_left _ _)
  · intro hpos
    by_cases hhi : derivWithin u (Ici 0) 0 ≤ q
    · exfalso
      have : clampedMyopicRate u X q = 0 := by simp [clampedMyopicRate, hhi]
      linarith
    · rw [heq, min_eq_left (not_le.mp hhi).le, max_eq_right hge]

/-- First-order variational inequality for `clampedMyopicRate`: for any `y ∈ [0, X]`,
`u y - u (clampedMyopicRate u X q) ≤ q * (y - clampedMyopicRate u X q)` regardless of whether `q`
lies below `u'(X)`, above `u'(0)`, or in between. -/
theorem utility_sub_clampedMyopicRate_le {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {X q y : ℝ} (hX : 0 ≤ X) (hy : y ∈ Icc (0 : ℝ) X) :
    u y - u (clampedMyopicRate u X q) ≤ q * (y - clampedMyopicRate u X q) := by
  set x := clampedMyopicRate u X q
  obtain ⟨hx_mem, hderiv⟩ := clampedMyopicRate_spec hu hX q
  have htan :=
    hu.concaveOn.le_add_mul_of_hasDerivWithinAt hx_mem.1 hy.1 (hu.hasDerivWithinAt hx_mem.1)
  have hle : derivWithin u (Ici 0) x * (y - x) ≤ q * (y - x) := by
    by_cases hhi : derivWithin u (Ici 0) 0 ≤ q
    · have hx0 : x = 0 := by simp [x, clampedMyopicRate, hhi]
      rw [hx0, sub_zero]
      exact mul_le_mul_of_nonneg_right hhi hy.1
    · by_cases hlo : q ≤ derivWithin u (Ici 0) X
      · have hxX : x = X := by
          dsimp only [x, clampedMyopicRate]
          rw [ite_eq_right hhi, ite_eq_left hlo]
        rw [hxX]
        have := mul_le_mul_of_nonpos_right hlo (sub_nonpos.mpr hy.2)
        linarith
      · have hq_eq : derivWithin u (Ici 0) x = q := by
          rw [hderiv, min_eq_left (not_le.mp hhi).le, max_eq_right (not_le.mp hlo).le]
        rw [hq_eq]
  linarith

/-- Uniqueness of a myopic price-taking rate vector at equal route prices for strictly concave
admissible utilities. -/
theorem myopic_rate_eq_of_routePrice_eq {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility u) (hstrict : StrictConcaveOn ℝ (Ici 0) u)
    {x₁ x₂ q : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hle₁ : derivWithin u (Ici 0) x₁ ≤ q) (heq₁ : 0 < x₁ → derivWithin u (Ici 0) x₁ = q)
    (hle₂ : derivWithin u (Ici 0) x₂ ≤ q) (heq₂ : 0 < x₂ → derivWithin u (Ici 0) x₂ = q) :
    x₁ = x₂ := by
  have hanti := hstrict.strictAntiOn_derivWithin hu.differentiableOn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hanti hx₁ hx₂ hlt, hle₁, heq₂ (lt_of_le_of_lt hx₁ hlt)]
  · linarith [hanti hx₂ hx₁ hgt, hle₂, heq₁ (lt_of_le_of_lt hx₂ hgt)]

/-! ### Wireline fixed-bid and myopic trajectory existence, uniqueness & convergence -/

namespace NetworkUtilityModel

variable {R L : Type*} (M : NetworkUtilityModel R L)

/-- Shared route-price lower barrier for a Carathéodory projected excess-demand trajectory driven
by `clampedMyopicRate` with cap `X r = max (x₀ r) ((∑ l ∈ M.route r, M.capacity l) + 1)` and
service rate `svc t l ≤ M.capacity l` (reused by both wireline and wireless myopic existence). -/
theorem routePrice_ge_of_clampedMyopic [Fintype R] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ M.capacity l) (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    {p₀ : L → ℝ} {x₀ : R → ℝ} (hx₀0 : ∀ r, 0 ≤ x₀ r)
    (hx₀_le : ∀ r, derivWithin (M.utility r) (Ici 0) (x₀ r) ≤ M.routePrice p₀ r)
    {svc : ℝ → L → ℝ} {p : ℝ → L → ℝ} (hp0 : p 0 = p₀)
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      let X : R → ℝ := fun r => max (x₀ r) ((∑ l' ∈ M.route r, M.capacity l') + 1)
      let x : ℝ → R → ℝ := fun s r =>
        clampedMyopicRate (M.utility r) (X r) (M.routePrice (p s) r)
      IntervalIntegrable (fun s => projDrift (M.linkLoad (x s) l - svc s l) (p s l)) volume 0 t ∧
      p t l = p 0 l +
        ∫ s in (0 : ℝ)..t, projDrift (M.linkLoad (x s) l - svc s l) (p s l))
    (hsvc : ∀ t ∈ Ici (0 : ℝ), ∀ l, svc t l ≤ M.capacity l) :
    ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (M.utility r) (Ici 0)
        (max (x₀ r) ((∑ l' ∈ M.route r, M.capacity l') + 1)) ≤ M.routePrice (p t) r := by
  intro t ht r
  set X : R → ℝ := fun r' => max (x₀ r') ((∑ l' ∈ M.route r', M.capacity l') + 1)
  have hX0 : ∀ r', 0 ≤ X r' := fun r' => (hx₀0 r').trans (le_max_left _ _)
  have hx0 : ∀ s ∈ Ici (0 : ℝ), ∀ r',
      0 ≤ clampedMyopicRate (M.utility r') (X r') (M.routePrice (p s) r') := fun s _ r' =>
    (clampedMyopicRate_spec (hU r') (hX0 r') (M.routePrice (p s) r')).1.1
  have hq0 : derivWithin (M.utility r) (Ici 0) (X r) ≤ M.routePrice (p 0) r := by
    rw [hp0]
    exact ((hU r).derivWithin_antitoneOn (hx₀0 r) (hX0 r) (le_max_left _ _)).trans (hx₀_le r)
  refine M.routePrice_ge_of_barrier hp hsvc hx0 hq0 (fun s _ hlt l hl => ?_) t ht
  have hx_eq : clampedMyopicRate (M.utility r) (X r) (M.routePrice (p s) r) = X r :=
    clampedMyopicRate_eq_cap_of_lt (hU r) (hX0 r) hlt
  have hcap_le : M.capacity l ≤ ∑ l' ∈ M.route r, M.capacity l' :=
    Finset.single_le_sum (fun l' _ => hcap l') hl
  rw [hx_eq]
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- **Global uniqueness of fixed-bid dual congestion-control trajectories**
([OzdaglarSrikant2007], §22.1, Eqs. (22.13)–(22.14), pp. 575–576): any two Carathéodory
trajectories starting at `p₁ 0 = p₂ 0` with `x_r = w_r / q_r` coincide on `[0, ∞)`. -/
theorem IsDualPriceTrajectory.eqOn_of_fixedBids [Fintype R] [Finite L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {w : R → ℝ} {x₁ x₂ : ℝ → R → ℝ} {p₁ p₂ : ℝ → L → ℝ}
    (hw : ∀ r, 0 < w r)
    (h₁ : M.IsDualPriceTrajectory x₁ p₁) (h₂ : M.IsDualPriceTrajectory x₂ p₂)
    (hq₁ : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < M.routePrice (p₁ t) r)
    (hq₂ : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < M.routePrice (p₂ t) r)
    (hctrl₁ : ∀ t ∈ Ici (0 : ℝ), ∀ r, x₁ t r = w r / M.routePrice (p₁ t) r)
    (hctrl₂ : ∀ t ∈ Ici (0 : ℝ), ∀ r, x₂ t r = w r / M.routePrice (p₂ t) r)
    (hinit : p₁ 0 = p₂ 0) :
    (∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t) ∧ ∀ t ∈ Ici (0 : ℝ), x₁ t = x₂ t := by
  let : Fintype L := Fintype.ofFinite L
  have hp_eq : ∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t :=
    eqOn_of_monotone_projDrift_traj h₁.1 h₂.1 h₁.2 h₂.2 hinit fun s hs => by
      simp_rw [sub_sub_sub_cancel_right]
      rw [← M.sum_routePrice_sub_mul_eq_sum_price_sub_mul_linkLoad]
      refine Finset.sum_nonpos fun r _ => ?_
      rw [hctrl₁ s hs r, hctrl₂ s hs r]
      have hid : (M.routePrice (p₁ s) r - M.routePrice (p₂ s) r) *
            (w r / M.routePrice (p₁ s) r - w r / M.routePrice (p₂ s) r) =
          -((M.routePrice (p₁ s) r - M.routePrice (p₂ s) r) ^ 2 *
            (w r / (M.routePrice (p₁ s) r * M.routePrice (p₂ s) r))) := by
        field_simp [(hq₁ s hs r).ne', (hq₂ s hs r).ne']
        ring
      rw [hid]
      exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _)
        (div_nonneg (hw r).le (mul_nonneg (hq₁ s hs r).le (hq₂ s hs r).le)))
  refine ⟨hp_eq, fun t ht => funext fun r => ?_⟩
  rw [hctrl₁ t ht r, hctrl₂ t ht r, hp_eq t ht]

/-- Shared existence engine for wireline dual price trajectories driven by a bounded continuous
state-feedback rate map `rate : (L → ℝ) → R → ℝ`. -/
private theorem exists_isDualPriceTrajectory_of_rate [Fintype R] [Finite L] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ M.capacity l)
    {rate : (L → ℝ) → R → ℝ} {X : R → ℝ}
    (hrate_cont : ∀ r, Continuous (fun p : L → ℝ => rate p r))
    (hrate_bounds : ∀ p, (∀ l, 0 ≤ p l) → ∀ r, 0 ≤ rate p r ∧ rate p r ≤ X r)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l) :
    ∃ p, p 0 = p₀ ∧ M.IsDualPriceTrajectory (fun t => rate (p t)) p := by
  let : Fintype L := Fintype.ofFinite L
  let g : (L → ℝ) → L → ℝ := fun p l => M.linkLoad (rate p) l
  let B : ℝ := (∑ r : R, X r) + ∑ l : L, M.capacity l
  have hX0 : ∀ r, 0 ≤ X r := fun r =>
    (hrate_bounds p₀ hp₀ r).1.trans (hrate_bounds p₀ hp₀ r).2
  have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun r _ => hX0 r)
    (Finset.sum_nonneg fun l _ => hcap l)
  have hg_cont : ContinuousOn g {p | ∀ l, 0 ≤ p l} :=
    (continuous_pi fun l => continuous_finsetSum _ fun r _ => hrate_cont r).continuousOn
  have hB : ∀ p, (∀ l, 0 ≤ p l) → ∀ _f ∈ (Set.univ : Set (Empty → ℝ)), ∀ l,
      |g p l - (M.capacity l + (0 : (Empty → ℝ) →ₗ[ℝ] (L → ℝ)) _f l)| ≤ B := by
    intro p hp _ _ l
    simp only [LinearMap.zero_apply, Pi.zero_apply, add_zero]
    exact M.abs_linkLoad_sub_le hcap (hrate_bounds p hp) ⟨hcap l, le_rfl⟩
  obtain ⟨_, p, hp0_eq, hp_nn, _, hp_traj, _⟩ :=
    exists_projDrift_trajectory_of_compactSelection (K := (Set.univ : Set (Empty → ℝ)))
      isCompact_univ convex_univ hB0 hg_cont (fun _ _ => Set.mem_univ _)
      (fun _ _ _ _ => le_rfl) hB hp₀ (sel := fun _ => isEmptyElim)
  refine ⟨p, hp0_eq, hp_nn, fun l t ht => ?_⟩
  simpa only [hp0_eq, LinearMap.zero_apply, Pi.zero_apply, add_zero, g] using hp_traj l t ht

/-- **Global existence of fixed-bid dual congestion-control trajectories** ([OzdaglarSrikant2007],
§22.1, Eqs. (22.13)–(22.14), pp. 575–576): for nonempty routes, positive capacities, positive bids
`w`, and any nonnegative initial price `p₀` with `0 < M.routePrice p₀ r`, there exists a global
Carathéodory trajectory `(x, p)` on `[0, ∞)` starting at `p 0 = p₀` with `0 < M.routePrice (p t) r`
and `x t r = w r / M.routePrice (p t) r`. -/
theorem exists_isDualPriceTrajectory_of_fixedBids [Fintype R] [Finite L] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 < M.capacity l)
    {w : R → ℝ} (hw : ∀ r, 0 < w r)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l) (hq₀ : ∀ r, 0 < M.routePrice p₀ r) :
    ∃ x p, p 0 = p₀ ∧ M.IsDualPriceTrajectory x p ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < M.routePrice (p t) r) ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ r, x t r = w r / M.routePrice (p t) r := by
  let : Fintype L := Fintype.ofFinite L
  let qMin : R → ℝ := fun r =>
    min (M.routePrice p₀ r) (Finset.inf' (M.route r) (hroute r) fun l => w r / M.capacity l)
  have hqMin_pos : ∀ r, 0 < qMin r := fun r =>
    lt_min (hq₀ r) ((Finset.lt_inf'_iff (hroute r)).mpr fun l _ => div_pos (hw r) (hcap l))
  let rate : (L → ℝ) → R → ℝ := fun p r => w r / max (M.routePrice p r) (qMin r / 2)
  have hrate_cont : ∀ r, Continuous (fun p : L → ℝ => rate p r) := fun r =>
    continuous_const.div
      ((continuous_finsetSum _ fun l _ => continuous_apply l).max continuous_const) fun p =>
        (lt_of_lt_of_le (half_pos (hqMin_pos r)) (le_max_right _ _)).ne'
  obtain ⟨p, hp0_eq, htraj⟩ := M.exists_isDualPriceTrajectory_of_rate (fun l => (hcap l).le)
    hrate_cont (fun p _ r =>
      ⟨div_nonneg (hw r).le (le_trans (half_pos (hqMin_pos r)).le (le_max_right _ _)),
        div_le_div_of_nonneg_left (hw r).le (half_pos (hqMin_pos r)) (le_max_right _ _)⟩) hp₀
  let x : ℝ → R → ℝ := fun t r => rate (p t) r
  have hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r := fun t _ r =>
    div_nonneg (hw r).le (le_trans (half_pos (hqMin_pos r)).le (le_max_right _ _))
  have hq_ge : ∀ t ∈ Ici (0 : ℝ), ∀ r, qMin r ≤ M.routePrice (p t) r := fun t ht r => by
    have hq_eq : qMin r = min (M.routePrice (p 0) r)
        (Finset.inf' (M.route r) (hroute r) fun l => w r / M.capacity l) := by
      rw [hp0_eq]
    rw [hq_eq]
    exact M.routePrice_ge_of_fixedBid hroute hcap htraj.2 hx0 r
      (d := fun s => max (M.routePrice (p s) r) (qMin r / 2))
      (fun s _ => lt_of_lt_of_le (half_pos (hqMin_pos r)) (le_max_right _ _))
      (fun s _ hlt => max_lt hlt (hq_eq ▸ half_lt_self (hqMin_pos r)))
      (fun _ _ => le_rfl) t ht
  refine ⟨x, p, hp0_eq, htraj,
    fun t ht r => (hqMin_pos r).trans_le (hq_ge t ht r), fun t ht r => ?_⟩
  have hmax_eq : max (M.routePrice (p t) r) (qMin r / 2) = M.routePrice (p t) r :=
    max_eq_left ((half_lt_self (hqMin_pos r)).le.trans (hq_ge t ht r))
  simp only [x, rate, hmax_eq]

/-- **Unconditional global convergence of fixed-bid dual congestion control**
([OzdaglarSrikant2007], §22.1, Eqs. (22.13)–(22.14), pp. 575–576): combines global trajectory
existence, uniqueness, and Lyapunov convergence without assuming a trajectory exists. -/
theorem exists_isDualPriceTrajectory_tendsto_of_fixedBids [Fintype R] [Finite L] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 < M.capacity l)
    {w : R → ℝ} (hw : ∀ r, 0 < w r)
    {xStar : R → ℝ} {pStar : L → ℝ} (hkkt : M.IsWeightedPropFairKKT w xStar pStar)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l) (hq₀ : ∀ r, 0 < M.routePrice p₀ r) :
    ∃ x p, p 0 = p₀ ∧ M.IsDualPriceTrajectory x p ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < M.routePrice (p t) r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r, x t r = w r / M.routePrice (p t) r) ∧
      Tendsto (fun t => M.routePrice (p t)) atTop (𝓝 (M.routePrice pStar)) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (Function.Injective M.routePrice → Tendsto p atTop (𝓝 pStar)) := by
  obtain ⟨x, p, hp0_eq, htraj, hqpos, hctrl⟩ :=
    M.exists_isDualPriceTrajectory_of_fixedBids hroute hcap hw hp₀ hq₀
  obtain ⟨hqlim, hxlim, hplim⟩ := htraj.tendsto_of_fixedBids hroute hcap hw hkkt hqpos hctrl
  exact ⟨x, p, hp0_eq, htraj, hqpos, hctrl, hqlim, hxlim, hplim⟩

/-- **Global uniqueness of myopic dual congestion-control trajectories** ([OzdaglarSrikant2007],
§22.1, Eqs. (22.13), (22.15), pp. 575–576): for strictly concave admissible utilities, any two
Carathéodory trajectories starting at `p₁ 0 = p₂ 0` under myopic price-taking rate control have
identical link prices and source rates for all `t ≥ 0`. -/
theorem IsDualPriceTrajectory.eqOn_of_myopic [Fintype R] [Finite L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x₁ x₂ : ℝ → R → ℝ} {p₁ p₂ : ℝ → L → ℝ}
    (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (M.utility r))
    (h₁ : M.IsDualPriceTrajectory x₁ p₁) (h₂ : M.IsDualPriceTrajectory x₂ p₂)
    (hx₁0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x₁ t r)
    (hx₂0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x₂ t r)
    (hctrl₁_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (M.utility r) (Ici 0) (x₁ t r) ≤ M.routePrice (p₁ t) r)
    (hctrl₁_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x₁ t r → derivWithin (M.utility r) (Ici 0) (x₁ t r) = M.routePrice (p₁ t) r)
    (hctrl₂_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (M.utility r) (Ici 0) (x₂ t r) ≤ M.routePrice (p₂ t) r)
    (hctrl₂_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x₂ t r → derivWithin (M.utility r) (Ici 0) (x₂ t r) = M.routePrice (p₂ t) r)
    (hinit : p₁ 0 = p₂ 0) :
    (∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t) ∧ ∀ t ∈ Ici (0 : ℝ), x₁ t = x₂ t := by
  let : Fintype L := Fintype.ofFinite L
  have hp_eq : ∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t :=
    eqOn_of_monotone_projDrift_traj h₁.1 h₂.1 h₁.2 h₂.2 hinit fun s hs => by
      simp_rw [sub_sub_sub_cancel_right]
      rw [← M.sum_routePrice_sub_mul_eq_sum_price_sub_mul_linkLoad]
      refine Finset.sum_nonpos fun r _ => ?_
      have h := myopic_rate_term_le (hU r) (hx₁0 s hs r) (hx₂0 s hs r)
        (hctrl₁_le s hs r) (hctrl₁_eq s hs r) (hctrl₂_le s hs r) (hctrl₂_eq s hs r)
      exact h.1.trans h.2
  refine ⟨hp_eq, fun t ht => funext fun r => ?_⟩
  have hq_eq : M.routePrice (p₁ t) r = M.routePrice (p₂ t) r := by rw [hp_eq t ht]
  exact myopic_rate_eq_of_routePrice_eq (hU r) (hstrict r) (hx₁0 t ht r) (hx₂0 t ht r)
    (hctrl₁_le t ht r) (hctrl₁_eq t ht r)
    (hq_eq ▸ hctrl₂_le t ht r) (fun h => hq_eq ▸ hctrl₂_eq t ht r h)

/-- **Global existence of myopic dual congestion-control trajectories** ([OzdaglarSrikant2007],
§22.1, Eqs. (22.13), (22.15), pp. 575–576): for nonnegative capacities, strictly concave admissible
utilities, and any nonnegative initial price `p₀` admitting an initial myopic rate `x₀ ≥ 0`
(`U'_r(x₀ r) ≤ q_r(p₀)`), there exists a global Carathéodory trajectory `(x, p)` on `[0, ∞)` with
`p 0 = p₀` and myopic complementary slackness `U'_r(x_r(t)) ≤ q_r(t)` (equality at `0 < x_r(t)`).
-/
theorem exists_isDualPriceTrajectory_of_myopic [Fintype R] [Finite L] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ M.capacity l)
    (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (M.utility r))
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l)
    {x₀ : R → ℝ} (hx₀0 : ∀ r, 0 ≤ x₀ r)
    (hx₀_le : ∀ r, derivWithin (M.utility r) (Ici 0) (x₀ r) ≤ M.routePrice p₀ r) :
    ∃ x p, p 0 = p₀ ∧ M.IsDualPriceTrajectory x p ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r,
        derivWithin (M.utility r) (Ici 0) (x t r) ≤ M.routePrice (p t) r) ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ r,
        0 < x t r → derivWithin (M.utility r) (Ici 0) (x t r) = M.routePrice (p t) r := by
  let : Fintype L := Fintype.ofFinite L
  let X : R → ℝ := fun r => max (x₀ r) ((∑ l ∈ M.route r, M.capacity l) + 1)
  have hX0 : ∀ r, 0 ≤ X r := fun r => (hx₀0 r).trans (le_max_left _ _)
  let rate : (L → ℝ) → R → ℝ := fun p r => clampedMyopicRate (M.utility r) (X r) (M.routePrice p r)
  have hrate_cont : ∀ r, Continuous (fun p : L → ℝ => rate p r) := fun r =>
    (continuous_clampedMyopicRate (hU r) (hstrict r) (hX0 r)).comp
      (continuous_finsetSum _ fun l' _ => continuous_apply l')
  obtain ⟨p, hp0_eq, htraj⟩ := M.exists_isDualPriceTrajectory_of_rate hcap hrate_cont
    (fun p _ r => (clampedMyopicRate_spec (hU r) (hX0 r) (M.routePrice p r)).1) hp₀
  let x : ℝ → R → ℝ := fun t r => rate (p t) r
  have hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r := fun t _ r =>
    (clampedMyopicRate_spec (hU r) (hX0 r) (M.routePrice (p t) r)).1.1
  have hq_ge := M.routePrice_ge_of_clampedMyopic hcap hU hx₀0 hx₀_le hp0_eq htraj.2
    (fun _ _ _ => le_rfl)
  refine ⟨x, p, hp0_eq, htraj, hx0,
    fun t ht r => (clampedMyopicRate_myopic_of_ge (hU r) (hX0 r) (hq_ge t ht r)).1,
    fun t ht r => (clampedMyopicRate_myopic_of_ge (hU r) (hX0 r) (hq_ge t ht r)).2⟩

/-- **Unconditional global convergence of myopic dual congestion control**
([OzdaglarSrikant2007], §22.1, Eqs. (22.13), (22.15), pp. 575–576): combines global trajectory
existence, uniqueness, and Lyapunov convergence without assuming a trajectory exists. -/
theorem exists_isDualPriceTrajectory_tendsto_of_myopic [Fintype R] [Finite L] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ M.capacity l)
    (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (M.utility r))
    {xStar : R → ℝ} {pStar : L → ℝ} (hkkt : M.IsKKT xStar pStar)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l)
    {x₀ : R → ℝ} (hx₀0 : ∀ r, 0 ≤ x₀ r)
    (hx₀_le : ∀ r, derivWithin (M.utility r) (Ici 0) (x₀ r) ≤ M.routePrice p₀ r) :
    ∃ x p, p 0 = p₀ ∧ M.IsDualPriceTrajectory x p ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r,
        derivWithin (M.utility r) (Ici 0) (x t r) ≤ M.routePrice (p t) r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r,
        0 < x t r → derivWithin (M.utility r) (Ici 0) (x t r) = M.routePrice (p t) r) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ r, 0 < xStar r →
        Tendsto (fun t => M.routePrice (p t) r) atTop (𝓝 (M.routePrice pStar r))) ∧
      ((∀ r, 0 < xStar r) → Function.Injective M.routePrice → Tendsto p atTop (𝓝 pStar)) := by
  obtain ⟨x, p, hp0_eq, htraj, hx0, hctrl_le, hctrl_eq⟩ :=
    M.exists_isDualPriceTrajectory_of_myopic hcap hU hstrict hp₀ hx₀0 hx₀_le
  obtain ⟨hxlim, hqlim, hplim⟩ :=
    htraj.tendsto_of_myopic hcap hU hstrict hkkt hx0 hctrl_le hctrl_eq
  exact ⟨x, p, hp0_eq, htraj, hx0, hctrl_le, hctrl_eq, hxlim, hqlim, hplim⟩

end NetworkUtilityModel

end Cslib.GameTheory
