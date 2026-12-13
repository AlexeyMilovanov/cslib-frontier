/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted proportional fairness and myopic bid alignment in multi-link NUM

This module formalizes weighted proportionally fair allocations and myopic price-taking bid
alignment for multi-link networks ([OzdaglarSrikant2007], §22.1, Eqs. (22.8)–(22.12), (22.15),
pp. 574, 576; [Vazirani2007], §5.13, p. 125; [Kelly1997]).

## Main definitions

* `Cslib.GameTheory.NetworkUtilityModel.IsWeightedPropFair`: weighted proportional fairness
  `∑_r w_r (y_r - x_r) / x_r ≤ 0`.
* `Cslib.GameTheory.NetworkUtilityModel.IsWeightedPropFairKKT`: KKT system for weighted
  proportional fairness (Eqs. (22.9)–(22.12)).

## Main results

* `Cslib.GameTheory.myopicBid_isMax_iff_derivWithin_eq`
* `Cslib.GameTheory.NetworkUtilityModel.isWeightedPropFair_iff_max_log`
* `Cslib.GameTheory.NetworkUtilityModel.isWeightedPropFair_iff_exists_kkt`
* `Cslib.GameTheory.NetworkUtilityModel.existsUnique_isWeightedPropFair`
* `Cslib.GameTheory.NetworkUtilityModel.IsKKT.isWeightedPropFairKKT_of_myopicBids`

## References

* [Kelly1997]
* [OzdaglarSrikant2007]
* [Vazirani2007]
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Cslib.GameTheory

/-- **Myopic price-taking bid optimality** ([OzdaglarSrikant2007], §22.1, Eq. (22.15), p. 576):
facing route price `q > 0` with a concave differentiable utility `u` on `[0, ∞)`, a positive bid
`w > 0` maximizes instantaneous net utility `t ↦ u (t / q) - t` over `t ≥ 0` if and only if
`u'(w / q) = q` (equivalently `w = (w / q) * u'(w / q)`). -/
theorem myopicBid_isMax_iff_derivWithin_eq {u : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ici 0) u) (hdiff : DifferentiableOn ℝ u (Ici 0))
    {q w : ℝ} (hq : 0 < q) (hw : 0 < w) :
    (∀ t : ℝ, 0 ≤ t → u (t / q) - t ≤ u (w / q) - w) ↔
      derivWithin u (Ici 0) (w / q) = q := by
  have hwq : 0 < w / q := div_pos hw hq
  constructor
  · intro hmax
    have hloc : IsLocalMax (fun t => u (t / q) - t) w := by
      filter_upwards [Ioi_mem_nhds hw] with t ht
      exact hmax t (mem_Ioi.mp ht).le
    have hdu : HasDerivAt u (derivWithin u (Ici 0) (w / q)) (w / q) :=
      (hdiff (w / q) hwq.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hwq)
    have hd : HasDerivAt (fun t => u (t / q) - t)
        (derivWithin u (Ici 0) (w / q) * (1 / q) - 1) w := by
      have hdiv : HasDerivAt (fun t : ℝ => t / q) (1 / q) w := (hasDerivAt_id' w).div_const q
      exact (hdu.comp w hdiv).sub (hasDerivAt_id' w)
    have hzero := hloc.hasDerivAt_eq_zero hd
    field_simp [hq.ne'] at hzero
    linarith
  · intro heq t ht
    have htan := hconc.le_add_mul_of_hasDerivWithinAt hwq.le (div_nonneg ht hq.le)
      (hdiff (w / q) hwq.le).hasDerivWithinAt
    rw [heq] at htan
    have hmul : q * (t / q - w / q) = t - w := by field_simp [hq.ne']
    linarith

namespace NetworkUtilityModel

variable {R L : Type*} (M : NetworkUtilityModel R L)

/-- A strictly positive feasible rate vector `x` is **weighted proportionally fair** for positive
bids `w` if `∑_r w_r (y_r - x_r) / x_r ≤ 0` for every feasible rate vector `y`
([OzdaglarSrikant2007], §22.1, p. 574; [Vazirani2007], §5.13, p. 125; [Kelly1997]). -/
@[expose] def IsWeightedPropFair [Fintype R] [DecidableEq L] (w x : R → ℝ) : Prop :=
  M.IsFeasible x ∧ (∀ r, 0 < x r) ∧
    ∀ y, M.IsFeasible y → ∑ r, w r * (y r - x r) / x r ≤ 0

/-- KKT conditions for the weighted proportionally fair optimization problem `max ∑_r w_r log x_r`
([OzdaglarSrikant2007], §22.1, Eqs. (22.9)–(22.12), p. 574). -/
structure IsWeightedPropFairKKT [Fintype R] [DecidableEq L]
    (w x : R → ℝ) (p : L → ℝ) : Prop where
  /-- Primal feasibility (Eqs. (22.11)–(22.12)). -/
  feasible : M.IsFeasible x
  /-- Strict positivity of equilibrium rates `x* > 0` (so `w_r / x*_r` is finite). -/
  rate_pos : ∀ r, 0 < x r
  /-- Dual nonnegativity: `p* ≥ 0` (Eq. (22.12)). -/
  price_nonneg : ∀ l, 0 ≤ p l
  /-- Complementary slackness: `p*_l (y*_l - c_l) = 0` for every link `l` (Eq. (22.10)). -/
  comp_slack : ∀ l, p l * (M.linkLoad x l - M.capacity l) = 0
  /-- Rate-price equation `w_r / x*_r = ∑_{l ∈ r} p*_l` (Eq. (22.9)). -/
  rate_eq : ∀ r, w r / x r = M.routePrice p r

theorem IsWeightedPropFairKKT.routePrice_pos [Fintype R] [DecidableEq L]
    {M : NetworkUtilityModel R L} {w xStar : R → ℝ} {pStar : L → ℝ} (hw : ∀ r, 0 < w r)
    (hkkt : M.IsWeightedPropFairKKT w xStar pStar) (r : R) : 0 < M.routePrice pStar r := by
  rw [← hkkt.rate_eq r]
  exact div_pos (hw r) (hkkt.rate_pos r)

theorem IsWeightedPropFairKKT.rate_eq_div [Fintype R] [DecidableEq L]
    {M : NetworkUtilityModel R L} {w xStar : R → ℝ} {pStar : L → ℝ} (hw : ∀ r, 0 < w r)
    (hkkt : M.IsWeightedPropFairKKT w xStar pStar) (r : R) :
    xStar r = w r / M.routePrice pStar r := by
  rw [← hkkt.rate_eq r, div_div_cancel₀ (hw r).ne']

/-- Uniqueness of the weighted proportionally fair allocation for positive bids `w > 0`. -/
theorem IsWeightedPropFair.eq_of_isWeightedPropFair [Fintype R] [DecidableEq L]
    {M : NetworkUtilityModel R L} {w x₁ x₂ : R → ℝ} (hw : ∀ r, 0 < w r)
    (h₁ : M.IsWeightedPropFair w x₁) (h₂ : M.IsWeightedPropFair w x₂) :
    x₁ = x₂ := by
  have hsum_le : ∑ r, w r * (x₂ r - x₁ r) ^ 2 / (x₁ r * x₂ r) ≤ 0 := by
    have heq : ∀ r, w r * (x₂ r - x₁ r) ^ 2 / (x₁ r * x₂ r) =
        w r * (x₂ r - x₁ r) / x₁ r + w r * (x₁ r - x₂ r) / x₂ r := fun r => by
      have h1 : x₁ r ≠ 0 := (h₁.2.1 r).ne'
      have h2 : x₂ r ≠ 0 := (h₂.2.1 r).ne'
      field_simp [h1, h2]
      ring
    simp_rw [heq, Finset.sum_add_distrib]
    linarith [h₁.2.2 x₂ h₂.1, h₂.2.2 x₁ h₁.1]
  have hterm_nonneg : ∀ r ∈ (Finset.univ : Finset R),
      0 ≤ w r * (x₂ r - x₁ r) ^ 2 / (x₁ r * x₂ r) := fun r _ =>
    div_nonneg (mul_nonneg (hw r).le (sq_nonneg _)) (mul_nonneg (h₁.2.1 r).le (h₂.2.1 r).le)
  have hsum_zero : ∑ r, w r * (x₂ r - x₁ r) ^ 2 / (x₁ r * x₂ r) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg hterm_nonneg)
  funext r
  have hr := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero r (Finset.mem_univ r)
  have hden : 0 < x₁ r * x₂ r := mul_pos (h₁.2.1 r) (h₂.2.1 r)
  have hnum : w r * (x₂ r - x₁ r) ^ 2 = 0 := (div_eq_zero_iff.mp hr).resolve_right hden.ne'
  have hsq : (x₂ r - x₁ r) ^ 2 = 0 := (mul_eq_zero.mp hnum).resolve_left (hw r).ne'
  linarith [sq_eq_zero_iff.mp hsq]

/-- Equivalence between weighted proportional fairness (`∑_r w_r (y_r - x_r) / x_r ≤ 0`) and
maximizing `∑_r w_r log x_r` over positive feasible rate vectors ([OzdaglarSrikant2007], §22.1,
Eq. (22.8), p. 574; [Vazirani2007], §5.13, p. 125). -/
theorem isWeightedPropFair_iff_max_log [Fintype R] [DecidableEq L]
    {w x : R → ℝ} (hw : ∀ r, 0 < w r) :
    M.IsWeightedPropFair w x ↔
      M.IsFeasible x ∧ (∀ r, 0 < x r) ∧
        ∀ y, M.IsFeasible y → (∀ r, 0 < y r) →
          ∑ r, w r * Real.log (y r) ≤ ∑ r, w r * Real.log (x r) := by
  constructor
  · rintro ⟨hx, hxpos, hpf⟩
    refine ⟨hx, hxpos, fun y hy hypos => ?_⟩
    have hlog : ∀ r, w r * Real.log (y r) ≤
        w r * Real.log (x r) + w r * (y r - x r) / x r := fun r => by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hypos r) (hxpos r))
      rw [Real.log_div (hypos r).ne' (hxpos r).ne'] at h1
      have h2 : y r / x r - 1 = (y r - x r) / x r := by field_simp [(hxpos r).ne']
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (hw r).le
      linarith [show w r * ((y r - x r) / x r) = w r * (y r - x r) / x r by ring]
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hlog r
    rw [Finset.sum_add_distrib] at hsum
    linarith [hpf y hy]
  · rintro ⟨hx, hxpos, hmax⟩
    refine ⟨hx, hxpos, fun y hy => ?_⟩
    let φ : ℝ → ℝ := fun t => ∑ r, w r * Real.log ((1 - t) * x r + t * y r)
    have hderiv_r : ∀ r : R, HasDerivWithinAt
        (fun t => w r * Real.log ((1 - t) * x r + t * y r))
        (w r * (y r - x r) / x r) (Ici 0) 0 := fun r => by
      have haff : HasDerivAt (fun t : ℝ => (1 - t) * x r + t * y r) (y r - x r) 0 := by
        have h1 : (fun t : ℝ => (1 - t) * x r + t * y r) = fun t => x r + t * (y r - x r) := by
          ext t
          ring
        rw [h1]
        simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (y r - x r)).const_add (x r)
      have hval : (1 - (0 : ℝ)) * x r + 0 * y r = x r := by ring
      have hlog : HasDerivAt Real.log (x r)⁻¹ ((1 - (0 : ℝ)) * x r + 0 * y r) := by
        rw [hval]
        exact Real.hasDerivAt_log (hxpos r).ne'
      have hcomp := (hlog.comp (0 : ℝ) haff).const_mul (w r)
      have hder_eq : w r * ((x r)⁻¹ * (y r - x r)) = w r * (y r - x r) / x r := by
        field_simp [(hxpos r).ne']
      rw [← hder_eq]
      exact hcomp.hasDerivWithinAt
    have hderiv : HasDerivWithinAt φ (∑ r, w r * (y r - x r) / x r) (Ici 0) 0 :=
      HasDerivWithinAt.fun_sum fun r _ => hderiv_r r
    have hle_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), φ t ≤ φ 0 := by
      filter_upwards [Ico_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with t ht
      let z : R → ℝ := fun r => (1 - t) * x r + t * y r
      have hz_pos : ∀ r, 0 < z r := fun r => by
        dsimp only [z]
        have h1 : 0 < (1 - t) * x r := mul_pos (sub_pos.mpr ht.2) (hxpos r)
        have h2 : 0 ≤ t * y r := mul_nonneg ht.1 (hy.1 r)
        linarith
      have hz_feas : M.IsFeasible z := by
        refine ⟨fun r => (hz_pos r).le, fun l => ?_⟩
        have hload : M.linkLoad z l = (1 - t) * M.linkLoad x l + t * M.linkLoad y l := by
          simp only [z, M.linkLoad_add, M.linkLoad_smul]
        rw [hload]
        nlinarith [ht.1, ht.2, hx.2 l, hy.2 l]
      simpa only [φ, sub_zero, one_mul, zero_mul, add_zero] using hmax z hz_feas hz_pos
    exact hasDerivWithinAt_nonpos_of_eventually_le hderiv hle_ev

/-- **KKT characterization of weighted proportional fairness** ([OzdaglarSrikant2007], §22.1,
Eqs. (22.8)–(22.12), p. 574): `x` is weighted proportionally fair for bids `w` if and only if there
exist link prices `p` satisfying Eqs. (22.9)–(22.12). -/
theorem isWeightedPropFair_iff_exists_kkt [Fintype R] [Finite L] [DecidableEq L]
    {w x : R → ℝ} :
    M.IsWeightedPropFair w x ↔ ∃ p : L → ℝ, M.IsWeightedPropFairKKT w x p := by
  let : Fintype L := Fintype.ofFinite L
  constructor
  · intro hpf
    have hno : ∀ d, (∀ᶠ t in 𝓝[≥] (0 : ℝ), M.IsFeasible (x + t • d)) →
        (fun r => w r / x r) ⬝ᵥ d ≤ 0 := by
      intro d hfeas_ev
      obtain ⟨t, ht_feas, ht_pos⟩ :=
        ((hfeas_ev.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)).and
          self_mem_nhdsWithin).exists
      have hpf_t := hpf.2.2 _ ht_feas
      have hfactor : ∑ r, w r * ((x + t • d) r - x r) / x r =
          t * ∑ r, (w r / x r) * d r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfactor] at hpf_t
      exact nonpos_of_mul_nonpos_right hpf_t (mem_Ioi.mp ht_pos)
    obtain ⟨p, hp0, hcs, _, heq⟩ := M.exists_prices_of_forall_eventually_le hpf.1 hno
    exact ⟨p, hpf.1, hpf.2.1, hp0, hcs, fun r => heq r (hpf.2.1 r)⟩
  · rintro ⟨p, hkkt⟩
    refine ⟨hkkt.feasible, hkkt.rate_pos, fun y hy => ?_⟩
    have heq : ∑ r, w r * (y r - x r) / x r = ∑ r, M.routePrice p r * (y r - x r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hkkt.rate_eq r]
      ring
    rw [heq]
    have hdiff : ∑ r, M.routePrice p r * (y r - x r) =
        ∑ l, p l * (M.linkLoad y l - M.linkLoad x l) := by
      simpa only [M.linkLoad_sub] using
        M.sum_routePrice_mul_eq_sum_price_mul_linkLoad p (fun r => y r - x r)
    rw [hdiff]
    refine Finset.sum_nonpos fun l _ => ?_
    have h1 : p l * M.linkLoad y l ≤ p l * M.capacity l :=
      mul_le_mul_of_nonneg_left (hy.2 l) (hkkt.price_nonneg l)
    have h2 : p l * M.linkLoad x l = p l * M.capacity l := by linarith [hkkt.comp_slack l]
    linarith

/-- **Existence and uniqueness of weighted proportionally fair allocation** ([OzdaglarSrikant2007],
§22.1, Eqs. (22.8)–(22.12), p. 574): for positive bids `w`, positive link capacities, and nonempty
routes, there is a unique weighted proportionally fair rate vector `x*`, together with link
Lagrange multipliers `p*` satisfying Eqs. (22.9)–(22.12). -/
theorem existsUnique_isWeightedPropFair [Fintype R] [Finite L] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 < M.capacity l)
    {w : R → ℝ} (hw : ∀ r, 0 < w r) :
    (∃! x, M.IsWeightedPropFair w x) ∧
      ∃ x p, M.IsWeightedPropFair w x ∧ M.IsWeightedPropFairKKT w x p := by
  classical
  let : Fintype L := Fintype.ofFinite L
  have hex : ∃ x, M.IsWeightedPropFair w x := by
    rcases isEmpty_or_nonempty R with _ | ⟨⟨r₀⟩⟩
    · exact ⟨isEmptyElim, ⟨fun r => isEmptyElim r, fun l => by
        simp [linkLoad, (hcap l).le]⟩, fun r => isEmptyElim r, fun _ _ => by simp⟩
    have : Nonempty R := ⟨r₀⟩
    obtain ⟨l₀, _⟩ := hroute r₀
    have hL : (Finset.univ : Finset L).Nonempty := ⟨l₀, Finset.mem_univ l₀⟩
    set cMin := Finset.univ.inf' hL M.capacity
    have hcMin : 0 < cMin := (Finset.lt_inf'_iff hL).2 fun l _ => hcap l
    have hcard : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 Fintype.card_pos
    set x₀ : R → ℝ := fun _ => cMin / Fintype.card R
    have hx₀_pos : 0 < cMin / Fintype.card R := div_pos hcMin hcard
    have hx₀ : M.IsFeasible x₀ := ⟨fun _ => hx₀_pos.le, fun l =>
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          hx₀_pos.le).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']).trans
        (Finset.inf'_le M.capacity (Finset.mem_univ l))⟩
    set cMax := ∑ l : L, M.capacity l
    have hy_le : ∀ {y}, M.IsFeasible y → ∀ r, y r ≤ cMax := fun hy r =>
      (M.le_sum_capacity_of_linkLoad_le hroute (fun l => (hcap l).le) hy.1 hy.2 r).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => (hcap l).le)
    set wMin := Finset.univ.inf' Finset.univ_nonempty w
    have hwMin : 0 < wMin := (Finset.lt_inf'_iff _).2 fun r _ => hw r
    set B := (∑ r, w r * max (Real.log cMax) 0) - (∑ r, w r * Real.log (x₀ r)) + 1
    have hB : 0 < B := by
      have hle : ∑ r, w r * Real.log (x₀ r) ≤ ∑ r, w r * max (Real.log cMax) 0 :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          ((Real.log_le_log hx₀_pos (hy_le hx₀ r)).trans (le_max_left _ _)) (hw r).le
      linarith
    set ε := min (cMin / Fintype.card R) (Real.exp (-(B / wMin)))
    have hε : 0 < ε := lt_min hx₀_pos (Real.exp_pos _)
    have hε_x₀ : x₀ ∈ Ici (fun _ : R => ε) := fun _ => min_le_left _ _
    have hK_compact : IsCompact ({x | M.IsFeasible x} ∩ Ici (fun _ : R => ε)) :=
      (M.isCompact_isFeasible hroute).inter_right isClosed_Ici
    obtain ⟨xStar, ⟨hxStar_f, hxStar_ε⟩, hxStar_max⟩ :=
      hK_compact.exists_isMaxOn ⟨x₀, hx₀, hε_x₀⟩ <|
      continuousOn_finsetSum _ fun r _ => continuousOn_const.mul <|
        Real.continuousOn_log.comp (continuous_apply r).continuousOn fun x hx =>
          (hε.trans_le (hx.2 r)).ne'
    refine ⟨xStar, (M.isWeightedPropFair_iff_max_log hw).2
      ⟨hxStar_f, fun r => hε.trans_le (hxStar_ε r), fun y hy hypos => ?_⟩⟩
    by_cases hyK : y ∈ Ici (fun _ : R => ε)
    · exact hxStar_max ⟨hy, hyK⟩
    · obtain ⟨r₁, hr₁⟩ : ∃ r, y r < ε := by simpa [Ici, Pi.le_def] using hyK
      have hlog₁ : Real.log (y r₁) ≤ -(B / wMin) :=
        ((Real.log_le_log (hypos r₁) hr₁.le).trans (Real.log_le_log hε (min_le_right _ _))).trans
          (Real.log_exp _).le
      have h1 : w r₁ * Real.log (y r₁) ≤ -B :=
        (mul_le_mul_of_nonneg_left hlog₁ (hw r₁).le).trans <|
          (mul_le_mul_of_nonpos_right (Finset.inf'_le w (Finset.mem_univ r₁))
            (neg_nonpos.2 (div_pos hB hwMin).le)).trans_eq
              (by rw [mul_neg, mul_div_cancel₀ _ hwMin.ne'])
      have h2 : ∑ r ∈ Finset.univ.erase r₁, w r * Real.log (y r) ≤
          ∑ r, w r * max (Real.log cMax) 0 :=
        (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          ((Real.log_le_log (hypos r) (hy_le hy r)).trans (le_max_left _ _)) (hw r).le).trans <|
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun r _ _ =>
            mul_nonneg (hw r).le (le_max_right _ _)
      have hlt : ∑ r, w r * Real.log (y r) ≤ ∑ r, w r * Real.log (x₀ r) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁)]
        linarith
      exact hlt.trans (hxStar_max ⟨hx₀, hε_x₀⟩)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨p, hkkt⟩ := M.isWeightedPropFair_iff_exists_kkt.mp hx
  exact ⟨⟨x, hx, fun y hy => hy.eq_of_isWeightedPropFair hw hx⟩, ⟨x, p, hx, hkkt⟩⟩

/-- **Alignment of social optimality with weighted proportional fairness** ([OzdaglarSrikant2007],
§22.1, p. 574): if `(x̂, p̂)` satisfies KKT for general utilities with `x̂ > 0` and positive
marginal utilities, setting `w_r = x̂_r U'_r(x̂_r)` makes `(x̂, p̂)` satisfy Eqs. (22.9)–(22.12)
and makes `x̂` the unique weighted proportionally fair allocation for `w`. -/
theorem IsKKT.isWeightedPropFairKKT_of_myopicBids [Fintype R] [Finite L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x : R → ℝ} {p : L → ℝ}
    (hkkt : M.IsKKT x p) (hx : ∀ r, 0 < x r)
    (hderiv_pos : ∀ r, 0 < derivWithin (M.utility r) (Ici 0) (x r)) :
    let w : R → ℝ := fun r => x r * derivWithin (M.utility r) (Ici 0) (x r)
    (∀ r, 0 < w r) ∧ M.IsWeightedPropFairKKT w x p ∧ M.IsWeightedPropFair w x := by
  intro w
  have hw : ∀ r, 0 < w r := fun r => mul_pos (hx r) (hderiv_pos r)
  have hwpf_kkt : M.IsWeightedPropFairKKT w x p :=
    ⟨hkkt.feasible, hx, hkkt.price_nonneg, hkkt.comp_slack, fun r => by
      dsimp only [w]
      rw [mul_div_cancel_left₀ _ (hx r).ne']
      exact hkkt.deriv_eq_of_pos r (hx r)⟩
  exact ⟨hw, hwpf_kkt, M.isWeightedPropFair_iff_exists_kkt.mpr ⟨p, hwpf_kkt⟩⟩

end NetworkUtilityModel

end Cslib.GameTheory
