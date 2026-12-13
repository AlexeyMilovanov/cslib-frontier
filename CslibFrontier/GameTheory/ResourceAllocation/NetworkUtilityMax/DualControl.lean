/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism.Basic
public import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax.Lyapunov
public import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax.PropFair
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Dual congestion control Lyapunov stability and global convergence

This module formalizes the Carathéodory projected link-price dynamics
`p_l(t) = p_l(0) + ∫_0^t (y_l(s) - c_l)^+_{p_l(s)} ds` ([OzdaglarSrikant2007], §22.1,
Eqs. (22.13)–(22.15), pp. 575–576), establishing Lyapunov stability and global convergence under
both fixed bids `x_r = w_r / q_r` and myopic price-taking rate control `U'_r(x_r) ≤ q_r` (with
equality at `x_r > 0`), together with the shared route-price lower barrier and myopic convergence
engine reused by wireless Max-Weight scheduling.

## Main definitions

* `Cslib.GameTheory.NetworkUtilityModel.IsDualPriceTrajectory`: Carathéodory projected
  excess-demand link-price trajectory (Eq. (22.13)).

## Main results

* `Cslib.GameTheory.NetworkUtilityModel.IsDualPriceTrajectory.lyapunov_sub_le_integral`
* `Cslib.GameTheory.NetworkUtilityModel.IsDualPriceTrajectory.antitoneOn_lyapunov_of_fixedBids`
* `Cslib.GameTheory.NetworkUtilityModel.IsDualPriceTrajectory.tendsto_of_fixedBids`
* `Cslib.GameTheory.NetworkUtilityModel.IsDualPriceTrajectory.antitoneOn_lyapunov_of_myopic`
* `Cslib.GameTheory.NetworkUtilityModel.IsDualPriceTrajectory.tendsto_of_myopic`

## References

* [OzdaglarSrikant2007]
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Cslib.GameTheory

private theorem uniformContinuousOn_pi {ι α : Type*} {β : ι → Type*} [UniformSpace α]
    [∀ i, UniformSpace (β i)] {f : α → ∀ i, β i} {s : Set α}
    (h : ∀ i, UniformContinuousOn (fun a => f a i) s) : UniformContinuousOn f s := by
  simp only [uniformContinuousOn_iff_restrict] at h ⊢
  exact uniformContinuous_pi.mpr h

private theorem tendsto_of_tendsto_comp_zero {ι E : Type*} [TopologicalSpace E] {l : Filter ι}
    {f : ι → E} {Φ : E → ℝ} {K : Set E} {a : E} (hK : IsCompact K) (hΦ : ContinuousOn Φ K)
    (hzero : ∀ y ∈ K, Φ y = 0 → y = a) (hf : ∀ᶠ t in l, f t ∈ K)
    (hlim : Tendsto (fun t => Φ (f t)) l (𝓝 0)) : Tendsto f l (𝓝 a) :=
  hK.tendsto_nhds_of_unique_mapClusterPt hf fun y hy hclus => hzero y hy <| eq_of_nhds_neBot <|
    (hclus.tendsto_comp' ((hΦ y hy).mono_left
      (inf_le_inf_left _ (tendsto_principal.mpr hf)))).clusterPt.mono hlim

namespace NetworkUtilityModel

variable {R L : Type*} (M : NetworkUtilityModel R L)

/-! ### Route-price barriers, uniform continuity, and myopic convergence engine -/

/-- Shared route-price lower barrier for any Carathéodory projected excess-demand trajectory with
time-varying service rate `svc t l ≤ M.capacity l` (covering both wireline and wireless models). -/
theorem routePrice_ge_of_barrier [Fintype R] [DecidableEq L]
    {x : ℝ → R → ℝ} {svc : ℝ → L → ℝ} {p : ℝ → L → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (M.linkLoad (x s) l - svc s l) (p s l)) volume 0 t ∧
        p t l = p 0 l +
          ∫ s in (0 : ℝ)..t, projDrift (M.linkLoad (x s) l - svc s l) (p s l))
    (hsvc : ∀ t ∈ Ici (0 : ℝ), ∀ l, svc t l ≤ M.capacity l)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    {r : R} {qMin : ℝ} (hq0 : qMin ≤ M.routePrice (p 0) r)
    (hbarrier : ∀ s ∈ Ici (0 : ℝ), M.routePrice (p s) r < qMin →
      ∀ l ∈ M.route r, M.capacity l < x s r) :
    ∀ t ∈ Ici (0 : ℝ), qMin ≤ M.routePrice (p t) r := by
  intro t ht
  by_contra hlt
  push Not at hlt
  let g : ℝ → ℝ := fun s => M.routePrice (p s) r
  let g' : ℝ → ℝ := fun s =>
    ∑ l ∈ M.route r, projDrift (M.linkLoad (x s) l - svc s l) (p s l)
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    refine continuousOn_finsetSum _ fun l _ => ?_
    simpa only [uIcc_of_le (mem_Ici.mp ht)] using continuousOn_of_integral_traj (hp l) le_rfl ht
  let S : Set ℝ := {s ∈ Icc 0 t | qMin ≤ g s}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hq0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs => hs.1.2⟩
  have hS_closed : IsClosed S :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq => by
    have : qMin ≤ g t := heq ▸ hs₀_mem.2
    linarith
  have hsub_l : ∀ l ∈ M.route r,
      IntervalIntegrable (fun s => projDrift (M.linkLoad (x s) l - svc s l) (p s l)) volume s₀ t ∧
        p t l - p s₀ l = ∫ s in s₀..t, projDrift (M.linkLoad (x s) l - svc s l) (p s l) :=
    fun l _ => integral_traj_sub (hp l) hs₀_mem.1.1 ht
  have hg_sub : g t - g s₀ = ∫ s in s₀..t, g' s := by
    calc g t - g s₀
        = ∑ l ∈ M.route r, (p t l - p s₀ l) := by
            simp only [g, routePrice, Finset.sum_sub_distrib]
      _ = ∑ l ∈ M.route r, ∫ s in s₀..t, projDrift (M.linkLoad (x s) l - svc s l) (p s l) :=
            Finset.sum_congr rfl fun l hl => (hsub_l l hl).2
      _ = ∫ s in s₀..t, g' s :=
            (intervalIntegral.integral_finsetSum fun l hl => (hsub_l l hl).1).symm
  have hg_nonneg : 0 ≤ ∫ s in s₀..t, g' s := by
    rw [intervalIntegral.integral_of_le hs₀_lt.le]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
    have hs0 : 0 ≤ s := hs₀_mem.1.1.trans hs.1.le
    have hs_lt_qMin : g s < qMin := by
      by_contra hge
      push Not at hge
      have hsS : s ∈ S := ⟨⟨hs0, hs.2⟩, hge⟩
      linarith [le_csSup hS_bdd hsS, hs.1]
    refine Finset.sum_nonneg fun l hl => ?_
    have hcap_lt : M.capacity l < x s r := hbarrier s hs0 hs_lt_qMin l hl
    have hload_ge : x s r ≤ M.linkLoad (x s) l :=
      Finset.single_le_sum (f := x s) (fun r' _ => hx0 s hs0 r')
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hl⟩)
    have hexcess : 0 ≤ M.linkLoad (x s) l - svc s l := by linarith [hsvc s hs0 l]
    exact hexcess.trans (le_projDrift _ _)
  linarith [hs₀_mem.2]

/-- Route-price lower barrier specialized to fixed-bid (or floored-price fixed-bid) rate control:
whenever `w r / d s ≤ x s r` with `0 < d s < qMin` on `routePrice (p s) r < qMin`, the route price
stays at least `qMin = min (q_r(0)) (inf_{l ∈ r} w_r / c_l)` for all `t ≥ 0`. -/
theorem routePrice_ge_of_fixedBid [Fintype R] [DecidableEq L]
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 < M.capacity l)
    {w : R → ℝ} {x : ℝ → R → ℝ} {p : ℝ → L → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (M.linkLoad (x s) l - M.capacity l) (p s l))
        volume 0 t ∧
      p t l = p 0 l +
        ∫ s in (0 : ℝ)..t, projDrift (M.linkLoad (x s) l - M.capacity l) (p s l))
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    (r : R) {d : ℝ → ℝ} (hd_pos : ∀ s ∈ Ici (0 : ℝ), 0 < d s)
    (hd_lt : ∀ s ∈ Ici (0 : ℝ),
      let qMin := min (M.routePrice (p 0) r)
        (Finset.inf' (M.route r) (hroute r) fun l => w r / M.capacity l)
      M.routePrice (p s) r < qMin → d s < qMin)
    (hctrl : ∀ s ∈ Ici (0 : ℝ), w r / d s ≤ x s r) :
    ∀ t ∈ Ici (0 : ℝ),
      min (M.routePrice (p 0) r)
        (Finset.inf' (M.route r) (hroute r) fun l => w r / M.capacity l) ≤
      M.routePrice (p t) r := by
  refine M.routePrice_ge_of_barrier hp (fun _ _ _ => le_rfl) hx0 (min_le_left _ _) ?_
  intro s hs hlt l hl
  have hq_le : min (M.routePrice (p 0) r)
      (Finset.inf' (M.route r) (hroute r) fun l' => w r / M.capacity l') ≤
      w r / M.capacity l :=
    (min_le_right _ _).trans (Finset.inf'_le (f := fun l' => w r / M.capacity l') hl)
  have hlt_l : d s < w r / M.capacity l := (hd_lt s hs hlt).trans_le hq_le
  have hcap_lt : M.capacity l < w r / d s := by
    rw [lt_div_iff₀ (hd_pos s hs)]
    linarith [(lt_div_iff₀ (hcap l)).mp hlt_l]
  exact hcap_lt.trans_le (hctrl s hs)

/-- Route prices `t ↦ M.routePrice (p t) r` are uniformly continuous (indeed Lipschitz) on
`[0, ∞)` when rates and service rates are uniformly bounded there. -/
private theorem uniformContinuousOn_routePrice_of_bounded [Fintype R] [Finite L] [DecidableEq L]
    {x : ℝ → R → ℝ} {svc : ℝ → L → ℝ} {p : ℝ → L → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (M.linkLoad (x s) l - svc s l) (p s l)) volume 0 t ∧
        p t l = p 0 l +
          ∫ s in (0 : ℝ)..t, projDrift (M.linkLoad (x s) l - svc s l) (p s l))
    {X : R → ℝ} (hx : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r ∧ x t r ≤ X r)
    (hsvc : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ svc t l ∧ svc t l ≤ M.capacity l) :
    ∀ r, UniformContinuousOn (fun t => M.routePrice (p t) r) (Ici 0) := by
  let : Fintype L := Fintype.ofFinite L
  have hcap : ∀ l, 0 ≤ M.capacity l := fun l => (hsvc 0 le_rfl l).1.trans (hsvc 0 le_rfl l).2
  have hX0 : ∀ r, 0 ≤ X r := fun r => (hx 0 le_rfl r).1.trans (hx 0 le_rfl r).2
  let B : ℝ := (∑ r : R, X r) + ∑ l : L, M.capacity l
  have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun r _ => hX0 r)
    (Finset.sum_nonneg fun l _ => hcap l)
  have hlink_lip : ∀ l, ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      |p s l - p t l| ≤ B * |s - t| := by
    intro l s hs t ht
    rw [(integral_traj_sub (hp l) ht hs).2, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    have hu0 : 0 ≤ u := (le_min ht hs).trans hu.1.le
    rw [Real.norm_eq_abs]
    exact (abs_projDrift_le _ _).trans (M.abs_linkLoad_sub_le hcap (hx u hu0) (hsvc u hu0 l))
  refine fun r => (LipschitzOnWith.of_dist_le_mul
    (K := ⟨(Fintype.card L : ℝ) * B, mul_nonneg (Nat.cast_nonneg _) hB0⟩)
    fun s hs t ht => ?_).uniformContinuousOn
  rw [Real.dist_eq, Real.dist_eq, ← M.routePrice_sub, routePrice]
  calc |∑ l ∈ M.route r, (p s l - p t l)|
      ≤ ∑ l ∈ M.route r, |p s l - p t l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ M.route r, B * |s - t| := Finset.sum_le_sum fun l _ => hlink_lip l s hs t ht
    _ = ((M.route r).card : ℝ) * (B * |s - t|) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card L : ℝ) * (B * |s - t|) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _))
          (mul_nonneg hB0 (abs_nonneg _))
    _ = (Fintype.card L : ℝ) * B * |s - t| := by ring

/-- When `M.routePrice` is injective (full row rank of `R`), convergence of route prices
`M.routePrice (p t) → M.routePrice pStar` implies convergence of link prices `p t → pStar`. -/
private theorem tendsto_price_of_tendsto_routePrice [Finite R]
    {p : ℝ → L → ℝ} {pStar : L → ℝ} (hinj : Function.Injective M.routePrice)
    (hq : Tendsto (fun t => M.routePrice (p t)) atTop (𝓝 (M.routePrice pStar))) :
    Tendsto p atTop (𝓝 pStar) := by
  let f : (L → ℝ) →ₗ[ℝ] (R → ℝ) :=
    { toFun := M.routePrice
      map_add' := fun a b => funext fun r => M.routePrice_add a b r
      map_smul' := fun c a => funext fun r => M.routePrice_smul c a r }
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hker
  have hg_cont : Continuous g := g.continuous_of_finiteDimensional
  have hleft : ∀ q : L → ℝ, g (M.routePrice q) = q := fun q => by
    have := LinearMap.congr_fun hg q
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, f, LinearMap.coe_mk, AddHom.coe_mk]
      using this
  have hlim : Tendsto (fun t => g (M.routePrice (p t))) atTop (𝓝 (g (M.routePrice pStar))) :=
    hg_cont.continuousAt.tendsto.comp hq
  simpa only [hleft] using hlim

private theorem myopic_derivWithin_eq_min {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {x q : ℝ} (hx : 0 ≤ x)
    (hle : derivWithin u (Ici 0) x ≤ q)
    (heq : 0 < x → derivWithin u (Ici 0) x = q) :
    derivWithin u (Ici 0) x = min q (derivWithin u (Ici 0) 0) := by
  apply le_antisymm
  · exact le_min hle (hu.derivWithin_antitoneOn le_rfl hx hx)
  · rcases eq_or_lt_of_le hx with rfl | hxpos
    · exact min_le_right _ _
    · rw [heq hxpos]
      exact min_le_left _ _

/-- Monotonicity of an admissible utility's marginal: `(U'(x) - U'(y)) (x - y) ≤ 0` on `[0, ∞)`. -/
private theorem derivWithin_sub_mul_sub_nonpos {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (derivWithin u (Ici 0) x - derivWithin u (Ici 0) y) * (x - y) ≤ 0 := by
  rcases le_total x y with h | h
  · exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hu.derivWithin_antitoneOn hx hy h)) (sub_nonpos.mpr h)
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hu.derivWithin_antitoneOn hy hx h)) (sub_nonneg.mpr h)

theorem myopic_rate_term_le {u : ℝ → ℝ} (hu : IsAdmissibleUtility u)
    {x xStar q qStar : ℝ} (hx : 0 ≤ x) (hxStar : 0 ≤ xStar)
    (hle : derivWithin u (Ici 0) x ≤ q) (heq : 0 < x → derivWithin u (Ici 0) x = q)
    (hleStar : derivWithin u (Ici 0) xStar ≤ qStar)
    (heqStar : 0 < xStar → derivWithin u (Ici 0) xStar = qStar) :
    (q - qStar) * (x - xStar) ≤
        (derivWithin u (Ici 0) x - derivWithin u (Ici 0) xStar) * (x - xStar) ∧
      (derivWithin u (Ici 0) x - derivWithin u (Ici 0) xStar) * (x - xStar) ≤ 0 := by
  have hcs1 : (q - derivWithin u (Ici 0) x) * x = 0 := by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · ring
    · rw [heq hxpos, sub_self, zero_mul]
  have hcs2 : (qStar - derivWithin u (Ici 0) xStar) * xStar = 0 := by
    rcases eq_or_lt_of_le hxStar with rfl | hxpos
    · ring
    · rw [heqStar hxpos, sub_self, zero_mul]
  have hnn1 : 0 ≤ (q - derivWithin u (Ici 0) x) * xStar :=
    mul_nonneg (sub_nonneg.mpr hle) hxStar
  have hnn2 : 0 ≤ (qStar - derivWithin u (Ici 0) xStar) * x :=
    mul_nonneg (sub_nonneg.mpr hleStar) hx
  exact ⟨by linarith, derivWithin_sub_mul_sub_nonpos hu hx hxStar⟩

/-- Shared global convergence engine for myopic price-taking rate control (`U'_r(x_r(t)) ≤ q_r(t)`
with equality whenever `0 < x_r(t)`) under any Carathéodory projected price trajectory satisfying
the pointwise Lyapunov drift bound (used for both wireline Eqs. (22.13)+(22.15) and wireless
relaxed Max-Weight Eqs. (22.15)+(22.21)). -/
theorem tendsto_of_myopic_drift [Fintype R] [Fintype L] [DecidableEq L]
    {x : ℝ → R → ℝ} {svc : ℝ → L → ℝ} {p : ℝ → L → ℝ} {xStar : R → ℝ} {pStar : L → ℝ}
    (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (M.utility r))
    (hxStar0 : ∀ r, 0 ≤ xStar r)
    (hxStar_le : ∀ r, derivWithin (M.utility r) (Ici 0) (xStar r) ≤ M.routePrice pStar r)
    (hxStar_eq : ∀ r, 0 < xStar r →
      derivWithin (M.utility r) (Ici 0) (xStar r) = M.routePrice pStar r)
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (M.linkLoad (x s) l - svc s l) (p s l)) volume 0 t ∧
        p t l = p 0 l +
          ∫ s in (0 : ℝ)..t, projDrift (M.linkLoad (x s) l - svc s l) (p s l))
    (hsvc : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ svc t l ∧ svc t l ≤ M.capacity l)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    (hctrl_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (M.utility r) (Ici 0) (x t r) ≤ M.routePrice (p t) r)
    (hctrl_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x t r → derivWithin (M.utility r) (Ici 0) (x t r) = M.routePrice (p t) r)
    (hdrift : ∀ t ∈ Ici (0 : ℝ),
      ∑ l, (p t l - pStar l) * projDrift (M.linkLoad (x t) l - svc t l) (p t l) ≤
        ∑ r, (M.routePrice (p t) r - M.routePrice pStar r) * (x t r - xStar r)) :
    Tendsto x atTop (𝓝 xStar) ∧
      (∀ r, 0 < xStar r →
        Tendsto (fun t => M.routePrice (p t) r) atTop (𝓝 (M.routePrice pStar r))) ∧
      ((∀ r, 0 < xStar r) → Function.Injective M.routePrice → Tendsto p atTop (𝓝 pStar)) := by
  have hcap : ∀ l, 0 ≤ M.capacity l := fun l => (hsvc 0 le_rfl l).1.trans (hsvc 0 le_rfl l).2
  have hanti : ∀ r, StrictAntiOn (derivWithin (M.utility r) (Ici 0)) (Ici 0) :=
    fun r => (hstrict r).strictAntiOn_derivWithin (hU r).differentiableOn
  let X : R → ℝ := fun r => max (x 0 r) ((∑ l ∈ M.route r, M.capacity l) + 1)
  have hX_nonneg : ∀ r, 0 ≤ X r := fun r => le_trans (hx0 0 le_rfl r) (le_max_left _ _)
  have hx_le_X : ∀ t ∈ Ici (0 : ℝ), ∀ r, x t r ≤ X r := fun t ht r => by
    have hq0 : derivWithin (M.utility r) (Ici 0) (X r) ≤ M.routePrice (p 0) r :=
      ((hU r).derivWithin_antitoneOn (hx0 0 le_rfl r) (hX_nonneg r) (le_max_left _ _)).trans
        (hctrl_le 0 le_rfl r)
    have hq_ge : derivWithin (M.utility r) (Ici 0) (X r) ≤ M.routePrice (p t) r :=
      M.routePrice_ge_of_barrier hp (fun s hs l => (hsvc s hs l).2) hx0 hq0 (fun s hs hlt l hl =>
        let hX_lt := ((hanti r).lt_iff_gt (hx0 s hs r) (hX_nonneg r)).mp
          ((hctrl_le s hs r).trans_lt hlt)
        (((Finset.single_le_sum (fun l' _ => hcap l') hl).trans_lt (lt_add_one _)).trans_le
          (le_max_right _ _)).trans hX_lt) t ht
    by_contra hgt
    push Not at hgt
    linarith [hctrl_eq t ht r ((hX_nonneg r).trans_lt hgt), hanti r (hX_nonneg r) (hx0 t ht r) hgt]
  have hq_uc := M.uniformContinuousOn_routePrice_of_bounded hp
    (fun t ht r => ⟨hx0 t ht r, hx_le_X t ht r⟩) hsvc
  have hx_uc : UniformContinuousOn x (Ici 0) := uniformContinuousOn_pi fun r => by
    have hg_uc : UniformContinuousOn (fun t => derivWithin (M.utility r) (Ici 0) (x t r))
        (Ici 0) :=
      ((LipschitzWith.id.min_const _).uniformContinuous.comp_uniformContinuousOn
        (hq_uc r)).congr fun t ht =>
          (myopic_derivWithin_eq_min (hU r) (hx0 t ht r) (hctrl_le t ht r) (hctrl_eq t ht r)).symm
    rw [Metric.uniformContinuousOn_iff] at hg_uc ⊢
    intro ε hε
    obtain ⟨η, hη, hmod⟩ := uniform_modulus_of_strictAntiOn (hanti r) (hX_nonneg r) hε
    obtain ⟨δ, hδ, hδg⟩ := hg_uc η hη
    exact ⟨δ, hδ, fun s hs t ht hst => hmod (x s r) ⟨hx0 s hs r, hx_le_X s hs r⟩
      (x t r) ⟨hx0 t ht r, hx_le_X t ht r⟩ (hδg s hs t ht hst)⟩
  let Φ : (R → ℝ) → ℝ := fun y =>
    ∑ r, (derivWithin (M.utility r) (Ici 0) (y r) -
      derivWithin (M.utility r) (Ici 0) (xStar r)) * (xStar r - y r)
  have hterm_nn : ∀ r, ∀ y, 0 ≤ y →
      0 ≤ (derivWithin (M.utility r) (Ici 0) y -
        derivWithin (M.utility r) (Ici 0) (xStar r)) * (xStar r - y) := fun r y hy => by
    linarith [derivWithin_sub_mul_sub_nonpos (hU r) hy (hxStar0 r)]
  have hK : IsCompact (Icc 0 X) := isCompact_Icc
  have hxK : MapsTo x (Ici 0) (Icc 0 X) := fun t ht =>
    ⟨fun r => hx0 t ht r, fun r => hx_le_X t ht r⟩
  have hΦ_cont : ContinuousOn Φ (Icc 0 X) := continuousOn_finsetSum _ fun r _ =>
    (((hU r).continuousOn_derivWithin.comp (continuous_apply r).continuousOn
      fun _ (hy : _ ∈ Icc 0 X) => hy.1 r).sub continuousOn_const).mul (by fun_prop)
  have hΦ_zero : ∀ y ∈ Icc 0 X, Φ y = 0 → y = xStar := fun y hy hΦy => funext fun r => by
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hterm_nn r (y r) (hy.1 r)).mp hΦy r
      (Finset.mem_univ r)
    rcases mul_eq_zero.mp hr with h | h
    · exact (hanti r).injOn (hy.1 r) (hxStar0 r) (sub_eq_zero.mp h)
    · exact (sub_eq_zero.mp h).symm
  have hφ_lim : Tendsto (fun t => Φ (x t)) atTop (𝓝 0) :=
    tendsto_zero_of_lyapunov_pointwise_le_neg (pStar := pStar) hp
      (fun t ht => Finset.sum_nonneg fun r _ => hterm_nn r _ (hx0 t ht r))
      (fun s hs0 => (hdrift s hs0).trans <| by
        simp only [Φ, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun r _ => by
          linarith [(myopic_rate_term_le (hU r) (hx0 s hs0 r) (hxStar0 r) (hctrl_le s hs0 r)
            (hctrl_eq s hs0 r) (hxStar_le r) (hxStar_eq r)).1])
      ((hK.uniformContinuousOn_of_continuous hΦ_cont).comp hx_uc hxK)
  have hx_lim : Tendsto x atTop (𝓝 xStar) :=
    tendsto_of_tendsto_comp_zero hK hΦ_cont hΦ_zero
      (eventually_atTop.mpr ⟨0, fun t ht => hxK ht⟩) hφ_lim
  have hq_lim : ∀ r, 0 < xStar r →
      Tendsto (fun t => M.routePrice (p t) r) atTop (𝓝 (M.routePrice pStar r)) := by
    intro r hxStar_pos
    have hxr : Tendsto (fun t => x t r) atTop (𝓝[Ici 0] (xStar r)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_pi_nhds.mp hx_lim r, eventually_atTop.mpr ⟨0, fun t ht => hx0 t ht r⟩⟩
    have hcomp := ((hU r).continuousOn_derivWithin _ (hxStar0 r)).tendsto.comp hxr
    rw [hxStar_eq r hxStar_pos] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_atTop.mpr ⟨0, fun _ ht => ht⟩,
      (tendsto_pi_nhds.mp hx_lim r).eventually (Ioi_mem_nhds hxStar_pos)] with t ht hxpos
    exact hctrl_eq t ht r hxpos
  exact ⟨hx_lim, hq_lim, fun hxpos hinj =>
    M.tendsto_price_of_tendsto_routePrice hinj (tendsto_pi_nhds.mpr fun r => hq_lim r (hxpos r))⟩

/-! ### Wireline Carathéodory dual price trajectories (Eqs. (22.13)–(22.15)) -/

/-- A dual congestion-control price trajectory `p : ℝ → L → ℝ` driven by source rates
`x : ℝ → R → ℝ` on `[0, ∞)`: prices stay nonnegative and satisfy the Carathéodory integral form of
the projected excess-demand ODE `ṗ_l(t) = (y_l(t) - c_l)^+_{p_l(t)}`
([OzdaglarSrikant2007], §22.1, Eq. (22.13), p. 575). Using the integral (absolutely continuous)
formulation accommodates corners where a positive link price hits the projection boundary `p_l = 0`
under negative excess demand. -/
@[expose] def IsDualPriceTrajectory [Fintype R] [DecidableEq L]
    (x : ℝ → R → ℝ) (p : ℝ → L → ℝ) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p t l) ∧
  ∀ l, ∀ t ∈ Ici (0 : ℝ),
    IntervalIntegrable
      (fun s => projDrift (M.linkLoad (x s) l - M.capacity l) (p s l)) volume 0 t ∧
    p t l = p 0 l +
      ∫ s in (0 : ℝ)..t, projDrift (M.linkLoad (x s) l - M.capacity l) (p s l)

private theorem dual_lyapunov_integrand_le [Fintype R] [Fintype L] [DecidableEq L]
    {x xStar : R → ℝ} {p pStar : L → ℝ}
    (hxStar : M.IsFeasible xStar) (hp : ∀ l, 0 ≤ p l) (hpStar : ∀ l, 0 ≤ pStar l)
    (hcs : ∀ l, pStar l * (M.linkLoad xStar l - M.capacity l) = 0) :
    ∑ l, (p l - pStar l) * projDrift (M.linkLoad x l - M.capacity l) (p l) ≤
      ∑ r, (M.routePrice p r - M.routePrice pStar r) * (x r - xStar r) := by
  calc ∑ l, (p l - pStar l) * projDrift (M.linkLoad x l - M.capacity l) (p l)
      ≤ ∑ l, (p l - pStar l) * (M.linkLoad x l - M.capacity l) :=
        Finset.sum_le_sum fun l _ => mul_projDrift_le (hp l) (hpStar l)
    _ ≤ ∑ l, (p l - pStar l) * (M.linkLoad x l - M.linkLoad xStar l) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have h1 : p l * (M.linkLoad xStar l - M.capacity l) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hp l) (sub_nonpos.mpr (hxStar.2 l))
        have h2 := hcs l
        linarith
    _ = ∑ r, (M.routePrice p r - M.routePrice pStar r) * (x r - xStar r) :=
        (M.sum_routePrice_sub_mul_eq_sum_price_sub_mul_linkLoad p pStar x xStar).symm

/-- Shared integral Lyapunov drift bound from a pointwise drift bound against the route inner
product (used for both wireline and wireless Carathéodory trajectories). -/
theorem lyapunov_sub_le_integral_of_pointwise [Fintype R] [Fintype L]
    {x : ℝ → R → ℝ} {p d : ℝ → L → ℝ} {xStar : R → ℝ} {pStar : L → ℝ}
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hab : a ≤ b)
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => d s l) volume 0 t ∧
        p t l = p 0 l + ∫ s in (0 : ℝ)..t, d s l)
    (hx_int : ∀ r, IntervalIntegrable (fun s => x s r) volume a b)
    (hpoint : ∀ s ∈ Icc a b,
      ∑ l, (p s l - pStar l) * d s l ≤
        ∑ r, (M.routePrice (p s) r - M.routePrice pStar r) * (x s r - xStar r)) :
    lyapunov pStar (p b) - lyapunov pStar (p a) ≤
      ∫ s in a..b, ∑ r, (M.routePrice (p s) r - M.routePrice pStar r) * (x s r - xStar r) := by
  have hb : b ∈ Ici (0 : ℝ) := ha.trans hab
  obtain ⟨hint, heq⟩ := lyapunov_sub_eq_integral (pStar := pStar) hp ha hb
  rw [heq]
  have hrhs_int : IntervalIntegrable
      (fun s => ∑ r, (M.routePrice (p s) r - M.routePrice pStar r) * (x s r - xStar r))
      volume a b := by
    simpa only [Finset.sum_fn, Pi.sub_apply, NetworkUtilityModel.routePrice] using
      IntervalIntegrable.sum Finset.univ fun r _ =>
      ((hx_int r).sub (intervalIntegrable_const (c := xStar r))).continuousOn_mul
        ((continuousOn_finsetSum _ fun l _ => continuousOn_of_integral_traj (hp l) ha hb).sub
          continuousOn_const)
  exact intervalIntegral.integral_mono_on hab hint hrhs_int hpoint

/-- **Dual congestion-control integral Lyapunov drift inequality** ([OzdaglarSrikant2007], §22.1,
pp. 575–576, steps (a)–(b)): along any Carathéodory dual price trajectory `p` with locally
integrable rates `x`, for all `0 ≤ a ≤ b`,
`lyapunov pStar (p b) - lyapunov pStar (p a)` is bounded above by
`∫ s in a..b, ∑ r, (q_r(s) - q*_r) (x_r(s) - x*_r)`. -/
theorem IsDualPriceTrajectory.lyapunov_sub_le_integral [Fintype R] [Fintype L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x : ℝ → R → ℝ} {p : ℝ → L → ℝ}
    (htraj : M.IsDualPriceTrajectory x p) {xStar : R → ℝ} {pStar : L → ℝ}
    (hxStar : M.IsFeasible xStar) (hpStar : ∀ l, 0 ≤ pStar l)
    (hcs : ∀ l, pStar l * (M.linkLoad xStar l - M.capacity l) = 0)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hab : a ≤ b)
    (hx_int : ∀ r, IntervalIntegrable (fun s => x s r) volume a b) :
    lyapunov pStar (p b) - lyapunov pStar (p a) ≤
      ∫ s in a..b, ∑ r, (M.routePrice (p s) r - M.routePrice pStar r) * (x s r - xStar r) :=
  M.lyapunov_sub_le_integral_of_pointwise ha hab htraj.2 hx_int fun s hs =>
    M.dual_lyapunov_integrand_le hxStar (htraj.1 s (ha.trans hs.1)) hpStar hcs

/-- Per-route Lyapunov drift term under fixed bids `x_r = w_r / q_r`:
`(q_r - q*_r) (w_r / q_r - x*_r) = -(w_r / (q_r q*_r)) (q_r - q*_r)^2`. -/
private theorem IsWeightedPropFairKKT.fixedBid_drift_eq [Fintype R] [DecidableEq L]
    {M : NetworkUtilityModel R L} {w xStar : R → ℝ} {pStar : L → ℝ} (hw : ∀ r, 0 < w r)
    (hkkt : M.IsWeightedPropFairKKT w xStar pStar) {q : ℝ} (hq : 0 < q) (r : R) :
    (q - M.routePrice pStar r) * (w r / q - xStar r) =
      -(w r / (q * M.routePrice pStar r) * (q - M.routePrice pStar r) ^ 2) := by
  rw [hkkt.rate_eq_div hw r]
  field_simp [hq.ne', (hkkt.routePrice_pos hw r).ne']
  ring

/-- **Lyapunov stability for fixed-bid dual congestion control** ([OzdaglarSrikant2007], §22.1,
Eqs. (22.13)–(22.14), pp. 575–576): under `x_r(t) = w_r / q_r(t)`, `lyapunov pStar ∘ p` is
nonincreasing on `[0, ∞)`. -/
theorem IsDualPriceTrajectory.antitoneOn_lyapunov_of_fixedBids [Fintype R] [Fintype L]
    [DecidableEq L] {M : NetworkUtilityModel R L} {w : R → ℝ} {x : ℝ → R → ℝ} {p : ℝ → L → ℝ}
    {xStar : R → ℝ} {pStar : L → ℝ}
    (hw : ∀ r, 0 < w r) (hkkt : M.IsWeightedPropFairKKT w xStar pStar)
    (htraj : M.IsDualPriceTrajectory x p)
    (hqpos : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < M.routePrice (p t) r)
    (hctrl : ∀ t ∈ Ici (0 : ℝ), ∀ r, x t r = w r / M.routePrice (p t) r) :
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) := by
  refine antitoneOn_lyapunov_of_pointwise_nonpos htraj.2 fun t ht => ?_
  refine (M.dual_lyapunov_integrand_le hkkt.feasible (htraj.1 t ht) hkkt.price_nonneg
    hkkt.comp_slack).trans (Finset.sum_nonpos fun r _ => ?_)
  rw [hctrl t ht r, hkkt.fixedBid_drift_eq hw (hqpos t ht r)]
  exact neg_nonpos.mpr (mul_nonneg (div_nonneg (hw r).le
    (mul_nonneg (hqpos t ht r).le (hkkt.routePrice_pos hw r).le)) (sq_nonneg _))

/-- **Global asymptotic convergence of fixed-bid dual congestion control** ([OzdaglarSrikant2007],
§22.1, Eqs. (22.13)–(22.14), pp. 575–576): along any Carathéodory trajectory of
`ṗ_l = (y_l - c_l)^+_{p_l}` with `x_r = w_r / q_r`, route prices converge to `q*`, rates converge
to the unique weighted proportionally fair allocation `x*`, and under full row rank
(`Function.Injective M.routePrice`) link prices converge to `p*`. -/
theorem IsDualPriceTrajectory.tendsto_of_fixedBids [Fintype R] [Finite L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {w : R → ℝ} {x : ℝ → R → ℝ} {p : ℝ → L → ℝ}
    {xStar : R → ℝ} {pStar : L → ℝ}
    (hroute : ∀ r, (M.route r).Nonempty) (hcap : ∀ l, 0 < M.capacity l)
    (hw : ∀ r, 0 < w r) (hkkt : M.IsWeightedPropFairKKT w xStar pStar)
    (htraj : M.IsDualPriceTrajectory x p)
    (hqpos : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < M.routePrice (p t) r)
    (hctrl : ∀ t ∈ Ici (0 : ℝ), ∀ r, x t r = w r / M.routePrice (p t) r) :
    Tendsto (fun t => M.routePrice (p t)) atTop (𝓝 (M.routePrice pStar)) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (Function.Injective M.routePrice → Tendsto p atTop (𝓝 pStar)) := by
  let : Fintype L := Fintype.ofFinite L
  have hqStar_pos := hkkt.routePrice_pos hw
  have hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r := fun t ht r => by
    rw [hctrl t ht r]
    exact div_nonneg (hw r).le (hqpos t ht r).le
  let qMin : R → ℝ := fun r =>
    min (M.routePrice (p 0) r) (Finset.inf' (M.route r) (hroute r) fun l => w r / M.capacity l)
  have hqMin_pos : ∀ r, 0 < qMin r := fun r =>
    lt_min (hqpos 0 le_rfl r)
      ((Finset.lt_inf'_iff (hroute r)).mpr fun l _ => div_pos (hw r) (hcap l))
  have hq_ge : ∀ t ∈ Ici (0 : ℝ), ∀ r, qMin r ≤ M.routePrice (p t) r := fun t ht r =>
    M.routePrice_ge_of_fixedBid hroute hcap htraj.2 hx0 r (fun s hs => hqpos s hs r)
      (fun _ _ h => h) (fun s hs => (hctrl s hs r).ge) t ht
  have hx_le : ∀ t ∈ Ici (0 : ℝ), ∀ r, x t r ≤ w r / qMin r := fun t ht r => by
    rw [hctrl t ht r]
    exact div_le_div_of_nonneg_left (hw r).le (hqMin_pos r) (hq_ge t ht r)
  have hanti := htraj.antitoneOn_lyapunov_of_fixedBids hw hkkt hqpos hctrl
  have hp_le : ∀ t ∈ Ici (0 : ℝ), ∀ l, p t l ≤ pStar l + Real.sqrt (2 * lyapunov pStar (p 0)) := by
    intro t ht l
    have hVle := hanti (mem_Ici.mpr le_rfl) ht ht
    have hsq : (p t l - pStar l) ^ 2 ≤ 2 * lyapunov pStar (p 0) := by
      have h1 : (p t l - pStar l) ^ 2 ≤ ∑ l', (p t l' - pStar l') ^ 2 :=
        Finset.single_le_sum (f := fun l' => (p t l' - pStar l') ^ 2)
          (fun l' _ => sq_nonneg _) (Finset.mem_univ l)
      unfold lyapunov at hVle ⊢
      linarith
    have habs : |p t l - pStar l| ≤ Real.sqrt (2 * lyapunov pStar (p 0)) :=
      (Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt hsq
    linarith [(abs_le.mp habs).2]
  let Qmax : R → ℝ := fun r =>
    ∑ l ∈ M.route r, (pStar l + Real.sqrt (2 * lyapunov pStar (p 0)))
  have hq_le : ∀ t ∈ Ici (0 : ℝ), ∀ r, M.routePrice (p t) r ≤ Qmax r := fun t ht r =>
    Finset.sum_le_sum fun l _ => hp_le t ht l
  have hQmax_pos : ∀ r, 0 < Qmax r := fun r => lt_of_lt_of_le (hqpos 0 le_rfl r) (hq_le 0 le_rfl r)
  have hq_uc : UniformContinuousOn (fun t => M.routePrice (p t)) (Ici 0) :=
    uniformContinuousOn_pi (M.uniformContinuousOn_routePrice_of_bounded htraj.2
      (fun t ht r => ⟨hx0 t ht r, hx_le t ht r⟩) (fun _ _ l => ⟨(hcap l).le, le_rfl⟩))
  let c : R → ℝ := fun r => w r / (Qmax r * M.routePrice pStar r)
  have hc_pos : ∀ r, 0 < c r := fun r => div_pos (hw r) (mul_pos (hQmax_pos r) (hqStar_pos r))
  let Ψ : (R → ℝ) → ℝ := fun z => ∑ r, c r * (z r - M.routePrice pStar r) ^ 2
  have hΨ_cont : Continuous Ψ := by fun_prop
  have hK : IsCompact (Icc 0 Qmax) := isCompact_Icc
  have hqK : MapsTo (fun t => M.routePrice (p t)) (Ici 0) (Icc 0 Qmax) := fun t ht =>
    ⟨fun r => (hqpos t ht r).le, fun r => hq_le t ht r⟩
  have hΨ_zero : ∀ z ∈ Icc 0 Qmax, Ψ z = 0 → z = M.routePrice pStar := fun z _ hz => funext fun r =>
    sub_eq_zero.mp <| (pow_eq_zero_iff two_ne_zero).mp <|
      ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        mul_nonneg (hc_pos r).le (sq_nonneg _)).mp hz r (Finset.mem_univ r))).resolve_left
          (hc_pos r).ne')
  have hφ_lim : Tendsto (fun t => Ψ (M.routePrice (p t))) atTop (𝓝 0) :=
    tendsto_zero_of_lyapunov_pointwise_le_neg (pStar := pStar) htraj.2
      (fun _ _ => Finset.sum_nonneg fun r _ => mul_nonneg (hc_pos r).le (sq_nonneg _))
      (fun s hs0 => (M.dual_lyapunov_integrand_le hkkt.feasible (htraj.1 s hs0) hkkt.price_nonneg
        hkkt.comp_slack).trans <| by
          simp only [Ψ, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun r _ => ?_
          rw [hctrl s hs0 r, hkkt.fixedBid_drift_eq hw (hqpos s hs0 r)]
          have hcoef : c r ≤ w r / (M.routePrice (p s) r * M.routePrice pStar r) :=
            div_le_div_of_nonneg_left (hw r).le (mul_pos (hqpos s hs0 r) (hqStar_pos r))
              (mul_le_mul_of_nonneg_right (hq_le s hs0 r) (hqStar_pos r).le)
          nlinarith [sq_nonneg (M.routePrice (p s) r - M.routePrice pStar r)])
      ((hK.uniformContinuousOn_of_continuous hΨ_cont.continuousOn).comp hq_uc hqK)
  have hq_lim : Tendsto (fun t => M.routePrice (p t)) atTop (𝓝 (M.routePrice pStar)) :=
    tendsto_of_tendsto_comp_zero hK hΨ_cont.continuousOn hΨ_zero
      (eventually_atTop.mpr ⟨0, fun t ht => hqK ht⟩) hφ_lim
  have hx_lim : Tendsto x atTop (𝓝 xStar) := tendsto_pi_nhds.mpr fun r => by
    rw [hkkt.rate_eq_div hw r]
    exact (tendsto_const_nhds.div (tendsto_pi_nhds.mp hq_lim r) (hqStar_pos r).ne').congr'
      (eventually_atTop.mpr ⟨0, fun t ht => (hctrl t ht r).symm⟩)
  exact ⟨hq_lim, hx_lim, fun hinj => M.tendsto_price_of_tendsto_routePrice hinj hq_lim⟩

/-- **Lyapunov stability for myopic dual congestion control** ([OzdaglarSrikant2007], §22.1,
Eqs. (22.13), (22.15), pp. 575–576): under myopic price-taking complementary slackness
(`U'_r(x_r(t)) ≤ q_r(t)` with equality whenever `0 < x_r(t)`) for admissible utilities,
`lyapunov pStar ∘ p` is nonincreasing on `[0, ∞)` along any Carathéodory dual trajectory. -/
theorem IsDualPriceTrajectory.antitoneOn_lyapunov_of_myopic [Fintype R] [Fintype L]
    [DecidableEq L] {M : NetworkUtilityModel R L} {x : ℝ → R → ℝ} {p : ℝ → L → ℝ}
    {xStar : R → ℝ} {pStar : L → ℝ}
    (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    (hkkt : M.IsKKT xStar pStar)
    (htraj : M.IsDualPriceTrajectory x p)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    (hctrl_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (M.utility r) (Ici 0) (x t r) ≤ M.routePrice (p t) r)
    (hctrl_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x t r → derivWithin (M.utility r) (Ici 0) (x t r) = M.routePrice (p t) r) :
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) :=
  antitoneOn_lyapunov_of_pointwise_nonpos htraj.2 fun t ht =>
    (M.dual_lyapunov_integrand_le hkkt.feasible (htraj.1 t ht) hkkt.price_nonneg
      hkkt.comp_slack).trans <|
      Finset.sum_nonpos fun r _ =>
        let h := myopic_rate_term_le (hU r) (hx0 t ht r) (hkkt.feasible.1 r)
          (hctrl_le t ht r) (hctrl_eq t ht r) (hkkt.deriv_le r) (hkkt.deriv_eq_of_pos r)
        h.1.trans h.2

/-- **Global asymptotic convergence of myopic dual congestion control** ([OzdaglarSrikant2007],
§22.1, Eqs. (22.13), (22.15), pp. 575–576): for strictly concave admissible utilities, any
Carathéodory trajectory of `ṗ_l = (y_l - c_l)^+_{p_l}` under myopic price-taking rate control
(`U'_r(x_r) ≤ q_r` with equality at `0 < x_r`) satisfies global rate convergence `x(t) → x*`,
route-price convergence `q_r(t) → q*_r` for every route with `0 < x*_r`, and under `0 < x*` and
full row rank (`Function.Injective M.routePrice`) link-price convergence `p(t) → p*`. -/
theorem IsDualPriceTrajectory.tendsto_of_myopic [Fintype R] [Finite L] [DecidableEq L]
    {M : NetworkUtilityModel R L} {x : ℝ → R → ℝ} {p : ℝ → L → ℝ}
    {xStar : R → ℝ} {pStar : L → ℝ}
    (hcap : ∀ l, 0 ≤ M.capacity l)
    (hU : ∀ r, IsAdmissibleUtility (M.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (M.utility r))
    (hkkt : M.IsKKT xStar pStar)
    (htraj : M.IsDualPriceTrajectory x p)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    (hctrl_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (M.utility r) (Ici 0) (x t r) ≤ M.routePrice (p t) r)
    (hctrl_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x t r → derivWithin (M.utility r) (Ici 0) (x t r) = M.routePrice (p t) r) :
    Tendsto x atTop (𝓝 xStar) ∧
      (∀ r, 0 < xStar r →
        Tendsto (fun t => M.routePrice (p t) r) atTop (𝓝 (M.routePrice pStar r))) ∧
      ((∀ r, 0 < xStar r) → Function.Injective M.routePrice → Tendsto p atTop (𝓝 pStar)) := by
  let : Fintype L := Fintype.ofFinite L
  exact M.tendsto_of_myopic_drift hU hstrict hkkt.feasible.1 hkkt.deriv_le
    hkkt.deriv_eq_of_pos htraj.2 (fun _ _ l => ⟨hcap l, le_rfl⟩) hx0 hctrl_le hctrl_eq
    fun t ht => M.dual_lyapunov_integrand_le hkkt.feasible (htraj.1 t ht) hkkt.price_nonneg
      hkkt.comp_slack

end NetworkUtilityModel

end Cslib.GameTheory
