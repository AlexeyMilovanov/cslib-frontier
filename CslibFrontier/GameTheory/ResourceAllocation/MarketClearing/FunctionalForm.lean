/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing.Basic
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separable functional form of regular smooth market-clearing mechanisms

This module formalizes Steps 1–5 of the Johari–Tsitsiklis characterization theorem
([Johari2007], §21.3, Theorem 21.10; [JohariTsitsiklis2009]): every regular smooth
market-clearing mechanism `D ∈ 𝒟` (`IsRegularMarketClearing`) has the separable form
`D(p, θ) = θ / B(p)`, where `B = priceScale D` is concave, strictly increasing, and
differentiable on `(0, ∞)` and its inverse `Λ = invPriceScale D` is convex, strictly increasing,
differentiable on `(0, ∞)`, and satisfies the elasticity inequality `Λ(μ) ≤ μ Λ'(μ)`.

## Main definitions

* `Cslib.GameTheory.priceScale`: inverse unit demand `B(p) = (D p 1)⁻¹`.
* `Cslib.GameTheory.invPriceScale`: inverse price scale `Λ(μ)` inverting `priceScale D` on
  `(0, ∞)`.

## Main results

* `Cslib.GameTheory.IsRegularMarketClearing.demand_eq_div_priceScale`,
  `clearingPrice_eq_iff_priceScale`, `clearingPrice_eq_invPriceScale`: separable demand
  `D(p, θ) = θ / B(p)` and clearing-price characterization.
* `Cslib.GameTheory.IsRegularMarketClearing.priceScale_pos`, `priceScale_strictMonoOn`,
  `priceScale_concaveOn`, `priceScale_differentiableOn`: regularity of `B = priceScale D`.
* `Cslib.GameTheory.IsRegularMarketClearing.invPriceScale_spec`, `invPriceScale_priceScale`,
  `invPriceScale_strictMonoOn`, `invPriceScale_convexOn`, `invPriceScale_differentiableOn`,
  `invPriceScale_le_mul_deriv`: inverse-scale identities, convexity, differentiability, and
  elasticity bound `Λ(μ) ≤ μ Λ'(μ)`.

## References

* [Johari2007]
* [JohariTsitsiklis2009]
-/

public section

open Filter Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Steps 1–4: price-taking concavity, linearity in bids, and payment convexity -/

section Steps1To4

private theorem concaveOn_of_tendsto {s : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hconc : ∀ n, ConcaveOn ℝ s (F n)) (hlim : ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ConcaveOn ℝ s f :=
  ⟨(hconc 0).1, fun x hx y hy a b ha hb hab =>
    le_of_tendsto_of_tendsto
      (((hlim x hx).const_smul a).add ((hlim y hy).const_smul b))
      (hlim _ ((hconc 0).1 hx hy ha hb hab))
      (Eventually.of_forall fun n => (hconc n).2 hx hy ha hb hab)⟩

/-- Step 1 of Theorem 21.10 ([Johari2007], p. 555): every mechanism `D ∈ 𝒟` yields concave
price-taking payoffs `t ↦ u (D μ t) - μ * D μ t` on `[0, ∞)`. -/
private theorem IsRegularMarketClearing.concaveOn_priceTaking {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {μ : ℝ} (hμ : 0 < μ) {u : ℝ → ℝ}
    (hu : IsAdmissibleUtility u) :
    ConcaveOn ℝ (Ici 0) (fun t => u (D μ t) - μ * D μ t) := by
  have ha_pos : 0 < D μ 0 + 1 := by linarith [hD.smooth.nonneg μ hμ 0 le_rfl]
  obtain ⟨θStar, hθStar0, hDStar⟩ := hD.surjective_demand μ hμ (D μ 0 + 1) ha_pos.le
  have hθStar_pos : 0 < θStar := hθStar0.lt_of_ne fun h0 => by linarith [h0 ▸ hDStar]
  set g : ℝ → ℝ := fun p => D p θStar
  have hgμ_pos : 0 < g μ := by simpa only [g, hDStar] using ha_pos
  have hg_cont : ContinuousOn g (Ioi 0) := hD.smooth.continuousOn_price hθStar0
  have hnhds : {p : ℝ | 0 < p ∧ 0 < g p} ∈ 𝓝 μ :=
    Filter.inter_mem (Ioi_mem_nhds hμ)
      ((hg_cont.continuousAt (Ioi_mem_nhds hμ)).preimage_mem_nhds (Ioi_mem_nhds hgμ_pos))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  set δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hIcc_pos : ∀ p ∈ Icc (μ - δ) (μ + δ), 0 < p ∧ 0 < g p := fun p hp =>
    hr_ball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [δ] at hp
      constructor <;> linarith [hp.1, hp.2])
  have hg_inj : InjOn g (Icc (μ - δ) (μ + δ)) := fun p₁ hp₁ p₂ hp₂ heq =>
    (hD.smooth.existsUnique_clearingPrice 2 le_rfl (2 * g p₁) (by linarith [(hIcc_pos p₁ hp₁).2])
      (fun _ => θStar) (fun _ => hθStar0) ⟨0, hθStar_pos.ne'⟩).unique
      ⟨(hIcc_pos p₁ hp₁).1, by simp [g, two_mul]⟩
      ⟨(hIcc_pos p₂ hp₂).1, by simp [g, ← heq, two_mul]⟩
  have hg_mono : StrictMonoOn g (Icc (μ - δ) (μ + δ)) ∨ StrictAntiOn g (Icc (μ - δ) (μ + δ)) :=
    (hg_cont.mono fun p hp => (hIcc_pos p hp).1).strictMonoOn_of_injOn_Icc' (by linarith) hg_inj
  set bg : ∀ n : ℕ, Fin (n + 2) → ℝ := fun _ _ => θStar
  set Cseq : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) * g μ
  have hCseq_pos : ∀ n, 0 < Cseq n := fun n => mul_pos (by positivity) hgμ_pos
  have hconc_n : ∀ n : ℕ, ConcaveOn ℝ (Ici 0)
      (fun t => marketPayoff D ⟨Cseq n, fun _ => u⟩ (Function.update (bg n) 0 t) 0) := fun n =>
    hD.concaveOn_payoff_nonneg (n + 2) (by omega) (Cseq n) (hCseq_pos n) u hu 0 (bg n)
      (fun _ => hθStar0) ⟨Fin.succ 0, Fin.succ_ne_zero 0, hθStar_pos.ne'⟩
  refine concaveOn_of_tendsto hconc_n fun t (ht0 : 0 ≤ t) => ?_
  set pseq : ℕ → ℝ := fun n => clearingPrice D (Cseq n) (Function.update (bg n) 0 t)
  have hupd0 : ∀ n i, 0 ≤ Function.update (bg n) 0 t i := fun n =>
    le_update_iff.2 ⟨ht0, fun _ _ => hθStar0⟩
  have hupd_ne : ∀ n, ∃ i, Function.update (bg n) 0 t i ≠ 0 := fun n =>
    ⟨Fin.succ 0, by simp [bg, hθStar_pos.ne']⟩
  have hsum_upd : ∀ n p, ∑ r : Fin (n + 2), D p (Function.update (bg n) 0 t r) =
      D p t + ((n + 1 : ℕ) : ℝ) * g p := fun n p => by
    rw [Fin.sum_univ_succ]
    simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), bg,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, g]
  have hp_tendsto : Tendsto pseq atTop (𝓝 μ) := by
    rw [Metric.tendsto_atTop]
    intro ε₀ hε₀
    set ε := min (ε₀ / 2) δ
    have hε_pos : 0 < ε := lt_min (half_pos hε₀) hδ_pos
    have hsub_δ : Icc (μ - ε) (μ + ε) ⊆ Icc (μ - δ) (μ + δ) :=
      Icc_subset_Icc (by linarith [min_le_right (ε₀ / 2) δ]) (by linarith [min_le_right (ε₀ / 2) δ])
    have hsub_Ioi : Icc (μ - ε) (μ + ε) ⊆ Ioi 0 := fun p hp => (hIcc_pos p (hsub_δ hp)).1
    obtain ⟨L, H, hLH, hL_lt, hH_gt⟩ :
        ∃ L H, uIcc L H = Icc (μ - ε) (μ + ε) ∧ g L < g μ ∧ g μ < g H := by
      rcases hg_mono with hm | ha
      · exact ⟨μ - ε, μ + ε, uIcc_of_le (by linarith),
          hm (hsub_δ ⟨le_rfl, by linarith⟩) (hsub_δ ⟨by linarith, by linarith⟩) (by linarith),
          hm (hsub_δ ⟨by linarith, by linarith⟩) (hsub_δ ⟨by linarith, le_rfl⟩) (by linarith)⟩
      · exact ⟨μ + ε, μ - ε, uIcc_of_ge (by linarith),
          ha (hsub_δ ⟨by linarith, by linarith⟩) (hsub_δ ⟨by linarith, le_rfl⟩) (by linarith),
          ha (hsub_δ ⟨le_rfl, by linarith⟩) (hsub_δ ⟨by linarith, by linarith⟩) (by linarith)⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (D L t / (g μ - g L))
    refine ⟨N, fun n hn => ?_⟩
    have hlow : D L t + ((n + 1 : ℕ) : ℝ) * g L ≤ Cseq n := by
      have hn_gt : D L t / (g μ - g L) < ((n + 1 : ℕ) : ℝ) :=
        hN.trans_le (Nat.cast_le.2 (Nat.le_succ_of_le hn))
      nlinarith [(div_lt_iff₀ (sub_pos.2 hL_lt)).1 hn_gt]
    have hhigh : Cseq n ≤ D H t + ((n + 1 : ℕ) : ℝ) * g H := by
      nlinarith [hD.smooth.nonneg _ (hsub_Ioi (hLH ▸ right_mem_uIcc)) t ht0]
    have hH_cont : ContinuousOn (fun p => D p t + ((n + 1 : ℕ) : ℝ) * g p) (uIcc L H) :=
      hLH.symm ▸ (((hD.smooth.continuousOn_price ht0).mono hsub_Ioi).add
        (continuousOn_const.mul (hg_cont.mono hsub_Ioi)))
    obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_uIcc hH_cont (mem_uIcc_of_le hlow hhigh)
    rw [hLH] at hq_mem
    have hp_eq : pseq n = q :=
      (hD.smooth.clearingPrice_eq_iff (by simp) (hCseq_pos n) (hupd0 n) (hupd_ne n)).2
        ⟨hsub_Ioi hq_mem, (hsum_upd n q).trans hq_eq⟩
    rw [hp_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hq_mem.1, min_le_left (ε₀ / 2) δ],
      by linarith [hq_mem.2, min_le_left (ε₀ / 2) δ]⟩
  have hD_tendsto : Tendsto (fun n => D (pseq n) t) atTop (𝓝 (D μ t)) :=
    ((hD.smooth.continuousOn_price ht0).continuousAt (Ioi_mem_nhds hμ)).tendsto.comp hp_tendsto
  have hu_tendsto : Tendsto (fun n => u (D (pseq n) t)) atTop (𝓝 (u (D μ t))) :=
    (hu.continuousOn (D μ t) (hD.smooth.nonneg μ hμ t ht0)).tendsto.comp <|
      tendsto_nhdsWithin_iff.2 ⟨hD_tendsto,
        (hp_tendsto.eventually (Ioi_mem_nhds hμ)).mono fun n hn =>
          hD.smooth.nonneg (pseq n) hn t ht0⟩
  simpa only [marketPayoff_apply, marketAllocation_apply, Function.update_self] using
    hu_tendsto.sub (hp_tendsto.mul hD_tendsto)

/-- A function on `[0, ∞)` that is both concave and convex is affine:
`f θ = (f 1 - f 0) * θ + f 0`. -/
private theorem eq_affine_of_concaveOn_convexOn_Ici {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ici 0) f) (hconv : ConvexOn ℝ (Ici 0) f) {θ : ℝ} (hθ : 0 ≤ θ) :
    f θ = (f 1 - f 0) * θ + f 0 := by
  have heq : ∀ {z a : ℝ}, 0 ≤ z → 0 ≤ a → a ≤ 1 →
      f (a * z) = (1 - a) * f 0 + a * f z := fun {z a} hz ha ha1 => by
    have h1 := hconc.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hz (sub_nonneg.2 ha1) ha (by ring)
    have h2 := hconv.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hz (sub_nonneg.2 ha1) ha (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at h1 h2
    linarith
  rcases le_or_gt θ 1 with hle1 | hgt1
  · linarith [show f θ = (1 - θ) * f 0 + θ * f 1 by
      simpa only [mul_one] using heq zero_le_one hθ hle1]
  · have hθ_pos : 0 < θ := zero_lt_one.trans hgt1
    have h1 := heq hθ (by positivity : 0 ≤ 1 / θ) ((div_le_one hθ_pos).2 hgt1.le)
    rw [one_div, inv_mul_cancel₀ hθ_pos.ne'] at h1
    have hmul := congrArg (θ * ·) h1
    field_simp [hθ_pos.ne'] at hmul
    linarith

/-- Step 2 of Theorem 21.10 ([Johari2007], p. 555): for every `p > 0` and `θ ≥ 0`,
`D p θ = θ * D p 1` with `0 < D p 1`. -/
private theorem IsRegularMarketClearing.demand_eq_mul_unit {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {p : ℝ} (hp : 0 < p) :
    0 < D p 1 ∧ ∀ θ, 0 ≤ θ → D p θ = θ * D p 1 := by
  have hconc1 : ConcaveOn ℝ (Ici 0) (D p) :=
    (hD.concaveOn_priceTaking hp
      (KellyGame.isAdmissibleUtility_linear (by linarith : 0 < p + 1))).congr fun t _ => by ring
  have hconv1 : ConvexOn ℝ (Ici 0) (D p) :=
    ((hD.concaveOn_priceTaking hp (KellyGame.isAdmissibleUtility_linear (half_pos hp))).neg.smul
      (by positivity : 0 ≤ 2 / p)).congr fun t _ => by
        simp only [smul_eq_mul, Pi.neg_apply]
        field_simp [hp.ne']
        ring
  have haff : ∀ θ, 0 ≤ θ → D p θ = (D p 1 - D p 0) * θ + D p 0 :=
    fun θ hθ => eq_affine_of_concaveOn_convexOn_Ici hconc1 hconv1 hθ
  set a := D p 1 - D p 0
  set b := D p 0
  have hb0 : 0 ≤ b := hD.smooth.nonneg p hp 0 le_rfl
  have ha0 : 0 ≤ a := by
    by_contra hlt
    push Not at hlt
    have ht : 0 ≤ (b + 1) / (-a) := div_nonneg (by linarith) (by linarith)
    have hnn := hD.smooth.nonneg p hp _ ht
    rw [haff _ ht] at hnn
    have : a * ((b + 1) / (-a)) + b = -1 := by
      field_simp [hlt.ne]
      ring
    linarith
  obtain ⟨θ₀, hθ₀, hd0⟩ := hD.surjective_demand p hp 0 le_rfl
  rw [haff θ₀ hθ₀] at hd0
  have hb_eq : b = 0 := by linarith [mul_nonneg ha0 hθ₀]
  have ha_eq : a = D p 1 := by
    dsimp only [a, b] at hb_eq ⊢
    linarith
  obtain ⟨θ₁, hθ₁, hd1⟩ := hD.surjective_demand p hp 1 zero_le_one
  rw [haff θ₁ hθ₁, hb_eq, add_zero, ha_eq] at hd1
  have hDp1_pos : 0 < D p 1 := (hD.smooth.nonneg p hp 1 zero_le_one).lt_of_ne fun h0 => by
    simp [← h0] at hd1
  exact ⟨hDp1_pos, fun θ hθ => by
    rw [haff θ hθ, hb_eq, ha_eq]
    ring⟩

private theorem convexOn_payment_of_payoff {s : Set ℝ} {a w : ℝ → ℝ}
    (hconc : ∀ n : ℕ, ConcaveOn ℝ s (fun t => 1 / ((n : ℝ) + 1) * a t - w t)) :
    ConvexOn ℝ s w :=
  (concaveOn_of_tendsto hconc fun t _ => by
    simpa only [zero_mul, zero_sub] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (a t)).sub_const (w t)).neg.congr
    fun t _ => neg_neg (w t)

/-- Step 4 of Theorem 21.10 ([Johari2007], p. 556): user `r`'s equilibrium payment
`p_D(θ) D(p_D(θ), θ_r)` is convex in `θ_r` when `θ_{-r} = 0`. -/
private theorem IsRegularMarketClearing.convexOn_payment_pos {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {R : ℕ} (hR : 2 ≤ R) {C : ℝ} (hC : 0 < C)
    (r : Fin R) {θ : Fin R → ℝ} (hzero : ∀ s, s ≠ r → θ s = 0) :
    ConvexOn ℝ (Ioi 0)
      (fun t => clearingPrice D C (Function.update θ r t) *
        marketAllocation D C (Function.update θ r t) r) :=
  convexOn_payment_of_payoff
    (a := fun t => marketAllocation D C (Function.update θ r t) r) fun n =>
      (hD.concaveOn_payoff_pos R hR C hC _
        (KellyGame.isAdmissibleUtility_linear (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
        r θ hzero).congr fun t _ => by simp only [marketPayoff_apply]

/-- Step 4 of Theorem 21.10 ([Johari2007], p. 556): user `r`'s equilibrium payment is convex in
`θ_r` on `[0, ∞)` when `θ_{-r} ≠ 0`. -/
private theorem IsRegularMarketClearing.convexOn_payment_nonneg {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {R : ℕ} (hR : 2 ≤ R) {C : ℝ} (hC : 0 < C)
    (r : Fin R) {θ : Fin R → ℝ} (hθ : ∀ s, 0 ≤ θ s) (hnz : ∃ s, s ≠ r ∧ θ s ≠ 0) :
    ConvexOn ℝ (Ici 0)
      (fun t => clearingPrice D C (Function.update θ r t) *
        marketAllocation D C (Function.update θ r t) r) :=
  convexOn_payment_of_payoff
    (a := fun t => marketAllocation D C (Function.update θ r t) r) fun n =>
      (hD.concaveOn_payoff_nonneg R hR C hC _
        (KellyGame.isAdmissibleUtility_linear (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
        r θ hθ hnz).congr fun t _ => by simp only [marketPayoff_apply]

end Steps1To4

/-! ### Step 5: `priceScale` (`B`) and `invPriceScale` (`Λ`) -/

section PriceScale

/-- The inverse price scale `B(p) = (D p 1)⁻¹` for a regular smooth market-clearing mechanism
`D ∈ 𝒟` (Step 5 of Theorem 21.10, [Johari2007], p. 556). -/
@[expose] noncomputable def priceScale (D : ℝ → ℝ → ℝ) (p : ℝ) : ℝ :=
  (D p 1)⁻¹

/-- The inverse of `priceScale D` on `(0, ∞)` (Step 5 of Theorem 21.10, [Johari2007], p. 556). -/
noncomputable def invPriceScale (D : ℝ → ℝ → ℝ) (μ : ℝ) : ℝ :=
  clearingPrice D 1 ![μ, 0]

namespace IsRegularMarketClearing

variable {D : ℝ → ℝ → ℝ}

theorem priceScale_pos (hD : IsRegularMarketClearing D) {p : ℝ} (hp : 0 < p) :
    0 < priceScale D p :=
  inv_pos.mpr (hD.demand_eq_mul_unit hp).1

theorem demand_eq_div_priceScale (hD : IsRegularMarketClearing D) {p : ℝ} (hp : 0 < p)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    D p θ = θ / priceScale D p := by
  rw [(hD.demand_eq_mul_unit hp).2 θ hθ, div_eq_mul_inv, priceScale, inv_inv]

theorem clearingPrice_eq_iff_priceScale {ι : Type*} [Fintype ι]
    (hD : IsRegularMarketClearing D) (hcard : 2 ≤ Fintype.card ι)
    {C : ℝ} (hC : 0 < C) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) {p : ℝ} :
    clearingPrice D C θ = p ↔ 0 < p ∧ priceScale D p = (∑ i, θ i) / C := by
  rw [hD.smooth.clearingPrice_eq_iff hcard hC hθ hne]
  refine and_congr_right fun hp => ?_
  have hsum_eq : ∑ i, D p (θ i) = (∑ i, θ i) / priceScale D p := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => hD.demand_eq_div_priceScale hp (hθ i)
  rw [hsum_eq, div_eq_iff (hD.priceScale_pos hp).ne', eq_div_iff hC.ne', mul_comm C]
  exact eq_comm

private theorem vec2_zero_nonneg_and_ne {x : ℝ} (hx : 0 < x) :
    (∀ i : Fin 2, 0 ≤ (![x, 0] : Fin 2 → ℝ) i) ∧ ∃ i : Fin 2, (![x, 0] : Fin 2 → ℝ) i ≠ 0 :=
  ⟨fun i => by fin_cases i <;> simp [hx.le], ⟨0, by simp [hx.ne']⟩⟩

theorem invPriceScale_spec (hD : IsRegularMarketClearing D) {μ : ℝ} (hμ : 0 < μ) :
    0 < invPriceScale D μ ∧ priceScale D (invPriceScale D μ) = μ := by
  obtain ⟨hθ0, hne⟩ := vec2_zero_nonneg_and_ne hμ
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, div_one]
    using (hD.clearingPrice_eq_iff_priceScale le_rfl zero_lt_one hθ0 hne
      (p := invPriceScale D μ)).1 rfl

theorem invPriceScale_priceScale (hD : IsRegularMarketClearing D) {p : ℝ} (hp : 0 < p) :
    invPriceScale D (priceScale D p) = p := by
  obtain ⟨hθ0, hne⟩ := vec2_zero_nonneg_and_ne (hD.priceScale_pos hp)
  exact (hD.clearingPrice_eq_iff_priceScale le_rfl zero_lt_one hθ0 hne).2 ⟨hp, by simp⟩

theorem clearingPrice_eq_invPriceScale {ι : Type*} [Fintype ι]
    (hD : IsRegularMarketClearing D) (hcard : 2 ≤ Fintype.card ι)
    {C : ℝ} (hC : 0 < C) {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    clearingPrice D C θ = invPriceScale D ((∑ i, θ i) / C) :=
  (hD.clearingPrice_eq_iff_priceScale hcard hC hθ hne).2 <|
    hD.invPriceScale_spec <| div_pos
      (let ⟨i, hi⟩ := hne
       Finset.sum_pos' (fun j _ => hθ j) ⟨i, Finset.mem_univ _, (hθ i).lt_of_ne' hi⟩) hC

private theorem differentiableAt_priceScale (hD : IsRegularMarketClearing D) {p : ℝ} (hp : 0 < p) :
    DifferentiableAt ℝ (priceScale D) p :=
  (hD.smooth.differentiableAt_price_of_pos hp zero_lt_one).inv (hD.demand_eq_mul_unit hp).1.ne'

private theorem payment_twoUser_eq (hD : IsRegularMarketClearing D) {S t : ℝ}
    (hS : 0 ≤ S) (ht : 0 ≤ t) (htS : 0 < t + S) :
    clearingPrice D 1 (Function.update (![0, S] : Fin 2 → ℝ) 0 t) *
      marketAllocation D 1 (Function.update (![0, S] : Fin 2 → ℝ) 0 t) 0 =
      t / (t + S) * invPriceScale D (t + S) := by
  have h0 : ∀ i : Fin 2, 0 ≤ Function.update (![0, S] : Fin 2 → ℝ) 0 t i := fun i => by
    fin_cases i <;> simp [ht, hS]
  have hsum : ∑ i : Fin 2, Function.update (![0, S] : Fin 2 → ℝ) 0 t i = t + S := by
    simp [Fin.sum_univ_two]
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ htS.ne')
  have hp_eq : clearingPrice D 1 (Function.update (![0, S] : Fin 2 → ℝ) 0 t) =
      invPriceScale D (t + S) := by
    rw [hD.clearingPrice_eq_invPriceScale le_rfl zero_lt_one h0 ⟨i₀, hi₀⟩, hsum, div_one]
  rw [marketAllocation_apply, hp_eq, Function.update_self,
    hD.demand_eq_div_priceScale (hD.invPriceScale_spec htS).1 ht,
    (hD.invPriceScale_spec htS).2]
  ring

theorem invPriceScale_convexOn (hD : IsRegularMarketClearing D) :
    ConvexOn ℝ (Ioi 0) (invPriceScale D) :=
  (hD.convexOn_payment_pos le_rfl zero_lt_one 0 (θ := ![0, 0]) fun s hs => by
    fin_cases s
    · exact absurd rfl hs
    · rfl).congr fun t (ht : 0 < t) => by
      simpa only [add_zero, div_self ht.ne', one_mul] using
        hD.payment_twoUser_eq le_rfl ht.le (by linarith)

private theorem monotoneOn_invPriceScale_div (hD : IsRegularMarketClearing D) :
    MonotoneOn (fun y => invPriceScale D y / y) (Ioi 0) := by
  intro μ₁ (hμ₁ : 0 < μ₁) μ₂ _ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  set S := μ₁ / 2
  have hS : 0 < S := half_pos hμ₁
  have hconv_w := hD.convexOn_payment_nonneg le_rfl zero_lt_one 0 (θ := ![0, S])
    (fun s => by fin_cases s <;> simp [hS.le]) ⟨1, by decide, by simp [hS.ne']⟩
  have hsec := hconv_w.secant_mono_aux2 (le_rfl : (0 : ℝ) ∈ Ici 0)
    (show (0 : ℝ) ≤ μ₂ - S by dsimp only [S]; linarith) hS (by dsimp only [S]; linarith)
  have hw (t : ℝ) (ht : 0 ≤ t) := hD.payment_twoUser_eq hS.le ht (by linarith)
  rw [hw 0 le_rfl, hw S hS.le, hw (μ₂ - S) (by dsimp only [S]; linarith)] at hsec
  have h1 : S + S = μ₁ := add_halves μ₁
  have h2 : μ₂ - S + S = μ₂ := sub_add_cancel μ₂ S
  simp only [zero_div, zero_mul, sub_zero, h1, h2] at hsec
  have hl : S / μ₁ * invPriceScale D μ₁ / S = invPriceScale D μ₁ / μ₁ := by
    field_simp [hS.ne', hμ₁.ne']
  have hr : (μ₂ - S) / μ₂ * invPriceScale D μ₂ / (μ₂ - S) = invPriceScale D μ₂ / μ₂ := by
    field_simp [(by dsimp only [S]; linarith : μ₂ - S ≠ 0), (hμ₁.trans hlt).ne']
  rwa [hl, hr] at hsec

theorem invPriceScale_strictMonoOn (hD : IsRegularMarketClearing D) :
    StrictMonoOn (invPriceScale D) (Ioi 0) := fun μ₁ hμ₁ μ₂ hμ₂ hlt => by
  calc invPriceScale D μ₁
      = μ₁ * (invPriceScale D μ₁ / μ₁) := (mul_div_cancel₀ _ hμ₁.ne').symm
    _ < μ₂ * (invPriceScale D μ₁ / μ₁) :=
        mul_lt_mul_of_pos_right hlt (div_pos (hD.invPriceScale_spec hμ₁).1 hμ₁)
    _ ≤ μ₂ * (invPriceScale D μ₂ / μ₂) :=
        mul_le_mul_of_nonneg_left (hD.monotoneOn_invPriceScale_div hμ₁ hμ₂ hlt.le) hμ₂.le
    _ = invPriceScale D μ₂ := mul_div_cancel₀ _ hμ₂.ne'

theorem priceScale_strictMonoOn (hD : IsRegularMarketClearing D) :
    StrictMonoOn (priceScale D) (Ioi 0) := fun p₁ hp₁ p₂ hp₂ hlt => not_le.1 fun hle => by
  have h := hD.invPriceScale_strictMonoOn.monotoneOn (hD.priceScale_pos hp₂)
    (hD.priceScale_pos hp₁) hle
  rw [hD.invPriceScale_priceScale hp₁, hD.invPriceScale_priceScale hp₂] at h
  linarith

theorem priceScale_concaveOn (hD : IsRegularMarketClearing D) :
    ConcaveOn ℝ (Ioi 0) (priceScale D) :=
  ⟨convex_Ioi 0, fun p₁ hp₁ p₂ hp₂ a b ha hb hab => by
    have hμ : a • priceScale D p₁ + b • priceScale D p₂ ∈ Ioi (0 : ℝ) :=
      (convex_Ioi 0) (hD.priceScale_pos hp₁) (hD.priceScale_pos hp₂) ha hb hab
    have hΛ_le := hD.invPriceScale_convexOn.2 (hD.priceScale_pos hp₁) (hD.priceScale_pos hp₂)
      ha hb hab
    rw [hD.invPriceScale_priceScale hp₁, hD.invPriceScale_priceScale hp₂] at hΛ_le
    simpa only [(hD.invPriceScale_spec hμ).2] using
      hD.priceScale_strictMonoOn.monotoneOn (hD.invPriceScale_spec hμ).1
        ((convex_Ioi 0) hp₁ hp₂ ha hb hab) hΛ_le⟩

theorem priceScale_differentiableOn (hD : IsRegularMarketClearing D) :
    DifferentiableOn ℝ (priceScale D) (Ioi 0) :=
  fun _ hp => (hD.differentiableAt_priceScale hp).differentiableWithinAt

private theorem hasDerivAt_invPriceScale (hD : IsRegularMarketClearing D) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (invPriceScale D) (deriv (priceScale D) (invPriceScale D μ))⁻¹ μ := by
  have hB'_pos : ∀ p, 0 < p → 0 < deriv (priceScale D) p := fun p hp => by
    have htan := hD.priceScale_concaveOn.le_add_mul_of_hasDerivWithinAt hp
      (mem_Ioi.2 (by linarith : 0 < p + 1))
      (hD.differentiableAt_priceScale hp).hasDerivAt.hasDerivWithinAt
    linarith [hD.priceScale_strictMonoOn hp (by linarith : 0 < p + 1) (by linarith)]
  exact HasDerivAt.of_local_left_inverse
    ((hD.invPriceScale_convexOn.continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds hμ))
    (hD.differentiableAt_priceScale (hD.invPriceScale_spec hμ).1).hasDerivAt
    (hB'_pos _ (hD.invPriceScale_spec hμ).1).ne'
    (Filter.eventually_of_mem (Ioi_mem_nhds hμ) fun y hy => (hD.invPriceScale_spec hy).2)

theorem invPriceScale_differentiableOn (hD : IsRegularMarketClearing D) :
    DifferentiableOn ℝ (invPriceScale D) (Ioi 0) :=
  fun _ hμ => (hD.hasDerivAt_invPriceScale hμ).differentiableAt.differentiableWithinAt

theorem invPriceScale_le_mul_deriv (hD : IsRegularMarketClearing D) {μ : ℝ} (hμ : 0 < μ) :
    invPriceScale D μ ≤ μ * deriv (invPriceScale D) μ := by
  have hd := hD.hasDerivAt_invPriceScale hμ
  have hdq : HasDerivAt (fun y => invPriceScale D y / y)
      ((deriv (invPriceScale D) μ * μ - invPriceScale D μ * 1) / μ ^ 2) μ :=
    (hd.deriv ▸ hd).div (hasDerivAt_id' μ) hμ.ne'
  have hnn : 0 ≤ derivWithin (fun y => invPriceScale D y / y) (Ioi 0) μ :=
    hD.monotoneOn_invPriceScale_div.derivWithin_nonneg
  rw [hdq.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 μ hμ)] at hnn
  linarith [(le_div_iff₀ (sq_pos_of_pos hμ)).1 hnn]

end IsRegularMarketClearing

end PriceScale

end Cslib.GameTheory
