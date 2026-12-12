/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Pricing.PricedWardrop
import CslibFrontier.Foundations.Data.Finset.SumAveraging

/-!
# Shared perturbation helpers and weak-duality quadratic surplus envelope

This module collects the smooth-convex latency perturbation lemmas and the weak-duality quadratic
envelope `linkSurplusEnvelope` shared between inelastic parallel-link oligopoly pricing
(`Pricing.Oligopoly`, Theorem 22.3, `5 / 6`) and elastic-traffic oligopoly pricing
(`Pricing.ElasticOligopoly`, Theorem 22.4, `2 / 3`).

## Main definitions

* `Cslib.GameTheory.linkSurplusEnvelope`: per-link quadratic upper bound on `m * y - y * l_i(y)`
  linearized at a reference flow `x`.

## Main results

* `Cslib.GameTheory.SmoothConvexLatencies.exists_sub_steps_of_deriv_pos`: synchronized leftward
  flow perturbations matching a target latency drop across active competitor links.
* `Cslib.GameTheory.linkSurplusEnvelope_ge`, `Cslib.GameTheory.sum_linkSurplusEnvelope_bound`:
  per-link weak-duality bound and unified `c ≤ 5` aggregate envelope inequality specializing to
  `c = 5` (Theorem 22.3) and `c = 2` (Theorem 22.4).
-/

public section

namespace Cslib.GameTheory

section PerturbationHelpers

/-- Monotonicity of a smooth convex latency on `[0, ∞)` in direct inequality form. -/
theorem SmoothConvexLatencies.latency_le {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (i : Link) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : latency i a ≤ latency i b :=
  h.monotoneOn i ha (ha.trans hab) hab

/-- Continuity margin: if `latency i xi < K` at `xi ≥ 0`, then `latency i (xi + δ) < K` for all
sufficiently small `δ > 0`. -/
theorem SmoothConvexLatencies.exists_radius_add_lt {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (i : Link) {xi K : ℝ} (hxi : 0 ≤ xi) (hlt : latency i xi < K) :
    ∃ η₁ > 0, ∀ δ, 0 < δ → δ < η₁ → latency i (xi + δ) < K := by
  obtain ⟨η₁, hη₁, hball⟩ := Metric.eventually_nhds_iff.mp
    ((h.hasDerivAt i xi hxi).continuousAt.eventually (eventually_lt_nhds hlt))
  exact ⟨η₁, hη₁, fun δ hδ0 hδη₁ =>
    hball (by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0])⟩

/-- Small positive step `δ < min η c` preserving `latency i (xi + δ) < K`. -/
theorem SmoothConvexLatencies.exists_step_lt {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (i : Link) {xi c K η : ℝ} (hxi : 0 ≤ xi) (hc : 0 < c) (hlt_K : latency i xi < K)
    (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < η ∧ δ < c ∧ latency i (xi + δ) < K := by
  obtain ⟨η₁, hη₁, hlt⟩ := h.exists_radius_add_lt i hxi hlt_K
  let δ : ℝ := min (min η η₁) c / 2
  have hδ0 : 0 < δ := half_pos (lt_min (lt_min hη hη₁) hc)
  have hδlt : δ < min (min η η₁) c := half_lt_self (lt_min (lt_min hη hη₁) hc)
  exact ⟨δ, hδ0, hδlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
    hδlt.trans_le (min_le_right _ _),
    hlt δ hδ0 (hδlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩

/-- Small swap step `δ < min η xq` shifting flow from a zero-latency link `q` to link `i` while
keeping `latency i (xi + δ) < K` and `latency q (xq - δ) = 0`. -/
theorem SmoothConvexLatencies.exists_zero_swap_step {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (i : Link) {q : Link} {xi xq K η : ℝ} (hxi : 0 ≤ xi) (hxq : 0 < xq)
    (hlat_q0 : latency q xq = 0) (hlt_K : latency i xi < K) (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < η ∧ δ < xq ∧ latency i (xi + δ) < K ∧ latency q (xq - δ) = 0 := by
  obtain ⟨δ, hδ0, hδη, hδxq, hlat_i_lt⟩ := h.exists_step_lt i hxi hxq hlt_K hη
  exact ⟨δ, hδ0, hδη, hδxq, hlat_i_lt, le_antisymm
    ((h.latency_le q (by linarith) (by linarith)).trans hlat_q0.le)
    (h.latency_nonneg q (by linarith))⟩

/-- Dividing `a * δ ≤ b * c` by `δ > 0` and relaxing by a nonnegative slack `ε`. -/
theorem le_div_mul_add_of_mul_le {a b c δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (h : a * δ ≤ b * c) : a ≤ b / δ * c + ε := by
  rw [div_mul_eq_mul_div]
  linarith [(le_div_iff₀ hδ).mpr h]

/-- Dividing `b * c ≤ a * δ` by `δ > 0` yields `b / δ * c ≤ a`. -/
theorem div_mul_le_of_mul_le {a b c δ : ℝ} (hδ : 0 < δ) (h : b * c ≤ a * δ) :
    b / δ * c ≤ a := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
  exact h

/-- For a finite set `S` of active links with positive latency derivatives and any total-step
budget `B > 0`, there is a margin `b > 0` such that every latency drop `μ ∈ (0, b)` is realized
by steps `step q ∈ (0, x q)` with `latency q (x q) - latency q (x q - step q) = μ`, total step
`∑ q ∈ S, step q < B`, and convexity lower bound
`μ * ∑ q ∈ S, (latencyDeriv q (x q))⁻¹ ≤ ∑ q ∈ S, step q`. -/
theorem SmoothConvexLatencies.exists_sub_steps_of_deriv_pos {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (S : Finset Link) {x : Link → ℝ} (hx : ∀ q ∈ S, 0 < x q)
    (hd : ∀ q ∈ S, 0 < latencyDeriv q (x q)) {B : ℝ} (hB : 0 < B) :
    ∃ b > 0, ∀ μ, 0 < μ → μ < b →
      ∃ step : Link → ℝ,
        (∀ q ∈ S, 0 < step q ∧ step q < x q ∧ latency q (x q) - latency q (x q - step q) = μ) ∧
        ∑ q ∈ S, step q < B ∧
        μ * ∑ q ∈ S, (latencyDeriv q (x q))⁻¹ ≤ ∑ q ∈ S, step q := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ _ => ⟨0, by simp, by simpa using hB, by simp⟩⟩
  have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.2 hne.card_pos
  let rStep : Link → ℝ := fun q => min (x q / 2) (B / S.card)
  have hr_pos : ∀ q ∈ S, 0 < rStep q := fun q hq =>
    lt_min (half_pos (hx q hq)) (div_pos hB hcard)
  have hr_lt : ∀ q ∈ S, rStep q < x q := fun q hq =>
    (min_le_left _ _).trans_lt (half_lt_self (hx q hq))
  obtain ⟨b, hb, hb_lt⟩ := exists_pos_lt_finset S
    (f := fun q => latency q (x q) - latency q (x q - rStep q)) fun q hq => by
      have hlat_pos : 0 < latency q (x q) :=
        (h.latency_nonneg q (hx q hq).le).lt_of_ne fun hz =>
          (hd q hq).ne' ((h.latency_eq_zero_iff_deriv_eq_zero q (hx q hq)).mp hz.symm)
      linarith [h.latency_sub_lt_of_pos q (hr_pos q hq) (hr_lt q hq) hlat_pos]
  refine ⟨b, hb, fun μ hμ0 hμb => ?_⟩
  have hex : ∀ q ∈ S, ∃ t, 0 < t ∧ t < rStep q ∧ latency q (x q) - latency q (x q - t) = μ := by
    intro q hq
    have hμr : μ < latency q (x q) - latency q (x q - rStep q) := hμb.trans (hb_lt q hq)
    have hμl : μ < latency q (x q) := by
      linarith [h.latency_nonneg q (show 0 ≤ x q - rStep q by linarith [hr_lt q hq])]
    obtain ⟨t, ht0, _, hteq, htsmall⟩ := exists_pos_step_sub_eq
      (h.zero_at_zero q) (h.monotoneOn q) (h.continuousOn q) (hx q hq) hμ0 hμl
    exact ⟨t, ht0, htsmall (rStep q) (hr_pos q hq) (hr_lt q hq).le hμr, hteq⟩
  choose! step hstep_pos hstep_lt hstep_eq using hex
  refine ⟨step, fun q hq => ⟨hstep_pos q hq, (hstep_lt q hq).trans (hr_lt q hq), hstep_eq q hq⟩,
    (Finset.sum_lt_card_mul hne fun q hq => (hstep_lt q hq).trans_le (min_le_right _ _)).trans_eq
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hne.card_pos.ne')), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hst_lt : step q < x q := (hstep_lt q hq).trans (hr_lt q hq)
  have hconv := h.add_deriv_mul_le q (hx q hq).le (show 0 ≤ x q - step q by linarith)
  rw [← div_eq_mul_inv, div_le_iff₀ (hd q hq)]
  linarith [hstep_eq q hq]

end PerturbationHelpers

section QuadraticEnvelope

/-- Per-link weak-duality quadratic upper bound on `m * y - y * latency i y` at reference point
`x ≥ 0` with `l := latency i x`, `d_i := latencyDeriv i x`:
* `0` when `d_i = 0` (which requires `m = 0` when `m ≤ l + x * d_i`), and
* `m * ((x * d_i - l) / d_i) + max 0 (m - (x * d_i - l)) ^ 2 / (4 * d_i)` when `0 < d_i`. -/
noncomputable def linkSurplusEnvelope (m l t di : ℝ) : ℝ :=
  if di = 0 then 0 else m * ((t - l) / di) + max 0 (m - (t - l)) ^ 2 / (4 * di)

/-- Per-link weak-duality bound: `m * y - y * latency i y` is dominated by `linkSurplusEnvelope`
linearized at `x ≥ 0` whenever `0 ≤ m ≤ latency i x + x * latencyDeriv i x`. -/
theorem linkSurplusEnvelope_ge {Link : Type*} {latency latencyDeriv : Link → ℝ → ℝ}
    (h : SmoothConvexLatencies latency latencyDeriv) (i : Link) {x y m : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm0 : 0 ≤ m)
    (hm_le : m ≤ latency i x + x * latencyDeriv i x) :
    m * y - y * latency i y ≤
      linkSurplusEnvelope m (latency i x) (x * latencyDeriv i x) (latencyDeriv i x) := by
  rcases (h.latencyDeriv_nonneg i hx).eq_or_lt with hdi0 | hdi_pos
  · have hdi_z : latencyDeriv i x = 0 := hdi0.symm
    have hl0 : latency i x = 0 := le_antisymm
      ((h.latency_le_mul_deriv i hx).trans (by rw [hdi_z, mul_zero])) (h.latency_nonneg i hx)
    have hm_zero : m = 0 :=
      le_antisymm (by rw [hl0, hdi_z, mul_zero, add_zero] at hm_le; exact hm_le) hm0
    simp only [linkSurplusEnvelope, hdi_z, ↓reduceIte, hm_zero, zero_mul, zero_sub]
    linarith [mul_nonneg hy (h.latency_nonneg i hy)]
  · simp only [linkSurplusEnvelope, hdi_pos.ne', ↓reduceIte]
    let l := latency i x
    let di := latencyDeriv i x
    let t := x * di
    let a : ℝ := (t - l) / di
    have hda : di * a = t - l := mul_div_cancel₀ (t - l) hdi_pos.ne'
    change m * y - y * latency i y ≤ m * a + max 0 (m - (t - l)) ^ 2 / (4 * di)
    rcases le_or_gt y a with hya | hay
    · have hyl : 0 ≤ y * latency i y := mul_nonneg hy (h.latency_nonneg i hy)
      have hmy : m * y ≤ m * a := mul_le_mul_of_nonneg_left hya hm0
      have hsq : 0 ≤ max 0 (m - (t - l)) ^ 2 / (4 * di) := by positivity
      linarith
    · let z : ℝ := y - a
      have hlat_ge : di * z ≤ latency i y := by
        have htan := h.add_deriv_mul_le i hx hy
        simp only [z, t] at hda ⊢
        nlinarith
      have hy_lat : y * (di * z) ≤ y * latency i y := mul_le_mul_of_nonneg_left hlat_ge hy
      have hquad : m * y - y * (di * z) = m * a + ((m - (t - l)) * z - di * z ^ 2) := by
        have hy_eq : y = a + z := by simp [z]
        rw [hy_eq]
        nlinarith [hda]
      have hsq : (m - (t - l)) * z - di * z ^ 2 ≤ max 0 (m - (t - l)) ^ 2 / (4 * di) := by
        have hstep1 : (m - (t - l)) * z ≤ max 0 (m - (t - l)) * z :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_pos.mpr hay).le
        rw [le_div_iff₀ (by positivity : 0 < 4 * di)]
        nlinarith [sq_nonneg (2 * di * z - max 0 (m - (t - l)))]
      linarith

/-- At `m = l + x * di` (`0 ≤ l`), `linkSurplusEnvelope` evaluates identically to `x ^ 2 * di`. -/
private theorem linkSurplusEnvelope_at_min {x l di : ℝ} (hl0 : 0 ≤ l) :
    linkSurplusEnvelope (l + x * di) l (x * di) di = x ^ 2 * di := by
  by_cases hdi : di = 0
  · simp [linkSurplusEnvelope, hdi]
  · simp only [linkSurplusEnvelope, hdi, ↓reduceIte]
    rw [show l + x * di - (x * di - l) = 2 * l by ring, max_eq_right (by linarith)]
    field_simp
    ring

/-- The quadratic envelope dominates the reference-point value `m * x - x * l` for `0 ≤ l` and
`0 < di`. -/
private theorem self_le_linkSurplusEnvelope {x l di m : ℝ} (hl0 : 0 ≤ l) (hdi : 0 < di) :
    m * x - x * l ≤ linkSurplusEnvelope m l (x * di) di := by
  simp only [linkSurplusEnvelope, hdi.ne', ↓reduceIte]
  rcases le_or_gt m (x * di - l) with hm_le | hm_gt
  · rw [max_eq_left (by linarith)]
    have hnn : 0 ≤ l * (x * di - m) / di := div_nonneg (mul_nonneg hl0 (by linarith)) hdi.le
    have hid : m * ((x * di - l) / di) + 0 ^ 2 / (4 * di) - (m * x - x * l) =
        l * (x * di - m) / di := by
      field_simp
      ring
    linarith
  · rw [max_eq_right (by linarith)]
    have hnn : 0 ≤ (m - x * di - l) ^ 2 / (4 * di) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : m * ((x * di - l) / di) + (m - (x * di - l)) ^ 2 / (4 * di) - (m * x - x * l) =
        (m - x * di - l) ^ 2 / (4 * di) := by
      field_simp
      ring
    linarith

/-- Key per-competitor polynomial inequality for `c ≤ 5` (instantiated at `c = 5` for Theorem 22.3
and `c = 2` for Theorem 22.4): for every link with `0 ≤ l ≤ x * d_q`, `0 < d_q`,
`0 ≤ m ≤ l + x * d_q ≤ m + dU`, we have
`c * linkSurplusEnvelope m l (x * d_q) d_q ≤ (c + 1) * (m * x - x * l) + dU ^ 2 / d_q + dU * x`. -/
private theorem linkSurplusEnvelope_competitor_le {x l di m dU c : ℝ}
    (hx : 0 ≤ x) (hl0 : 0 ≤ l) (hdi_pos : 0 < di) (hlt : l ≤ x * di)
    (hm0 : 0 ≤ m) (hmlt : m ≤ l + x * di) (hdU_ge : l + x * di - m ≤ dU) (hc : c ≤ 5) :
    c * linkSurplusEnvelope m l (x * di) di ≤
      (c + 1) * (m * x - x * l) + dU ^ 2 / di + dU * x := by
  have h5 : 5 * linkSurplusEnvelope m l (x * di) di ≤
      6 * (m * x - x * l) + dU ^ 2 / di + dU * x := by
    let t : ℝ := x * di
    let dU₀ : ℝ := l + t - m
    have hdU_sq : dU₀ ^ 2 / di ≤ dU ^ 2 / di :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hdU_ge 2) hdi_pos.le
    have hdU_x : dU₀ * x ≤ dU * x := mul_le_mul_of_nonneg_right hdU_ge hx
    suffices h0 : 5 * linkSurplusEnvelope m l t di ≤
        6 * (m * x - x * l) + dU₀ ^ 2 / di + dU₀ * x by linarith
    simp only [linkSurplusEnvelope, hdi_pos.ne', ↓reduceIte]
    have hx_eq : x = t / di := by
      simp only [t]
      field_simp
    rw [hx_eq]
    rcases le_or_gt m (t - l) with hm_le | hm_gt
    · rw [max_eq_left (by linarith)]
      have hid : 6 * (m * (t / di) - t / di * l) + dU₀ ^ 2 / di + dU₀ * (t / di) -
          5 * (m * ((t - l) / di) + 0 ^ 2 / (4 * di)) =
          ((t - l - m) ^ 2 + (t - l) ^ 2 + l * (t - l + m)) / di := by
        simp only [dU₀]
        field_simp
        ring
      have h3 : 0 ≤ l * (t - l + m) := mul_nonneg hl0 (by linarith)
      have hnn : 0 ≤ ((t - l - m) ^ 2 + (t - l) ^ 2 + l * (t - l + m)) / di :=
        div_nonneg (by nlinarith [sq_nonneg (t - l - m), sq_nonneg (t - l)]) hdi_pos.le
      linarith
    · rw [max_eq_right (by linarith)]
      have hid : 6 * (m * (t / di) - t / di * l) + dU₀ ^ 2 / di + dU₀ * (t / di) -
          5 * (m * ((t - l) / di) + (m - (t - l)) ^ 2 / (4 * di)) =
          ((m + t - l) * (3 * t + l - m)) / (4 * di) := by
        simp only [dU₀]
        field_simp
        ring
      have hnn : 0 ≤ ((m + t - l) * (3 * t + l - m)) / (4 * di) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
  have hself := self_le_linkSurplusEnvelope (x := x) (m := m) hl0 hdi_pos
  nlinarith

/-- Unified weak-duality aggregate envelope inequality for any `c ≤ 5` (instantiated at `c = 5`
for Theorem 22.3 and `c = 2` for Theorem 22.4): given a set `compSet` of competitor links with
positive latency derivatives whose marginal costs exceed `m` by at most `dU`, and all links outside
`compSet` achieving minimum marginal cost `m`,
`c * ∑ k, linkSurplusEnvelope m l_k (x_k d_k) d_k ≤
  (c + 1) * ∑ k, (m * x_k - x_k * l_k) + ∑ q ∈ compSet, (dU ^ 2 / d_q + dU * x_q)`. -/
theorem sum_linkSurplusEnvelope_bound {Link : Type*} [Fintype Link]
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {x : Link → ℝ} (hx : ∀ k, 0 ≤ x k) {m dU c : ℝ} (hm0 : 0 ≤ m) (hc : c ≤ 5)
    (compSet : Finset Link)
    (hmin : ∀ k, m ≤ latency k (x k) + x k * latencyDeriv k (x k))
    (hmin_eq : ∀ k, k ∉ compSet → latency k (x k) + x k * latencyDeriv k (x k) = m)
    (hcomp_pos : ∀ k ∈ compSet, 0 < latencyDeriv k (x k))
    (hcomp_dU : ∀ k ∈ compSet, latency k (x k) + x k * latencyDeriv k (x k) - m ≤ dU) :
    c * ∑ k, linkSurplusEnvelope m (latency k (x k))
        (x k * latencyDeriv k (x k)) (latencyDeriv k (x k)) ≤
      (c + 1) * ∑ k, (m * x k - x k * latency k (x k)) +
        ∑ q ∈ compSet, (dU ^ 2 / latencyDeriv q (x q) + dU * x q) := by
  classical
  have hcomp_ite : ∑ q ∈ compSet, (dU ^ 2 / latencyDeriv q (x q) + dU * x q) =
      ∑ k, if k ∈ compSet then dU ^ 2 / latencyDeriv k (x k) + dU * x k else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hcomp_ite, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k ∈ compSet
  · simp only [hk, ↓reduceIte]
    linarith [linkSurplusEnvelope_competitor_le (dU := dU) (hx k) (h.latency_nonneg k (hx k))
      (hcomp_pos k hk) (h.latency_le_mul_deriv k (hx k)) hm0 (hmin k) (hcomp_dU k hk) hc]
  · simp only [hk, ↓reduceIte, add_zero, ← hmin_eq k hk]
    rw [linkSurplusEnvelope_at_min (h.latency_nonneg k (hx k))]
    nlinarith [mul_nonneg (sq_nonneg (x k)) (h.latencyDeriv_nonneg k (hx k))]

end QuadraticEnvelope

end Cslib.GameTheory
