/-
Copyright (c) 2026 Samuel Schlesinger, Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Alexey Milovanov
-/

module
-- upstream: candidate

import CslibFrontier.Crypto.Computational.OneWay.LiuPass.NearLinearWitness
public import CslibFrontier.Crypto.Computational.OneWay.LiuPass
-- Specialize the private threshold reduction to the scheduled generator's witness bound.
import all CslibFrontier.Crypto.Computational.OneWay.LiuPass
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Crypto.Computational.OneWay.LengthPreserving
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

/-!
# One-way functions and near-linear approximation hardness of `K^t`

This module formalizes the approximation-hardness endpoint of [Liu and Pass, Theorem 3.1 (c),
§3, p. 9 of arXiv:2009.11514v1][LiuPass2020]. Its headline equivalence
`exists_oneWay_iff_forall_linear_mildlyHardOnAverageToApprox_timeBoundedNat` says that one-way
functions exist exactly when, for every positive linear slack and every natural error scale `d`,
`K^t` is mildly hard on average to symmetrically approximate within the rounded window
`d (⌊log₂ n⌋ + 1)` for every clock eventually at least `(1 + ε)n`. Rounding up the
source's positive real scales gives the required windows. The case `d = 0` adds exact hardness.
The arbitrary-clock theorem extends the source's polynomial-clock range. The fixed-clock
equivalence extends the consequence following Theorem 3.1 to unary polynomial-time computable
clocks with the linear lower bound only eventually.

The paper defines `K^t` using descriptions of single-tape machines and a universal simulation
(§2.2, p. 8). Here descriptions run the library's multi-tape machines, whose output is read
globally. The clock-preserving simulation used in the proof is internal to that library model; it
does not establish equivalence with the paper's single-tape model at near-linear time. The hardness
predicates quantify over uniform strict PPT heuristics, use symmetric `Nat.dist` for approximation,
and round logarithms to integer windows. Their probability bound is non-strict; the source's strict
form follows after enlarging the positive failure polynomial. The forward proof uses the scheduled
conditional generator and a threshold reduction; the converse is the Section 4 reduction in
`CslibFrontier.Crypto.Computational.OneWay.LiuPassConverse`.

## Main results

* `Cslib.Crypto.exists_oneWay_iff_forall_linear_mildlyHardOnAverageToApprox_timeBoundedNat`:
  Theorem 3.1(c)'s approximation-hardness equivalence, strengthened to arbitrary clocks satisfying
  an eventual linear lower bound and stated with integer logarithm rounding.
* `exists_oneWay_iff_forall_linear_polynomial_mildlyHardOnAverageToApprox_timeBoundedNat`: its
  pointwise polynomial-clock reformulation.
* `Cslib.Crypto.exists_oneWay_iff_forall_nearLinear_mildlyHardOnAverage_timeBoundedNat` and
  `Cslib.Crypto.exists_oneWay_iff_forall_nearLinear_mildlyHardOnAverageToApprox_timeBoundedNat`:
  rounded-clock corollaries for polynomially bounded clocks with existential additive slack.
* `Cslib.Crypto.exists_oneWay_iff_mildlyHardOnAverage_timeBoundedNat_of_linear`: the exact-hardness
  specialization for a fixed polynomial-time computable clock with an eventual linear lower bound.

## References

* [Y. Liu, R. Pass, *On One-way Functions and Kolmogorov Complexity*][LiuPass2020],
  full version `arXiv:2009.11514v1` (Theorem 3.1, Sections 3 and 5).
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Crypto

open Cslib.Crypto.LiuPass

open Filter Kolmogorov Complexity

/-! ### One-way functions imply hardness of near-linear `K^t` -/

/-- The linear slack covers the copy clock and the printer's square-root overhead. -/
private theorem eventually_clock_bounds {ε : ℝ} (hε : 0 < ε) {t : ℕ → ℕ}
    (ht : ∀ᶠ n : ℕ in atTop, (1 + ε) * (n : ℝ) ≤ t n) :
    ∀ᶠ n : ℕ in atTop, n + 1 ≤ t n ∧ (n : ℝ) + (n : ℝ) ^ (1 / 2 : ℝ) ≤ t n := by
  filter_upwards [ht, eventually_ge_atTop 1,
    Cslib.eventually_mul_rpow_le_rpow (a := 1 / 2) (b := 1) (by norm_num) (1 / ε)]
    with n hn hn₁ hs
  rw [Real.rpow_one, one_div, inv_mul_le_iff₀ hε] at hs
  have hone : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn₁) (by norm_num)
  exact ⟨by exact_mod_cast (show (n : ℝ) + 1 ≤ t n by linarith), by linarith⟩

/-- If one-way functions exist, then `K^t` is mildly hard on average to approximate within
`d (⌊log₂ n⌋ + 1)` for every `t` with `(1 + ε) n ≤ t(n)` eventually (`ε > 0`). -/
private theorem OneWay.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear
    {f : List Bool → List Bool} (hf : OneWay f) (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, (1 + ε) * (n : ℝ) ≤ t n) :
    Cslib.Complexity.MildlyHardOnAverageToApprox
      (fun n => d * (Nat.log 2 n + 1)) (Cslib.Kolmogorov.timeBoundedNat t) := by
  obtain ⟨g, hg, hlen⟩ := hf.exists_lengthPreserving
  have hid : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := .id'
  have hbound : ∀ k : ℕ, k ≤ 1 * (k + 1) ^ 1 := fun k => by simp
  obtain ⟨D, hwit⟩ := timeBoundedAt_fullGenS_take_le hg.polyTime hid hbound
    (by norm_num : (0 : ℝ) < 1 / 2)
  let E := 1 + D + 5
  let γ := 4 * d + 5
  let γ_core := γ * (2 * E)
  let d_core := 2 * (E * (2 * 2 + 4) + 4)
  have hcond := hg.condEPPRG_fullGenS hlen hid hbound 2 γ D
  obtain ⟨b, hfull⟩ := hwit d_core γ_core γ
  have hclock := eventually_clock_bounds hε ht
  apply mildlyHardOnAverageToApprox_log_succ_of_oneSided
  refine hcond.mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le (2 * d) 2 b (by omega)
    (hclock.mono fun _ h => h.1) ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 hclock
  filter_upwards [hfull, eventually_ge_atTop (N + γ + 1)] with n hn hnN
  intro c hc z hz
  obtain ⟨hlen, T, hT, hK⟩ := hn c hc z hz
  obtain ⟨hcopy, hbudget⟩ := hN _ (le_trans (by omega) hlen.ge)
  exact (timeBoundedNat_le_iff (timeBounded_ne_top hcopy)).mpr
    (hK (by exact_mod_cast hT.trans hbudget))

/-! ### Equivalences -/

/-- Finitely many small clock values can be raised to the copy clock in the converse. -/
private theorem exists_oneWay_of_eventually_mildlyHardOnAverage_timeBoundedNat
    {t : ℕ → ℕ} (ht_comp : ComputableInPolyTime t encUnary encUnary)
    (ht : ∀ᶠ n : ℕ in atTop, n + 1 ≤ t n)
    (hK : Cslib.Complexity.MildlyHardOnAverage (Cslib.Kolmogorov.timeBoundedNat t)) :
    ∃ F : List Bool → List Bool, OneWay F := by
  let t' := fun n => max (t n) (n + 1)
  have ht' : ComputableInPolyTime t' encUnary encUnary :=
    ComputableInPolyTime.unary_max' ht_comp (by fun_prop)
  refine exists_oneWay_of_mildlyHardOnAverage_timeBoundedNat ht' (fun n => le_max_right _ _) ?_
  unfold MildlyHardOnAverage at hK ⊢
  apply MildlyHardOnAverageWith.mono ?_ hK
  filter_upwards [ht] with n hn x hx v hv
  subst n
  have hx : timeBoundedNat t' x = timeBoundedNat t x := by
    simp [timeBoundedNat, timeBounded, t', max_eq_left hn]
  simpa only [hx] using hv

/-- The rounded linear lower bound gives real slack `1 / k`. -/
private theorem nearLinearClock_ge_linear {k : ℕ} (hk : 0 < k) {t : ℕ → ℕ}
    (ht : ∀ n, n + (n + k - 1) / k ≤ t n) :
    ∀ n : ℕ, (1 + 1 / (k : ℝ)) * (n : ℝ) ≤ (t n : ℝ) := by
  intro n
  have hmul : n ≤ k * ((n + k - 1) / k) := (ceilDiv_le_iff_le_mul hk).mp le_rfl
  rw [add_mul, one_mul, one_div, inv_mul_eq_div]
  refine le_trans ?_ (Nat.cast_le (α := ℝ) |>.mpr (ht n))
  rw [Nat.cast_add]
  exact add_le_add_right ((div_le_iff₀ (by positivity)).mpr
    (by exact_mod_cast hmul.trans_eq (Nat.mul_comm _ _))) _

/-- Exact hardness for a fixed clock in the library's multi-tape model. This extends the
consequence after [Liu and Pass, Theorem 3.1][LiuPass2020] to unary polynomial-time computable
clocks with the linear lower bound only eventually. -/
theorem exists_oneWay_iff_mildlyHardOnAverage_timeBoundedNat_of_linear
    {t : ℕ → ℕ} (ht_comp : ComputableInPolyTime t encUnary encUnary) {ε : ℝ} (hε : 0 < ε)
    (ht : ∀ᶠ n : ℕ in atTop, (1 + ε) * (n : ℝ) ≤ t n) :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      Cslib.Complexity.MildlyHardOnAverage (Cslib.Kolmogorov.timeBoundedNat t) := by
  constructor
  · rintro ⟨f, hf⟩
    exact (hf.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear 0 hε ht).mildlyHardOnAverage
  · exact exists_oneWay_of_eventually_mildlyHardOnAverage_timeBoundedNat ht_comp
      ((eventually_clock_bounds hε ht).mono fun _ h => h.1)

/-- A rounded-clock corollary for exact hardness. The forward direction works with zero
additive slack for every polynomially bounded clock. -/
theorem exists_oneWay_iff_forall_nearLinear_mildlyHardOnAverage_timeBoundedNat :
    (∃ f : List Bool → List Bool, Cslib.Crypto.OneWay f) ↔
      ∀ (k : ℕ), 0 < k → ∃ c₀ : ℕ, ∀ (t : ℕ → ℕ),
        Cslib.PolynomiallyBounded t →
        (∀ n, n + (n + k - 1) / k + c₀ ≤ t n) →
        Cslib.Complexity.MildlyHardOnAverage (Cslib.Kolmogorov.timeBoundedNat t) := by
  constructor
  · rintro ⟨f, hf⟩ k hk
    refine ⟨0, fun t _ ht => ?_⟩
    exact (hf.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear 0
      (ε := 1 / (k : ℝ)) (by positivity)
      (.of_forall (nearLinearClock_ge_linear hk ht))).mildlyHardOnAverage
  · intro h
    obtain ⟨c₀, h₀⟩ := h 1 one_pos
    let p : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C (c₀ + 1)
    refine exists_oneWay_iff_exists_mildlyHardOnAverage_timeBoundedNat.mpr
      ⟨p, ?_, h₀ _ (PolynomiallyBounded.polynomial_eval p) ?_⟩ <;> intro n <;> simp [p] <;> omega

/-- A rounded-clock corollary for approximation within `d ⌊log₂ n⌋`. Again zero additive
slack suffices in the forward direction. -/
theorem exists_oneWay_iff_forall_nearLinear_mildlyHardOnAverageToApprox_timeBoundedNat :
    (∃ f : List Bool → List Bool, Cslib.Crypto.OneWay f) ↔
      ∀ (d k : ℕ), 0 < k → ∃ c₀ : ℕ, ∀ (t : ℕ → ℕ),
        Cslib.PolynomiallyBounded t →
        (∀ n, n + (n + k - 1) / k + c₀ ≤ t n) →
        Cslib.Complexity.MildlyHardOnAverageToApprox
          (fun n => d * Nat.log 2 n) (Cslib.Kolmogorov.timeBoundedNat t) := by
  constructor
  · rintro ⟨f, hf⟩ d k hk
    refine ⟨0, fun t _ ht => ?_⟩
    exact MildlyHardOnAverageToApprox.mono (fun n => Nat.mul_le_mul_left d (Nat.le_succ _))
      (hf.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear d
        (ε := 1 / (k : ℝ)) (by positivity) (.of_forall (nearLinearClock_ge_linear hk ht)))
  · intro h
    apply exists_oneWay_iff_forall_nearLinear_mildlyHardOnAverage_timeBoundedNat.mpr
    intro k hk
    obtain ⟨c, hc⟩ := h 0 k hk
    exact ⟨c, fun t hp ht => (hc t hp ht).mildlyHardOnAverage⟩

/-- **[Liu and Pass, Theorem 3.1(a) ↔ (c), §3, p. 9][LiuPass2020] in the multi-tape model.**
Use natural-coefficient polynomial clocks and the rounded error window `d (⌊log₂ n⌋ + 1)`.
Rounding a positive real scale up suffices, and `d = 0` includes exact hardness. -/
theorem exists_oneWay_iff_forall_linear_polynomial_mildlyHardOnAverageToApprox_timeBoundedNat :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∀ p : Polynomial ℕ,
        (∀ n : ℕ, (1 + ε) * (n : ℝ) ≤ ((p.eval n : ℕ) : ℝ)) →
        Cslib.Complexity.MildlyHardOnAverageToApprox
          (fun n => d * (Nat.log 2 n + 1))
          (Cslib.Kolmogorov.timeBoundedNat fun n => p.eval n) := by
  constructor
  · rintro ⟨f, hf⟩ d ε hε p hp
    exact hf.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear d hε (.of_forall hp)
  · intro h
    let p : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + 1
    have hp (n : ℕ) : (1 + (1 : ℝ)) * n ≤ ((p.eval n : ℕ) : ℝ) := by norm_num [p]
    exact exists_oneWay_iff_exists_mildlyHardOnAverage_timeBoundedNat.mpr
      ⟨p, fun n => by simp [p]; omega, (h 0 1 one_pos p hp).mildlyHardOnAverage⟩

/-- **Arbitrary-clock extension of [Liu and Pass, Theorem 3.1(a) ↔ (c)][LiuPass2020].**
In the multi-tape model, one-way functions exist iff for every real `ε > 0`, every natural
scale `d` and every clock eventually at least `(1 + ε)n`, symmetric approximation within
`d (⌊log₂ n⌋ + 1)` is mildly hard on average. The source uses polynomial clocks and real
scales, covered here by rounding the scale up. -/
theorem exists_oneWay_iff_forall_linear_mildlyHardOnAverageToApprox_timeBoundedNat :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∀ t : ℕ → ℕ,
        (∀ᶠ n : ℕ in atTop, (1 + ε) * (n : ℝ) ≤ t n) →
        Cslib.Complexity.MildlyHardOnAverageToApprox
          (fun n => d * (Nat.log 2 n + 1)) (Cslib.Kolmogorov.timeBoundedNat t) := by
  constructor
  · rintro ⟨f, hf⟩ d ε hε t ht
    exact hf.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear d hε ht
  · intro h
    exact exists_oneWay_iff_forall_linear_polynomial_mildlyHardOnAverageToApprox_timeBoundedNat.mpr
      fun d ε hε p hp => h d ε hε p.eval (.of_forall hp)

end Cslib.Crypto
