/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
public import CslibFrontier.MachineLearning.Rademacher.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Probability.BitString.Chaining
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Dudley's entropy integral for Rademacher complexity

This module derives the continuous **Dudley entropy integral** bounds for empirical `L²(P_m)`
covering numbers [Dudley1967; Vershynin2018, Theorem 8.1.3; ShalevShwartzBenDavid2014, Lemma 27.4]
from the discrete dyadic chaining bound `Cslib.BitString.expect_ciSup_sum_mul_signVal_le_chaining`.

For a sample `S : Fin m → Z` (`m > 0`) and `f : Z → ℝ`, the normalized empirical embedding
`empiricalL2Vec S f : EuclideanSpace ℝ (Fin m)` has Euclidean distance
`dist (empiricalL2Vec S f) (empiricalL2Vec S g) = √((∑ i, (f (S i) - g (S i)) ^ 2) / m)`.

Because `ε ↦ √(log N_2(F, S, ε))` is antitone and nonnegative on `(0, R]`, it is automatically
`IntervalIntegrable` on `[α, R]` for every `0 < α ≤ R`. Comparing the dyadic chaining sum at
scales `R / 2 ^ n` against lower Riemann rectangles on `[R / 2 ^ (n + 2), R / 2 ^ (n + 1)]` gives:

* truncated Dudley entropy integrals
  (`rademacherAverage_le_dudley_integral`, `empiricalRademacherComplexity_le_dudley_integral`),
* the full `[0, R]` integral (`empiricalRademacherComplexity_le_dudley_integral_zero`) under
  `IntervalIntegrable`,
* an antitone-majorant wrapper (`empiricalRademacherComplexity_le_dudley_of_bound`), and
* the closed-form polynomial metric entropy bound
  (`empiricalRademacherComplexity_le_of_polynomial_covering`), removing Massart's `log m` factor.

## Main definitions

* `Cslib.MachineLearning.empiricalL2Vec`: empirical `L²(P_m)` embedding `f ↦ (f (S i) / √m)_i`.
* `Cslib.MachineLearning.empiricalCoveringNumber`: external covering number of `F` in `L²(P_m)`.

## Main results

* `Cslib.MachineLearning.norm_sq_empiricalL2Vec`, `Cslib.MachineLearning.dist_sq_empiricalL2Vec`,
  `Cslib.MachineLearning.dist_empiricalL2Vec_le_of_abs_sub_le`: Euclidean `L²(P_m)` identities and
  sup-norm domination.
* `Cslib.MachineLearning.empiricalCoveringNumber_anti`,
  `Cslib.MachineLearning.empiricalCoveringNumber_lt_top`: antitonicity and finiteness on bounded
  classes.
* `Cslib.MachineLearning.rademacherAverage_le_dudley_integral`: truncated Dudley entropy integral
  for an arbitrary vector family `a : ι → Fin m → ℝ`.
* `Cslib.MachineLearning.empiricalRademacherComplexity_le_dudley_integral`: truncated Dudley
  entropy integral for `empiricalRademacherComplexity F S`.
* `Cslib.MachineLearning.empiricalRademacherComplexity_le_dudley_integral_zero`: full `[0, R]`
  Dudley entropy integral under `IntervalIntegrable`.
* `Cslib.MachineLearning.empiricalRademacherComplexity_le_dudley_of_bound`: Dudley integral with an
  upper bound `M` dominating `empiricalCoveringNumber F S`.
* `Cslib.MachineLearning.empiricalRademacherComplexity_le_of_polynomial_covering`: closed-form
  `16 R √(d (1 + log (C / R)) / m)` bound under polynomial covering `(C / ε) ^ d`.

## References

* [R. M. Dudley, *The sizes of compact subsets of Hilbert space and continuity of Gaussian
  processes*][Dudley1967] (locator unverified)
* [R. Vershynin, *High-Dimensional Probability*][Vershynin2018], Section 8.1 and Theorem 8.1.3
  (locators unverified)
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Lemma 27.4 (locator unverified)
-/

public section

open Finset MeasureTheory
open scoped BigOperators

namespace Cslib.MachineLearning

open Cslib.BitString Cslib.Metric

/-! ### Empirical `L²(P_m)` embedding and covering numbers -/

/-- The normalized **empirical `L²(P_m)` vector** `(f (S 0) / √m, …, f (S (m - 1)) / √m)` inside
`EuclideanSpace ℝ (Fin m)`. Its norm squared is `(∑ i, f (S i) ^ 2) / m` for `m > 0`. -/
@[expose] noncomputable def empiricalL2Vec {Z : Type*} {m : ℕ} (S : Fin m → Z) (f : Z → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => f (S i) / Real.sqrt m

theorem norm_sq_empiricalL2Vec {Z : Type*} {m : ℕ} (hm : 0 < m) (S : Fin m → Z) (f : Z → ℝ) :
    ‖empiricalL2Vec S f‖ ^ 2 = (∑ i, f (S i) ^ 2) / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [EuclideanSpace.norm_sq_eq]
  simp only [empiricalL2Vec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt hm_pos.le, ← sum_div]

theorem dist_sq_empiricalL2Vec {Z : Type*} {m : ℕ} (hm : 0 < m) (S : Fin m → Z)
    (f g : Z → ℝ) :
    dist (empiricalL2Vec S f) (empiricalL2Vec S g) ^ 2 =
      (∑ i, (f (S i) - g (S i)) ^ 2) / m := by
  have hsub : empiricalL2Vec S f - empiricalL2Vec S g =
      empiricalL2Vec S fun z => f z - g z := by
    ext i
    simp only [empiricalL2Vec, PiLp.sub_apply, WithLp.ofLp_toLp, sub_div]
  rw [dist_eq_norm, hsub, norm_sq_empiricalL2Vec hm]

theorem dist_empiricalL2Vec_le_of_abs_sub_le {Z : Type*} {m : ℕ} (S : Fin m → Z)
    {f g : Z → ℝ} {B : ℝ} (hB : 0 ≤ B) (hfg : ∀ i : Fin m, |f (S i) - g (S i)| ≤ B) :
    dist (empiricalL2Vec S f) (empiricalL2Vec S g) ≤ B := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : empiricalL2Vec S f = empiricalL2Vec S g := by
      ext i
      exact i.elim0
    simpa [hzero] using hB
  refine (sq_le_sq₀ dist_nonneg hB).1 ?_
  rw [dist_sq_empiricalL2Vec hm]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [div_le_iff₀ hm_pos]
  calc ∑ i : Fin m, (f (S i) - g (S i)) ^ 2
      ≤ ∑ _i : Fin m, B ^ 2 :=
        sum_le_sum fun i _ => (sq_le_sq₀ (abs_nonneg _) hB).2 (hfg i) |> fun h => by
          simpa only [sq_abs] using h
    _ = B ^ 2 * m := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- The **empirical `L²(P_m)` covering number** `N_2(F, S, ε) : ℕ∞` of a function class
`F : Set (Z → ℝ)` on a sample `S : Fin m → Z` at scale `ε : ℝ`. -/
@[expose] noncomputable def empiricalCoveringNumber {Z : Type*} (F : Set (Z → ℝ)) {m : ℕ}
    (S : Fin m → Z) (ε : ℝ) : ℕ∞ :=
  coveringNumber (empiricalL2Vec S '' F) ε

theorem empiricalCoveringNumber_anti {Z : Type*} (F : Set (Z → ℝ)) {m : ℕ} (S : Fin m → Z)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    empiricalCoveringNumber F S ε₂ ≤ empiricalCoveringNumber F S ε₁ :=
  coveringNumber_anti _ hε

private theorem totallyBounded_image_empiricalL2Vec {Z : Type*} {F : Set (Z → ℝ)} {m : ℕ}
    {S : Fin m → Z} {f₀ : Z → ℝ} {R : ℝ}
    (hF : ∀ f ∈ F, dist (empiricalL2Vec S f) (empiricalL2Vec S f₀) ≤ R) :
    TotallyBounded (empiricalL2Vec S '' F) :=
  (isCompact_closedBall (empiricalL2Vec S f₀) R).totallyBounded.subset <| by
    rintro _ ⟨f, hf, rfl⟩
    exact Metric.mem_closedBall.2 (hF f hf)

private theorem totallyBounded_range_empiricalL2Vec {ι : Type*} {m : ℕ} (hm : 0 < m)
    (a : ι → Fin m → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ j, ∑ i, a j i ^ 2 ≤ (R * Real.sqrt m) ^ 2) :
    TotallyBounded (Set.range fun j => empiricalL2Vec id (a j)) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).totallyBounded.subset <| by
    rintro _ ⟨j, rfl⟩
    refine Metric.mem_closedBall.2 ((sq_le_sq₀ dist_nonneg hR).1 ?_)
    rw [dist_zero_right, norm_sq_empiricalL2Vec hm, div_le_iff₀ (Nat.cast_pos.2 hm)]
    exact (ha j).trans_eq (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)])

theorem empiricalCoveringNumber_lt_top {Z : Type*} {F : Set (Z → ℝ)} {m : ℕ} {S : Fin m → Z}
    {f₀ : Z → ℝ} {R : ℝ} (hF : ∀ f ∈ F, dist (empiricalL2Vec S f) (empiricalL2Vec S f₀) ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    empiricalCoveringNumber F S ε < ⊤ :=
  coveringNumber_lt_top_of_totallyBounded (totallyBounded_image_empiricalL2Vec hF) hε

/-! ### Dyadic sum to continuous `intervalIntegral` helpers -/

private theorem antitoneOn_sqrt_log_coveringNumber {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs_tb : TotallyBounded s) (R : ℝ) :
    AntitoneOn (fun ε => Real.sqrt (Real.log (coveringNumber s ε).toNat)) (Set.Ioc 0 R) := by
  intro ε₁ hε₁ ε₂ _ hle
  have hlt₁ : coveringNumber s ε₁ < ⊤ := coveringNumber_lt_top_of_totallyBounded hs_tb hε₁.1
  have hnat : (coveringNumber s ε₂).toNat ≤ (coveringNumber s ε₁).toNat :=
    ENat.toNat_le_toNat (coveringNumber_anti s hle) hlt₁.ne
  rcases Nat.eq_zero_or_pos (coveringNumber s ε₂).toNat with h0 | hpos
  · simp only [h0, Nat.cast_zero, Real.log_zero, Real.sqrt_zero]
    exact Real.sqrt_nonneg _
  · exact Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.2 hpos) (Nat.cast_le.2 hnat))

private theorem antitoneOn_intervalIntegrable {g : ℝ → ℝ} {a b R : ℝ}
    (hanti : AntitoneOn g (Set.Ioc 0 R)) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R) :
    IntervalIntegrable g volume a b := by
  refine AntitoneOn.intervalIntegrable (hanti.mono fun x hx => ?_)
  rw [Set.uIcc_of_le hab] at hx
  exact ⟨lt_of_lt_of_le ha hx.1, hx.2.trans hb⟩

/-- `n ↦ R / 2 ^ n` is antitone for `0 ≤ R`. -/
private theorem div_two_pow_le {R : ℝ} (hR : 0 ≤ R) {k n : ℕ} (h : k ≤ n) :
    R / 2 ^ n ≤ R / 2 ^ k :=
  div_le_div_of_nonneg_left hR (by positivity) (pow_le_pow_right₀ one_le_two h)

/-- Lower Riemann-sum inequality turning a dyadic sum of an antitone nonnegative function `g` on
`(0, R]` into `4 * ∫ ε in (R / 2 ^ (K + 1))..(R / 2), g ε`. -/
private theorem sum_dyadic_le_intervalIntegral {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hanti : AntitoneOn g (Set.Ioc 0 R)) (K : ℕ) :
    ∑ n ∈ range K, (R / 2 ^ n) * g (R / 2 ^ (n + 1)) ≤
      4 * ∫ ε in (R / 2 ^ (K + 1))..(R / 2), g ε := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hK_pos : 0 < R / 2 ^ (K + 2) := by positivity
    have hab : R / 2 ^ (K + 2) ≤ R / 2 ^ (K + 1) := div_two_pow_le hR.le (by omega)
    have hbc : R / 2 ^ (K + 1) ≤ R / 2 := by simpa using div_two_pow_le hR.le (k := 1) (by omega)
    have hbR : R / 2 ^ (K + 1) ≤ R := hbc.trans (by linarith)
    have hint_ab := antitoneOn_intervalIntegrable hanti hK_pos hab hbR
    have hint_bc := antitoneOn_intervalIntegrable hanti (by positivity) hbc (by linarith)
    -- Lower rectangle on `[R / 2 ^ (K + 2), R / 2 ^ (K + 1)]`, of width `R / 2 ^ K / 4`.
    have hmono : ∫ _ε in (R / 2 ^ (K + 2))..(R / 2 ^ (K + 1)), g (R / 2 ^ (K + 1)) ≤
        ∫ ε in (R / 2 ^ (K + 2))..(R / 2 ^ (K + 1)), g ε :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_ab fun x hx =>
        hanti ⟨hK_pos.trans_le hx.1, hx.2.trans hbR⟩ ⟨by positivity, hbR⟩ hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show R / 2 ^ (K + 1) - R / 2 ^ (K + 2) = R / 2 ^ K / 4 by ring] at hmono
    rw [sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals hint_ab hint_bc]
    linarith

private theorem intervalIntegrable_sqrt_log_div {α R C : ℝ} (hα : 0 < α) (hαR : α ≤ R)
    (hC : 0 < C) :
    IntervalIntegrable (fun ε => Real.sqrt (Real.log (C / ε))) volume α R := by
  refine antitoneOn_intervalIntegrable ?_ hα hαR le_rfl
  intro x hx y hy hxy
  exact Real.sqrt_le_sqrt
    (Real.log_le_log (div_pos hC hy.1) (div_le_div_of_nonneg_left hC.le hx.1 hxy))

/-- Elementary Cauchy–Schwarz upper bound for the polynomial metric-entropy integral:
`∫ x in α..R, √(log (C / x)) ≤ R √(1 + log (C / R))` for `0 < α ≤ R ≤ C`. -/
private theorem intervalIntegral_sqrt_log_div_le {α R C : ℝ} (hα : 0 < α) (hαR : α ≤ R)
    (hRC : R ≤ C) :
    ∫ x in α..R, Real.sqrt (Real.log (C / x)) ≤ R * Real.sqrt (1 + Real.log (C / R)) := by
  have hR : 0 < R := hα.trans_le hαR
  have hC : 0 < C := hR.trans_le hRC
  have hlog_nn {x : ℝ} (hx : 0 < x) (hxC : x ≤ C) : 0 ≤ Real.log (C / x) :=
    Real.log_nonneg ((one_le_div hx).2 hxC)
  set t := Real.sqrt (1 + Real.log (C / R))
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by linarith [hlog_nn hR hRC])
  have ht_sq : t ^ 2 = 1 + Real.log (C / R) := Real.sq_sqrt (by linarith [hlog_nn hR hRC])
  have hlog_le : ∫ x in α..R, Real.log (C / x) ≤ R * t ^ 2 := by
    have hcongr : Set.EqOn (fun x => Real.log (C / x)) (fun x => Real.log C - Real.log x)
        (Set.uIcc α R) := fun x hx =>
      Real.log_div hC.ne' (hα.trans_le (Set.uIcc_of_le hαR ▸ hx).1).ne'
    have hα_log := mul_nonneg hα.le (hlog_nn hα (hαR.trans hRC))
    rw [Real.log_div hC.ne' hα.ne'] at hα_log
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_log',
      integral_log, intervalIntegral.integral_const, smul_eq_mul, ht_sq, Real.log_div hC.ne' hR.ne']
    linarith
  have hint_log : IntervalIntegrable (fun x => Real.log (C / x)) volume α R :=
    antitoneOn_intervalIntegrable (fun x hx y hy hxy =>
      Real.log_le_log (div_pos hC hy.1) (div_le_div_of_nonneg_left hC.le hx.1 hxy)) hα hαR le_rfl
  calc ∫ x in α..R, Real.sqrt (Real.log (C / x))
      ≤ ∫ x in α..R, (t + Real.log (C / x) / t) / 2 :=
        intervalIntegral.integral_mono_on hαR (intervalIntegrable_sqrt_log_div hα hαR hC)
          ((intervalIntegrable_const.add (hint_log.div_const t)).div_const 2) fun x hx => by
            have := hlog_nn (hα.trans_le hx.1) (hx.2.trans hRC)
            have hle : 2 * Real.sqrt (Real.log (C / x)) - t ≤ Real.log (C / x) / t :=
              (le_div_iff₀ ht_pos).2 <| by
                nlinarith [sq_nonneg (t - Real.sqrt (Real.log (C / x))), Real.sq_sqrt this]
            linarith
    _ = ((R - α) * t + (∫ x in α..R, Real.log (C / x)) / t) / 2 := by
        rw [intervalIntegral.integral_div,
          intervalIntegral.integral_add intervalIntegrable_const (hint_log.div_const t),
          intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (R * t + R * t ^ 2 / t) / 2 := by
        gcongr
        linarith
    _ = R * t := by
        field_simp
        ring

/-! ### Dudley's continuous entropy integral -/

private theorem exists_dyadic_net_of_totallyBounded {ι : Type*} [Nonempty ι] {m : ℕ} (hm : 0 < m)
    (a : ι → Fin m → ℝ) {R : ℝ} (hR : 0 < R)
    (ha : ∀ j, ∑ i, a j i ^ 2 ≤ (R * Real.sqrt m) ^ 2) :
    let A : Set (EuclideanSpace ℝ (Fin m)) := Set.range fun j => empiricalL2Vec id (a j)
    ∃ T : ℕ → Finset (Fin m → ℝ),
      (T 0).card = 1 ∧
      (∀ n, (T n).Nonempty) ∧
      (∀ n j, ∃ u ∈ T n, ∑ i, (a j i - u i) ^ 2 ≤ (R * Real.sqrt m / 2 ^ n) ^ 2) ∧
      (∀ n, (T n).card ≤ (coveringNumber A (R / 2 ^ n)).toNat) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.2 hm_pos
  have hcov_lt (n : ℕ) :
      coveringNumber (Set.range fun j => empiricalL2Vec id (a j)) (R / 2 ^ n) < ⊤ :=
    coveringNumber_lt_top_of_totallyBounded (totallyBounded_range_empiricalL2Vec hm a hR.le ha)
      (by positivity)
  choose C hC_card hC_cov using fun n : ℕ => exists_cover_of_coveringNumber_lt_top (hcov_lt n)
  let T : ℕ → Finset (Fin m → ℝ) := fun n =>
    if n = 0 then {0} else (C n).image fun u i => u i * Real.sqrt m
  have hT_cov : ∀ n j, ∃ u ∈ T n, ∑ i, (a j i - u i) ^ 2 ≤ (R * Real.sqrt m / 2 ^ n) ^ 2 := by
    intro n j
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simp [T], by simpa only [Pi.zero_apply, sub_zero, pow_zero, div_one] using ha j⟩
    obtain ⟨u, huC, hdu⟩ := hC_cov n (empiricalL2Vec id (a j)) ⟨j, rfl⟩
    refine ⟨fun i => u i * Real.sqrt m,
      by simp only [T, hn.ne', ↓reduceIte, mem_image_of_mem _ huC], ?_⟩
    have hu : empiricalL2Vec id (fun i => u i * Real.sqrt m) = u := by
      ext i
      simp [empiricalL2Vec, hsqrtm_pos.ne']
    have hbound := (sq_le_sq₀ dist_nonneg (by positivity)).2 hdu
    rw [← hu, dist_sq_empiricalL2Vec hm, div_le_iff₀ hm_pos] at hbound
    refine hbound.trans_eq ?_
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hm_pos.le]
    ring
  refine ⟨T, by simp [T],
    fun n => (hT_cov n (Classical.arbitrary ι)).elim fun u hu => ⟨u, hu.1⟩,
    hT_cov, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 := one_le_coveringNumber
      (s := Set.range fun j => empiricalL2Vec id (a j)) ⟨_, Classical.arbitrary ι, rfl⟩ (R / 2 ^ 0)
    simpa [T] using ENat.toNat_le_toNat h1 (hcov_lt 0).ne
  · simp only [T, hn.ne', ↓reduceIte]
    exact card_image_le.trans_eq (by rw [← hC_card n, ENat.toNat_natCast])

private theorem chaining_term_le_covering {m : ℕ} {R : ℝ} (hR : 0 < R)
    {A : Set (EuclideanSpace ℝ (Fin m))} (hcov_lt : ∀ n : ℕ, coveringNumber A (R / 2 ^ n) < ⊤)
    {T : ℕ → Finset (Fin m → ℝ)} (hT_ne : ∀ n, (T n).Nonempty)
    (hT_card : ∀ n, (T n).card ≤ (coveringNumber A (R / 2 ^ n)).toNat) (n : ℕ) :
    2 * (R * Real.sqrt m) / 2 ^ n * Real.sqrt (2 * Real.log ((T (n + 1)).card * (T n).card)) ≤
      4 * Real.sqrt m * ((R / 2 ^ n) *
        Real.sqrt (Real.log (coveringNumber A (R / 2 ^ (n + 1))).toNat)) := by
  have h1_pos : (0 : ℝ) < (T (n + 1)).card := Nat.cast_pos.2 (hT_ne (n + 1)).card_pos
  have h2_pos : (0 : ℝ) < (T n).card := Nat.cast_pos.2 (hT_ne n).card_pos
  set N := (coveringNumber A (R / 2 ^ (n + 1))).toNat
  have hTn_card : (T n).card ≤ N := (hT_card n).trans (ENat.toNat_le_toNat
    (coveringNumber_anti A (div_two_pow_le hR.le n.le_succ)) (hcov_lt _).ne)
  have hlog : Real.log ((T (n + 1)).card * (T n).card) ≤ 2 * Real.log N := by
    rw [Real.log_mul h1_pos.ne' h2_pos.ne']
    linarith [Real.log_le_log h1_pos (Nat.cast_le (α := ℝ).2 (hT_card (n + 1))),
      Real.log_le_log h2_pos (Nat.cast_le (α := ℝ).2 hTn_card)]
  have hsqrt : Real.sqrt (2 * Real.log ((T (n + 1)).card * (T n).card)) ≤
      2 * Real.sqrt (Real.log N) := by
    rw [show 2 * Real.sqrt (Real.log N) = Real.sqrt (2 ^ 2 * Real.log N) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  calc 2 * (R * Real.sqrt m) / 2 ^ n * Real.sqrt (2 * Real.log ((T (n + 1)).card * (T n).card))
      ≤ 2 * (R * Real.sqrt m) / 2 ^ n * (2 * Real.sqrt (Real.log N)) := by gcongr
    _ = 4 * Real.sqrt m * ((R / 2 ^ n) * Real.sqrt (Real.log N)) := by ring

/-- Zero-centered truncated Dudley entropy integral helper for any vector family
`a : ι → Fin m → ℝ` lying inside the empirical `L²(P_m)` ball of radius `R` around `0`. -/
private theorem rademacherAverage_le_dudley_integral_zero_center {ι : Type*} {m : ℕ} (hm : 0 < m)
    (a : ι → Fin m → ℝ) {R α : ℝ} (hα : 0 < α) (hαR : α ≤ R)
    (ha : ∀ j, (∑ i, a j i ^ 2) / m ≤ R ^ 2) :
    rademacherAverage a ≤
      4 * α + 16 / Real.sqrt m *
        ∫ ε in α..R,
          Real.sqrt (Real.log
            (coveringNumber (Set.range fun j => empiricalL2Vec id (a j)) ε).toNat) := by
  classical
  have hR : 0 < R := hα.trans_le hαR
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let A : Set (EuclideanSpace ℝ (Fin m)) := Set.range fun j => empiricalL2Vec id (a j)
  let g : ℝ → ℝ := fun ε => Real.sqrt (Real.log (coveringNumber A ε).toNat)
  have hrest_nn : 0 ≤ 16 / Real.sqrt m * ∫ ε in α..R, g ε := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hαR fun _ _ => Real.sqrt_nonneg _)
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [rademacherAverage_of_isEmpty]
    exact add_nonneg (by positivity) hrest_nn
  have ha_sq (j : ι) : ∑ i, a j i ^ 2 ≤ (R * Real.sqrt m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hm_pos.le, ← div_le_iff₀ hm_pos]
    exact ha j
  have hAtb : TotallyBounded A := totallyBounded_range_empiricalL2Vec hm a hR.le ha_sq
  have hcov_lt (n : ℕ) : coveringNumber A (R / 2 ^ n) < ⊤ :=
    coveringNumber_lt_top_of_totallyBounded hAtb (by positivity)
  obtain ⟨T, hT0_card, hT_ne, hT_cov, hT_card⟩ :=
    exists_dyadic_net_of_totallyBounded hm a hR ha_sq
  rw [rademacherAverage_eq_expect_ciSup_sum_div]
  rcases le_or_gt α (R / 2) with hα_half | hα_big
  · obtain ⟨K, hK_lt, hα_le⟩ := exists_dyadic_bracket hα hα_half
    rw [div_div, ← pow_succ'] at hK_lt hα_le
    have hK_lt' : R / 2 ^ K < 4 * α := by
      rw [show R / (2 : ℝ) ^ (K + 2) = R / 2 ^ K / 4 by ring] at hK_lt
      linarith
    have hch := expect_ciSup_sum_mul_signVal_le_chaining a (by positivity) ha_sq T hT_cov K
    simp only [hT0_card, Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero, zero_add,
      Fintype.card_fin] at hch
    have hg_anti : AntitoneOn g (Set.Ioc 0 R) := antitoneOn_sqrt_log_coveringNumber hAtb R
    have hsum_le : (∑ n ∈ range K, 2 * (R * Real.sqrt m) / 2 ^ n *
          Real.sqrt (2 * Real.log ((T (n + 1)).card * (T n).card))) ≤
        4 * Real.sqrt m * (4 * ∫ ε in (R / 2 ^ (K + 1))..(R / 2), g ε) := by
      refine (sum_le_sum fun n _ =>
        chaining_term_le_covering hR hcov_lt hT_ne hT_card n).trans ?_
      rw [← mul_sum]
      gcongr
      exact sum_dyadic_le_intervalIntegral hR hg_anti K
    have hint_sub : ∫ ε in (R / 2 ^ (K + 1))..(R / 2), g ε ≤ ∫ ε in α..R, g ε :=
      intervalIntegral.integral_mono_interval hα_le
        (by simpa using div_two_pow_le hR.le (k := 1) (by omega)) (by linarith)
        (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        (antitoneOn_intervalIntegrable hg_anti hα hαR le_rfl)
    have hdiv : Real.sqrt m / m = 1 / Real.sqrt m := by
      rw [div_eq_div_iff hm_pos.ne' (by positivity), one_mul, Real.mul_self_sqrt hm_pos.le]
    calc _ ≤ (4 * Real.sqrt m * (4 * ∫ ε in (R / 2 ^ (K + 1))..(R / 2), g ε) +
            R * Real.sqrt m / 2 ^ K * Real.sqrt m) / m :=
          div_le_div_of_nonneg_right (by linarith) hm_pos.le
      _ = R / 2 ^ K * (Real.sqrt m * Real.sqrt m / m) +
            16 * (Real.sqrt m / m) * ∫ ε in (R / 2 ^ (K + 1))..(R / 2), g ε := by ring
      _ = R / 2 ^ K + 16 / Real.sqrt m * ∫ ε in (R / 2 ^ (K + 1))..(R / 2), g ε := by
          rw [hdiv, Real.mul_self_sqrt hm_pos.le, div_self hm_pos.ne']
          ring
      _ ≤ 4 * α + 16 / Real.sqrt m * ∫ ε in α..R, g ε := by gcongr
  · have hch := expect_ciSup_sum_mul_signVal_le_chaining a (by positivity) ha_sq T hT_cov 0
    simp only [hT0_card, Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero, zero_add,
      range_zero, sum_empty, add_zero, pow_zero, div_one, Fintype.card_fin] at hch
    have hres : (𝔼 σ : Fin m → Bool, ⨆ j, ∑ i, a j i * signVal (σ i)) / m ≤ R := by
      refine (div_le_div_of_nonneg_right hch hm_pos.le).trans_eq ?_
      rw [mul_assoc, Real.mul_self_sqrt hm_pos.le, mul_div_cancel_right₀ _ hm_pos.ne']
    exact hres.trans ((by linarith : R ≤ 4 * α).trans (le_add_of_nonneg_right hrest_nn))

/-- **Truncated Dudley entropy integral for a family of vectors** [Dudley1967; Vershynin2018,
Theorem 8.1.3; ShalevShwartzBenDavid2014, Lemma 27.4] (locators unverified). For any family
`a : ι → Fin m → ℝ` (`m > 0`) lying in an empirical `L²(P_m)` ball of radius `R` around a center
`c₀ : Fin m → ℝ`, and every truncation level `α ∈ (0, R]`,

`rademacherAverage a ≤ 4 α + (16 / √m) ∫ ε in α..R, √(log N_2(range a, ε))`.

The antitone integrand is automatically `IntervalIntegrable` on `[α, R]`; no finiteness of `ι`
or integrability hypothesis is needed. -/
theorem rademacherAverage_le_dudley_integral {ι : Type*} {m : ℕ} (hm : 0 < m)
    (a : ι → Fin m → ℝ) (c₀ : Fin m → ℝ) {R α : ℝ} (hα : 0 < α) (hαR : α ≤ R)
    (ha : ∀ j, (∑ i, (a j i - c₀ i) ^ 2) / m ≤ R ^ 2) :
    rademacherAverage a ≤
      4 * α + 16 / Real.sqrt m *
        ∫ ε in α..R,
          Real.sqrt (Real.log
            (coveringNumber
              (Set.range fun j => WithLp.toLp 2 fun i => a j i / Real.sqrt m) ε).toNat) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let a' : ι → Fin m → ℝ := fun j i => a j i - c₀ i
  have ha'_abs (j : ι) (i : Fin m) : |a' j i| ≤ R * Real.sqrt m := by
    have ha'_sq : ∑ k, a' j k ^ 2 ≤ (R * Real.sqrt m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le, ← div_le_iff₀ hm_pos]
      exact ha j
    exact abs_le_of_sq_le_sq ((single_le_sum (fun k _ => sq_nonneg (a' j k))
      (mem_univ i)).trans ha'_sq) (mul_nonneg (hα.le.trans hαR) (Real.sqrt_nonneg _))
  have hshift : rademacherAverage a = rademacherAverage a' := by
    simpa [a', signVal] using
      rademacherAverage_add_mul_signVal_mul ha'_abs c₀ (fun _ => false) zero_le_one
  have hcov_eq (ε : ℝ) : coveringNumber (Set.range fun j => empiricalL2Vec id (a' j)) ε =
      coveringNumber (Set.range fun j => WithLp.toLp 2 fun i => a j i / Real.sqrt m) ε := by
    have hA_eq : (Set.range fun j => WithLp.toLp 2 fun i => a j i / Real.sqrt m) =
        (fun x => x + empiricalL2Vec id c₀) ''
          Set.range fun j => empiricalL2Vec id (a' j) := by
      simp only [← Set.range_comp]
      congr 1
      funext j
      ext i
      simp only [Function.comp_apply, empiricalL2Vec, id_eq, a', PiLp.add_apply,
        ← add_div, sub_add_cancel]
    rw [hA_eq, coveringNumber_vadd]
  simpa only [hshift, hcov_eq] using
    rademacherAverage_le_dudley_integral_zero_center hm a' hα hαR ha

/-- **Truncated Dudley entropy integral for `empiricalRademacherComplexity`** [Dudley1967;
Vershynin2018, Theorem 8.1.3] (locators unverified). For any class `F : Set (Z → ℝ)` lying within
empirical `L²(P_m)` distance `R` of a center `f₀ : Z → ℝ` on `S : Fin m → Z` (`m > 0`), and every
`α ∈ (0, R]`:

`empiricalRademacherComplexity F S ≤ 4 α + (16 / √m) ∫ ε in α..R, √(log N_2(F, S, ε))`. -/
theorem empiricalRademacherComplexity_le_dudley_integral {Z : Type*} {F : Set (Z → ℝ)}
    {m : ℕ} (hm : 0 < m) (S : Fin m → Z) (f₀ : Z → ℝ) {R α : ℝ} (hα : 0 < α) (hαR : α ≤ R)
    (hF : ∀ f ∈ F, dist (empiricalL2Vec S f) (empiricalL2Vec S f₀) ≤ R) :
    empiricalRademacherComplexity F S ≤
      4 * α + 16 / Real.sqrt m *
        ∫ ε in α..R, Real.sqrt (Real.log (empiricalCoveringNumber F S ε).toNat) := by
  have hR : 0 ≤ R := hα.le.trans hαR
  have ha : ∀ f : F, (∑ i, ((f : Z → ℝ) (S i) - f₀ (S i)) ^ 2) / m ≤ R ^ 2 := by
    intro f
    rw [← dist_sq_empiricalL2Vec hm S f f₀]
    exact (sq_le_sq₀ dist_nonneg hR).2 (hF f f.property)
  have hrange : (Set.range fun f : F => WithLp.toLp 2 fun i => (f : Z → ℝ) (S i) / Real.sqrt m) =
      empiricalL2Vec S '' F := by
    ext y
    simp only [Set.mem_range, Set.mem_image, Subtype.exists, exists_prop]
    rfl
  rw [empiricalRademacherComplexity_def]
  have h := rademacherAverage_le_dudley_integral hm
    (fun (f : F) i => (f : Z → ℝ) (S i)) (fun i => f₀ (S i)) hα hαR ha
  simpa only [hrange, empiricalCoveringNumber] using h

/-- Absorb the residual `4 α` of a truncated Dudley bound by letting `α → 0⁺`. -/
private theorem le_of_forall_four_mul_add {X Y R : ℝ} (hR : 0 < R)
    (h : ∀ α, 0 < α → α ≤ R → X ≤ 4 * α + Y) : X ≤ Y := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := h (min (δ / 4) R) (lt_min (by positivity) hR) (min_le_right _ _)
  linarith [min_le_left (δ / 4) R]

/-- **Full `[0, R]` Dudley entropy integral** [Dudley1967; Vershynin2018, Theorem 8.1.3]
(locators unverified): when the metric entropy integrand `ε ↦ √(log N_2(F, S, ε))` is
`IntervalIntegrable` on `0..R`, sending `α → 0⁺` removes the residual term `4 α`. -/
theorem empiricalRademacherComplexity_le_dudley_integral_zero {Z : Type*} {F : Set (Z → ℝ)}
    {m : ℕ} (hm : 0 < m) (S : Fin m → Z) (f₀ : Z → ℝ) {R : ℝ} (hR : 0 < R)
    (hF : ∀ f ∈ F, dist (empiricalL2Vec S f) (empiricalL2Vec S f₀) ≤ R)
    (hint : IntervalIntegrable
      (fun ε => Real.sqrt (Real.log (empiricalCoveringNumber F S ε).toNat)) volume 0 R) :
    empiricalRademacherComplexity F S ≤
      16 / Real.sqrt m *
        ∫ ε in (0 : ℝ)..R, Real.sqrt (Real.log (empiricalCoveringNumber F S ε).toNat) := by
  refine le_of_forall_four_mul_add hR fun α hα hαR =>
    (empiricalRademacherComplexity_le_dudley_integral hm S f₀ hα hαR hF).trans ?_
  gcongr
  exact intervalIntegral.integral_mono_interval hα.le hαR le_rfl
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _) hint

/-- **Truncated Dudley entropy integral with an antitone upper bound `M` on the covering numbers**
(handles arbitrary non-negative real-valued majorants `M : ℝ → ℝ`). -/
theorem empiricalRademacherComplexity_le_dudley_of_bound {Z : Type*} {F : Set (Z → ℝ)}
    {m : ℕ} (hm : 0 < m) (S : Fin m → Z) (f₀ : Z → ℝ) {R α : ℝ} (hα : 0 < α) (hαR : α ≤ R)
    (hF : ∀ f ∈ F, dist (empiricalL2Vec S f) (empiricalL2Vec S f₀) ≤ R)
    {M : ℝ → ℝ} (hM_int : IntervalIntegrable (fun ε => Real.sqrt (Real.log (M ε))) volume α R)
    (hM : ∀ ε ∈ Set.Icc α R, ((empiricalCoveringNumber F S ε).toNat : ℝ) ≤ M ε) :
    empiricalRademacherComplexity F S ≤
      4 * α + 16 / Real.sqrt m * ∫ ε in α..R, Real.sqrt (Real.log (M ε)) := by
  have hint_emp : IntervalIntegrable
      (fun ε => Real.sqrt (Real.log (empiricalCoveringNumber F S ε).toNat)) volume α R :=
    antitoneOn_intervalIntegrable
      (antitoneOn_sqrt_log_coveringNumber (totallyBounded_image_empiricalL2Vec hF) R) hα hαR le_rfl
  refine (empiricalRademacherComplexity_le_dudley_integral hm S f₀ hα hαR hF).trans ?_
  gcongr
  refine intervalIntegral.integral_mono_on hαR hint_emp hM_int fun ε hε => ?_
  rcases le_or_gt (empiricalCoveringNumber F S ε).toNat 1 with hle | hgt
  · rw [Real.sqrt_eq_zero'.2 (Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast hle))]
    exact Real.sqrt_nonneg _
  · exact Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.2 (by omega)) (hM ε hε))

/-! ### Polynomial covering numbers: removing the `log m` factor -/

/-- **Dudley bound for polynomial covering numbers**: if `F` lies in an empirical `L²(P_m)` ball
of radius `R` around `f₀` and satisfies `N_2(F, S, ε) ≤ (C / ε) ^ d` for all `ε ∈ (0, R]` with
`0 < R ≤ C`, then

`empiricalRademacherComplexity F S ≤ 16 * R * √(d * (1 + log (C / R)) / m)`.

Valid for every `d : ℕ` (including `d = 0`, giving `0`). No `log m` factor appears. -/
theorem empiricalRademacherComplexity_le_of_polynomial_covering {Z : Type*} {F : Set (Z → ℝ)}
    {m : ℕ} (hm : 0 < m) (S : Fin m → Z) (f₀ : Z → ℝ) {R C : ℝ} {d : ℕ}
    (hR : 0 < R) (hRC : R ≤ C)
    (hF : ∀ f ∈ F, dist (empiricalL2Vec S f) (empiricalL2Vec S f₀) ≤ R)
    (hcov : ∀ ε ∈ Set.Ioc 0 R, ((empiricalCoveringNumber F S ε).toNat : ℝ) ≤ (C / ε) ^ d) :
    empiricalRademacherComplexity F S ≤
      16 * R * Real.sqrt (d * (1 + Real.log (C / R)) / m) := by
  have hC_pos : 0 < C := hR.trans_le hRC
  have hM_eq (ε : ℝ) :
      Real.sqrt (Real.log ((C / ε) ^ d)) = Real.sqrt d * Real.sqrt (Real.log (C / ε)) := by
    rw [Real.log_pow, Real.sqrt_mul (Nat.cast_nonneg d)]
  have hlogR_nn : 0 ≤ 1 + Real.log (C / R) := by
    linarith [Real.log_nonneg ((one_le_div hR).2 hRC)]
  refine le_of_forall_four_mul_add hR fun α hα hαR => ?_
  have hdud := empiricalRademacherComplexity_le_dudley_of_bound hm S f₀ hα hαR hF
    (M := fun ε => (C / ε) ^ d) (by
      simpa only [hM_eq] using (intervalIntegrable_sqrt_log_div hα hαR hC_pos).const_mul _)
    fun ε hε => hcov ε ⟨hα.trans_le hε.1, hε.2⟩
  simp only [hM_eq, intervalIntegral.integral_const_mul] at hdud
  refine hdud.trans ?_
  rw [show 16 * R * Real.sqrt (d * (1 + Real.log (C / R)) / m) =
      16 / Real.sqrt m * (Real.sqrt d * (R * Real.sqrt (1 + Real.log (C / R)))) by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg d)]
    ring]
  gcongr
  exact intervalIntegral_sqrt_log_div_le hα hαR hRC

end Cslib.MachineLearning
