/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.StatisticalQuery.DistributionalLowerBound
import CslibFrontier.MachineLearning.StatisticalQuery.VStat
import CslibFrontier.Probability.PMF.Coin

/-!
# Off-support and threshold boundary tests for distributional SQ and `VSTAT`

Checked boundary witnesses verifying that:
* `discNorm` returns `⊤` and `statDim` returns `0` when the alternative family puts positive mass
  outside `D.support`, and `statDim` returns `0` for negative `κ`;
* `absAvgCorr` and `signedAvgCorr` return `⊤`, `HasSDA` fails, and `sda` / `signedSda` return `0`
  both for disjoint supports and for arbitrarily small `ε`-off-support perturbations, as well as
  for negative `γ`;
* `HasStatDimAtLeast`, `HasSDA`, and `sda` are non-vacuous on a reference distribution without
  full support;
* nonpositive sample budgets (`N = 0`, `N = -1`) give `vstatTol = ⊤` rather than collapsing
  `VSTAT` / `MVSTAT` to an exact zero-error oracle, accept wrong answers, and prevent any algorithm
  from distinguishing disjoint distributions, whereas positive budgets reject wrong answers and
  admit a 1-query distinguisher.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.StatisticalQueryDistributional

open Cslib.MachineLearning.StatisticalQuery Cslib.Probability Cslib.Probability.PMF Finset
open scoped ENNReal

/-! ### Off-support and negative-threshold boundaries for `discNorm` and `statDim` -/

/-- Disjoint supports have infinite discrimination norm `⊤`. -/
example : discNorm ({PMF.pure true} : Finset (PMF Bool)) (PMF.pure false) = ⊤ := by
  rw [discNorm_eq_top_iff]
  refine ⟨PMF.pure true, mem_singleton_self _, fun hsub => ?_⟩
  have hmem : true ∈ (PMF.pure false).support := hsub (by simp)
  simp at hmem

/-- Disjoint supports have distributional statistical dimension `0` for every threshold `κ`
(including `κ = 0`). -/
example (κ : ℝ) :
    statDim ({PMF.pure true} : Set (PMF Bool)) (PMF.pure false) κ = 0 := by
  by_contra hne
  have hge : ((1 : ℕ) : ℕ∞) ≤ statDim ({PMF.pure true} : Set (PMF Bool)) (PMF.pure false) κ :=
    Order.one_le_iff_ne_zero.mpr hne
  obtain ⟨_, hd1, 𝒟₀, hsub, hne0, hbound⟩ := hasStatDimAtLeast_of_le_statDim le_rfl hge
  obtain ⟨D', hD'⟩ := hne0
  have hEq : D' = PMF.pure true := Set.mem_singleton_iff.mp (hsub hD')
  have hle := hbound 𝒟₀ Subset.rfl ⟨D', hD'⟩
    (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd1))
  have htop : discNorm 𝒟₀ (PMF.pure false) = ⊤ := by
    rw [discNorm_eq_top_iff]
    refine ⟨D', hD', fun hsupp => ?_⟩
    have hmem : true ∈ (PMF.pure false).support := hsupp (by simp [hEq])
    simp at hmem
  rw [htop] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

/-- Negative thresholds yield `statDim = 0` even when `𝒟 = {D}` has `discNorm = 0`. -/
example : statDim ({PMF.pure false} : Set (PMF Bool)) (PMF.pure false) (-1) = 0 := by
  by_contra hne
  have hge : ((1 : ℕ) : ℕ∞) ≤ statDim ({PMF.pure false} : Set (PMF Bool)) (PMF.pure false) (-1) :=
    Order.one_le_iff_ne_zero.mpr hne
  have ⟨hκ, _⟩ := hasStatDimAtLeast_of_le_statDim le_rfl hge
  linarith

/-! ### Off-support and negative-threshold boundaries for `absAvgCorr`, `HasSDA`, `sda` -/

/-- Disjoint supports give `absAvgCorr = ⊤` and refute `HasSDA`. -/
example : absAvgCorr (PMF.pure false) (fun _ : Fin 2 => PMF.pure true) univ = ⊤ := by
  rw [absAvgCorr_eq_top_iff]
  refine ⟨0, mem_univ _, fun hsub => ?_⟩
  have hmem : true ∈ (PMF.pure false).support := hsub (by simp)
  simp at hmem

example : ¬ HasSDA (PMF.pure false) (fun _ : Fin 2 => PMF.pure true) 1 2 := by
  intro h
  have hle := ((hasSDA_iff _ _ _ _).mp h univ (by simp) univ_nonempty).2
  have htop : absAvgCorr (PMF.pure false) (fun _ : Fin 2 => PMF.pure true) univ = ⊤ := by
    rw [absAvgCorr_eq_top_iff]
    refine ⟨0, mem_univ _, fun hsub => ?_⟩
    have hmem : true ∈ (PMF.pure false).support := hsub (by simp)
    simp at hmem
  rw [htop] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

/-- Arbitrarily small `ε`-off-support mass `(1 - ε) δ_false + ε δ_true` against `δ_false` gives
`signedSda = 0` and `sda = 0` for every threshold `γ : ℝ`. -/
example (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (γ : ℝ) :
    let F : Fin 2 → PMF Bool := fun _ => coin ⟨ε, hε0.le, hε1⟩
    sda (PMF.pure false) F γ = 0 ∧ signedSda (PMF.pure false) F γ = 0 := by
  intro F
  have hsigned : signedSda (PMF.pure false) F γ = 0 := by
    by_contra hne
    have h1 : 1 ≤ signedSda (PMF.pure false) F γ := Nat.pos_of_ne_zero hne
    have hle := ((hasSignedSDA_iff _ _ _ _).mp
      (hasSignedSDA_of_le_signedSda h1) univ (by simp) univ_nonempty).2
    have htop : signedAvgCorr (PMF.pure false) F univ = ⊤ := by
      rw [signedAvgCorr_eq_top_iff]
      refine ⟨0, mem_univ _, fun hsub => ?_⟩
      have htrue : true ∈ (F 0).support := by
        rw [PMF.mem_support_iff]
        intro h0
        have : (F 0 true).toReal = 0 := by simp [h0]
        rw [show F 0 = coin ⟨ε, hε0.le, hε1⟩ from rfl, coin_apply_toReal] at this
        simp only [↓reduceIte] at this
        linarith
      have hmem : true ∈ (PMF.pure false).support := hsub htrue
      simp at hmem
    rw [htop] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  exact ⟨Nat.eq_zero_of_le_zero ((sda_le_signedSda _ _ _).trans_eq hsigned), hsigned⟩

/-- Negative threshold `γ < 0` yields `sda = 0` and `signedSda = 0` even when `F i = D₀`. -/
example : sda (PMF.pure false) (fun _ : Fin 2 => PMF.pure false) (-1) = 0 ∧
    signedSda (PMF.pure false) (fun _ : Fin 2 => PMF.pure false) (-1) = 0 := by
  have hsigned : signedSda (PMF.pure false) (fun _ : Fin 2 => PMF.pure false) (-1) = 0 := by
    by_contra hne
    have h1 : 1 ≤ signedSda (PMF.pure false) (fun _ : Fin 2 => PMF.pure false) (-1) :=
      Nat.pos_of_ne_zero hne
    have hγ := ((hasSignedSDA_iff _ _ _ _).mp
      (hasSignedSDA_of_le_signedSda h1) univ (by simp) univ_nonempty).1
    linarith
  exact ⟨Nat.eq_zero_of_le_zero ((sda_le_signedSda _ _ _).trans_eq hsigned), hsigned⟩

/-! ### Non-vacuous witness without full support on `Fin 3` -/

/-- Lift a Boolean distribution to `Fin 3` supported on `{0, 1}`, putting probability `0` on `2`. -/
private noncomputable def liftFin3 (p : PMF Bool) : PMF (Fin 3) :=
  p.map fun b => if b then (1 : Fin 3) else 0

private lemma liftFin3_apply_zero (p : PMF Bool) : liftFin3 p 0 = p false := by
  simp [liftFin3, PMF.map_apply, tsum_fintype]

private lemma liftFin3_apply_one (p : PMF Bool) : liftFin3 p 1 = p true := by
  simp [liftFin3, PMF.map_apply, tsum_fintype]

private lemma liftFin3_apply_two (p : PMF Bool) : liftFin3 p 2 = 0 := by
  simp [liftFin3, PMF.map_apply, tsum_fintype]

private noncomputable def refFin3 : PMF (Fin 3) :=
  liftFin3 (coin ⟨1 / 2, by norm_num, by norm_num⟩)

private noncomputable def altFin3 : Fin 2 → PMF (Fin 3)
  | 0 => liftFin3 (coin ⟨1 / 4, by norm_num, by norm_num⟩)
  | 1 => liftFin3 (coin ⟨3 / 4, by norm_num, by norm_num⟩)

private lemma refFin3_toReal :
    (refFin3 0).toReal = 1 / 2 ∧ (refFin3 1).toReal = 1 / 2 ∧ (refFin3 2).toReal = 0 := by
  simp only [refFin3, liftFin3_apply_zero, liftFin3_apply_one, liftFin3_apply_two,
    coin_apply_toReal, ENNReal.toReal_zero]
  norm_num

private lemma altFin3_zero_toReal :
    (altFin3 0 0).toReal = 3 / 4 ∧ (altFin3 0 1).toReal = 1 / 4 ∧ (altFin3 0 2).toReal = 0 := by
  simp only [altFin3, liftFin3_apply_zero, liftFin3_apply_one, liftFin3_apply_two,
    coin_apply_toReal, ENNReal.toReal_zero]
  norm_num

private lemma altFin3_one_toReal :
    (altFin3 1 0).toReal = 1 / 4 ∧ (altFin3 1 1).toReal = 3 / 4 ∧ (altFin3 1 2).toReal = 0 := by
  simp only [altFin3, liftFin3_apply_zero, liftFin3_apply_one, liftFin3_apply_two,
    coin_apply_toReal, ENNReal.toReal_zero]
  norm_num

private lemma altFin3_support (i : Fin 2) : (altFin3 i).support ⊆ refFin3.support := by
  intro x hx
  rw [PMF.mem_support_iff] at hx ⊢
  fin_cases x
  · intro h0
    have := refFin3_toReal.1
    change refFin3 0 = 0 at h0
    rw [h0, ENNReal.toReal_zero] at this
    norm_num at this
  · intro h0
    have := refFin3_toReal.2.1
    change refFin3 1 = 0 at h0
    rw [h0, ENNReal.toReal_zero] at this
    norm_num at this
  · fin_cases i
    · exact absurd (liftFin3_apply_two _) hx
    · exact absurd (liftFin3_apply_two _) hx

private lemma abs_pmfExpect_altFin3_sub_le (i : Fin 2) (h : Fin 3 → ℝ)
    (hh : PMF.l2Norm refFin3 h = 1) :
    |PMF.expect (altFin3 i) h - PMF.expect refFin3 h| ≤ 1 / 2 := by
  have hsq : PMF.expect refFin3 (fun x => h x ^ 2) = 1 := (PMF.l2Norm_eq_one_iff refFin3 h).mp hh
  simp only [PMF.expect, Fin.sum_univ_three, refFin3_toReal.1, refFin3_toReal.2.1,
    refFin3_toReal.2.2, zero_mul, add_zero] at hsq ⊢
  have hdiff_bound : |h 0 - h 1| ≤ 2 := by
    have hsq_le : (h 0 - h 1) ^ 2 ≤ 4 := by
      have : (h 0 + h 1) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith
    have := Real.abs_le_sqrt hsq_le
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  match i with
  | 0 =>
    simp only [altFin3_zero_toReal.1, altFin3_zero_toReal.2.1, altFin3_zero_toReal.2.2,
      zero_mul, add_zero]
    have heq : (3 / 4 * h 0 + 1 / 4 * h 1) - (1 / 2 * h 0 + 1 / 2 * h 1) =
        (1 / 4) * (h 0 - h 1) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  | 1 =>
    simp only [altFin3_one_toReal.1, altFin3_one_toReal.2.1, altFin3_one_toReal.2.2,
      zero_mul, add_zero]
    have heq : (1 / 4 * h 0 + 3 / 4 * h 1) - (1 / 2 * h 0 + 1 / 2 * h 1) =
        -(1 / 4) * (h 0 - h 1) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith

/-- Non-vacuous `HasStatDimAtLeast` witness on `Fin 3` where `refFin3 2 = 0` (not full support)
and the ambient family `𝒟` even contains the off-support distribution `PMF.pure 2` outside the
hard subfamily `𝒟₀ = {altFin3 0, altFin3 1}`. -/
example :
    HasStatDimAtLeast ({altFin3 0, altFin3 1, PMF.pure 2} : Set (PMF (Fin 3)))
      refFin3 (1 / 2) 2 := by
  classical
  refine ⟨by norm_num, by omega, {altFin3 0, altFin3 1}, ?_, by simp, ?_⟩
  · intro D' hD'
    simp only [mem_coe, mem_insert, mem_singleton] at hD'
    rcases hD' with rfl | rfl <;> simp
  · intro 𝒟' hsub hne _
    rw [discNorm_le_ofReal_iff (by norm_num)]
    intro h hh
    rw [avgAbsDiff, div_le_iff₀ (Nat.cast_pos.mpr hne.card_pos)]
    calc ∑ D' ∈ 𝒟', |PMF.expect D' h - PMF.expect refFin3 h|
        ≤ ∑ _D' ∈ 𝒟', (1 / 2 : ℝ) := Finset.sum_le_sum fun D' hD' => by
          have hmem := hsub hD'
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact abs_pmfExpect_altFin3_sub_le 0 h hh
          · exact abs_pmfExpect_altFin3_sub_le 1 h hh
      _ = (1 / 2 : ℝ) * (𝒟'.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Non-vacuous `HasSDA` and `sda` witness on `Fin 3` where `refFin3 2 = 0` (no full support):
`HasSDA refFin3 altFin3 (1 / 4) 2` holds and `sda refFin3 altFin3 (1 / 4) = 2`. -/
private theorem hasSDA_altFin3 : HasSDA refFin3 altFin3 (1 / 4) 2 := by
  rw [hasSDA_iff]
  intro A _ hAne
  refine ⟨by norm_num, ?_⟩
  rw [absAvgCorr_eq_ofReal (fun i _ => altFin3_support i),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)]
  have hinner (i j : Fin 2) :
      |PMF.inner refFin3 (PMF.relDensity refFin3 (altFin3 i))
          (PMF.relDensity refFin3 (altFin3 j))| =
        1 / 4 := by
    simp only [PMF.inner, PMF.relDensity, Fin.sum_univ_three, refFin3_toReal.1,
      refFin3_toReal.2.1, refFin3_toReal.2.2, zero_mul, add_zero]
    match i, j with
    | 0, 0 =>
      simp only [altFin3_zero_toReal.1, altFin3_zero_toReal.2.1]
      norm_num
    | 0, 1 =>
      simp only [altFin3_zero_toReal.1, altFin3_zero_toReal.2.1,
        altFin3_one_toReal.1, altFin3_one_toReal.2.1]
      norm_num
    | 1, 0 =>
      simp only [altFin3_zero_toReal.1, altFin3_zero_toReal.2.1,
        altFin3_one_toReal.1, altFin3_one_toReal.2.1]
      norm_num
    | 1, 1 =>
      simp only [altFin3_one_toReal.1, altFin3_one_toReal.2.1]
      norm_num
  have hcard : (0 : ℝ) < (A.card : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hAne.card_pos)
  rw [div_le_iff₀ hcard]
  simp_rw [hinner, sum_const, nsmul_eq_mul]
  linarith [show (A.card : ℝ) * ((A.card : ℝ) * (1 / 4 : ℝ)) = 1 / 4 * (A.card : ℝ) ^ 2 by ring]

example : sda refFin3 altFin3 (1 / 4) = 2 :=
  le_antisymm (by simpa using sda_le_card refFin3 altFin3 (1 / 4))
    (le_sda (by simp) hasSDA_altFin3)

/-! ### Nonpositive sample-budget boundaries for `vstatTol`, `VSTAT`, and `MVSTAT` -/

/-- Indicator query `false ↦ 0, true ↦ 1` on `Bool`. -/
private def boolIndicatorQuery : VStatQuery Bool where
  toFun b := if b then 1 else 0
  mem_Icc' b := by cases b <;> norm_num

/-- `vstatTol` evaluates to `⊤` at `N = 0` and `N = -1` (never collapsing to `0`), and to a finite
positive tolerance at `N = 1`. -/
example :
    vstatTol (1 / 2) 0 = ⊤ ∧ vstatTol (1 / 2) (-1) = ⊤ ∧
      vstatTol (1 / 2) 1 = ENNReal.ofReal 1 := by
  refine ⟨vstatTol_of_nonpos le_rfl, vstatTol_of_nonpos (by norm_num), ?_⟩
  rw [vstatTol_of_pos zero_lt_one]
  congr 1
  have hsq : Real.sqrt (1 / 2 * (1 - 1 / 2) / 1) ≤ 1 :=
    Real.sqrt_le_one.mpr (by norm_num)
  simpa using max_eq_left hsq

/-- At `N = 0` and `N = -1`, `VSTAT(N)` and Bernoulli `VSTAT(N)` admit an arbitrarily wrong answer
(`v = 2` when the true expectation is `0`), whereas `N = 1` rejects it. -/
example :
    vstatValid (PMF.pure false) 0 boolIndicatorQuery 2 ∧
    vstatValid (PMF.pure false) (-1) boolIndicatorQuery 2 ∧
    vstatBernoulliValid (PMF.pure false) 0 boolIndicatorQuery 2 ∧
    vstatBernoulliValid (PMF.pure false) (-1) boolIndicatorQuery 2 ∧
    ¬ vstatValid (PMF.pure false) 1 boolIndicatorQuery 2 ∧
    ¬ vstatBernoulliValid (PMF.pure false) 1 boolIndicatorQuery 2 := by
  have hexp : PMF.expect (PMF.pure false) boolIndicatorQuery = 0 := by
    simp [PMF.expect, boolIndicatorQuery]
  have hvar : PMF.variance (PMF.pure false) boolIndicatorQuery = 0 := by
    simp [PMF.variance, PMF.expect, boolIndicatorQuery]
  refine ⟨vstatValid_iff.mpr fun h => absurd h (lt_irrefl 0),
    vstatValid_iff.mpr fun h => absurd h (by norm_num), ?_, ?_, ?_, ?_⟩
  · rw [vstatBernoulliValid_iff, vstatTol_of_nonpos le_rfl]
    exact le_top
  · rw [vstatBernoulliValid_iff, vstatTol_of_nonpos (by norm_num)]
    exact le_top
  · intro hv
    have hle := (vstatValid_iff.mp hv) zero_lt_one
    rw [hexp, hvar] at hle
    norm_num at hle
  · intro hv
    have hle := (ofReal_le_vstatTol_iff.mp (vstatBernoulliValid_iff.mp hv)) zero_lt_one
    rw [hexp] at hle
    norm_num at hle

/-- No algorithm can distinguish even disjoint point masses `PMF.pure false` and `PMF.pure true`
under `VSTAT(N)` or Bernoulli `VSTAT(N)` for `N = 0` or `N = -1`. -/
example (A : VStatAlgorithm Bool) :
    ¬ DistinguishesVStat A (PMF.pure false) (fun _ : Unit => PMF.pure true) 0 ∧
    ¬ DistinguishesVStat A (PMF.pure false) (fun _ : Unit => PMF.pure true) (-1) ∧
    ¬ DistinguishesVStatBernoulli A (PMF.pure false) (fun _ : Unit => PMF.pure true) 0 ∧
    ¬ DistinguishesVStatBernoulli A (PMF.pure false) (fun _ : Unit => PMF.pure true) (-1) :=
  ⟨not_distinguishesVStat_of_nonpos A _ _ le_rfl,
   not_distinguishesVStat_of_nonpos A _ _ (by norm_num),
   not_distinguishesVStatBernoulli_of_nonpos A _ _ le_rfl,
   not_distinguishesVStatBernoulli_of_nonpos A _ _ (by norm_num)⟩

/-- Positive-budget contrast: at `N = 3`, a 1-query threshold algorithm distinguishes
`PMF.pure true` from `PMF.pure false` under both `VSTAT(3)` and Bernoulli `VSTAT(3)`. -/
example :
    ∃ A : VStatAlgorithm Bool,
      DistinguishesVStat A (PMF.pure false) (fun _ : Unit => PMF.pure true) 3 ∧
      DistinguishesVStatBernoulli A (PMF.pure false) (fun _ : Unit => PMF.pure true) 3 := by
  classical
  let A : Cslib.ProbOracleComp (VStatSpec Bool) Bool :=
    Cslib.OracleComp.query (Sum.inr boolIndicatorQuery) >>= fun v => pure (decide (1 / 2 < v))
  have hexpF : PMF.expect (PMF.pure false) boolIndicatorQuery = 0 := by
    simp [PMF.expect, boolIndicatorQuery]
  have hexpT : PMF.expect (PMF.pure true) boolIndicatorQuery = 1 := by
    simp [PMF.expect, boolIndicatorQuery]
  have hacc (ans : VStatQuery Bool → ℝ) :
      acceptProbVStat ans A = if 1 / 2 < ans boolIndicatorQuery then 1 else 0 := by
    dsimp only [A]
    rw [acceptProbVStat_query_bind, acceptProbVStat_eq, Cslib.OracleComp.evalWith_pure]
    by_cases h : 1 / 2 < ans boolIndicatorQuery
    · rw [ite_eq_left h, decide_eq_true h]
      simp
    · rw [ite_eq_right h, decide_eq_false h]
      simp
  have hbern :
      DistinguishesVStatBernoulli A (PMF.pure false) (fun _ : Unit => PMF.pure true) 3 := by
    rw [distinguishesVStatBernoulli_iff]
    refine ⟨fun ans hans => ?_, fun _ ans hans => ?_⟩
    · have hle := (ofReal_le_vstatTol_iff.mp (vstatBernoulliValid_iff.mp (hans boolIndicatorQuery)))
        (by norm_num)
      rw [hexpF] at hle
      norm_num at hle
      rw [hacc, ite_eq_right (by linarith [(abs_le.mp hle).2])]
      norm_num
    · have hle := (ofReal_le_vstatTol_iff.mp (vstatBernoulliValid_iff.mp (hans boolIndicatorQuery)))
        (by norm_num)
      rw [hexpT] at hle
      norm_num at hle
      rw [hacc, ite_eq_left (by linarith [(abs_le.mp hle).1])]
      norm_num
  refine ⟨A, distinguishesVStat_iff.mpr ?_, hbern⟩
  exact ⟨fun ans hans => (distinguishesVStatBernoulli_iff.mp hbern).1 ans
      fun f => (hans f).toBernoulli,
    fun i ans hans => (distinguishesVStatBernoulli_iff.mp hbern).2 i ans
      fun f => (hans f).toBernoulli⟩

/-- At `t = 0` and `t = -1`, `MVSTAT(t, 2)` accepts an arbitrarily wrong response vector and
admits the constant-zero oracle for both `PMF.pure false` and `PMF.pure true`, so no randomized
`DetMVStatAlg` can distinguish them, whereas `t = 1` rejects the wrong vector. -/
example :
    let h : Bool → Fin 2 := fun b => if b then 1 else 0
    MVStatValid 0 2 (PMF.pure false) h {univ} (fun _ => 5) ∧
    MVStatValid (-1) 2 (PMF.pure false) h {univ} (fun _ => 5) ∧
    ¬ MVStatValid 1 2 (PMF.pure false) h {univ} (fun _ => 5) := by
  intro h
  refine ⟨fun Z _ => (vstatTol_of_nonpos (t := 0) le_rfl).symm ▸ le_top,
    fun Z _ => (vstatTol_of_nonpos (t := -1) (by norm_num)).symm ▸ le_top, fun hv => ?_⟩
  have hle := (ofReal_le_vstatTol_iff.mp (hv univ (mem_singleton_self _))) zero_lt_one
  have hprob : mvstatProb 2 (PMF.pure false) h univ = 1 := by
    simp [mvstatProb]
  rw [hprob] at hle
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  norm_num at hle

/-- No randomized `DetMVStatAlg` can distinguish `PMF.pure false` from `PMF.pure true` against
`MVSTAT(t, 2)` for `t ≤ 0` (including `t = 0` and `t = -1`). -/
example {q : ℕ} {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (A : Ω → DetMVStatAlg Bool 2 q)
    {t : ℝ} (ht : t ≤ 0)
    (href : ∀ O, IsValidMVStatOracle t 2 (PMF.pure false) O →
      (2 / 3 : ℝ) ≤ ∑ ω : Ω, if (A ω).run O = false then (μ ω).toReal else 0)
    (hplanted : ∀ O, IsValidMVStatOracle t 2 (PMF.pure true) O →
      (2 / 3 : ℝ) ≤ ∑ ω : Ω, if (A ω).run O = true then (μ ω).toReal else 0) :
    False := by
  let O0 : (Bool → Fin 2) → Finset (Finset (Fin 2)) → (Fin 2 → ℝ) := fun _ _ _ => 0
  have hvalid (D : PMF Bool) : IsValidMVStatOracle t 2 D O0 := fun _ _ _ _ => by
    rw [vstatTol_of_nonpos ht]
    exact le_top
  have h1 := href O0 (hvalid (PMF.pure false))
  have h2 := hplanted O0 (hvalid (PMF.pure true))
  have hsum :
      (∑ ω : Ω, if (A ω).run O0 = true then (μ ω).toReal else 0) +
      (∑ ω : Ω, if (A ω).run O0 = false then (μ ω).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← PMF.sum_toReal_mul_const μ 1]
    exact Finset.sum_congr rfl fun ω _ => by cases (A ω).run O0 <;> simp
  linarith

end CslibFrontierTests.StatisticalQueryDistributional
