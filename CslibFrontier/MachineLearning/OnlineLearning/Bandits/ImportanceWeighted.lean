/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.Oblivious
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp

/-!
# Importance-weighted single-arm estimators and tower-property identities

In oblivious adversarial `K`-armed bandits, dividing the single observed feedback `step.value` by
its selection probability `p step.arm` and zeroing out all unpulled arms gives the
*importance-weighted estimator* `importanceWeightedEst`:

  `ṽ(i) = (step.value / p step.arm) * 1_{i = step.arm}`

([AuerCesaBianchiFreundSchapire2002, §3]; [BubeckCesaBianchi2012, §3.1], locators not re-verified
against primary PDF). It is conditionally unbiased (`sum_importanceWeightedEst`), recovers the
realized scalar under `p`-weighting (`sum_mul_importanceWeightedEst`), and has expected
inner-product second moment `∑_a f(a)²` (`sum_expected_sq_importanceWeightedEst`).

Averaging across sequential bandit trajectories (`trajectoryPMF`) via the tower property yields the
cumulative unbiasedness and second-moment identities (`expected_sum_importanceWeightedEst_eq`,
`expected_sum_sq_div_probFn_eq`) shared by both loss-based `EXP3` (`Bandits.EXP3`) and reward-based
`γ`-mixed `Exp3` (`Bandits.EXP3Gamma`).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Bandits.importanceWeightedEst`: single-arm importance
  estimator `(value / p(arm)) * 1_{i = arm}`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Bandits.sum_importanceWeightedEst`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.sum_mul_importanceWeightedEst`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.sum_mul_sq_importanceWeightedEst`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.sum_expected_sq_importanceWeightedEst`: one-step
  unbiasedness and second-moment identities.
* `Cslib.MachineLearning.OnlineLearning.Bandits.expected_sum_importanceWeightedEst_eq`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.expected_sum_sq_div_probFn_eq`: tower-property
  cumulative expectation identities along `trajectoryPMF`.

## References

* [P. Auer, N. Cesa-Bianchi, Y. Freund, R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*][AuerCesaBianchiFreundSchapire2002]
* [S. Bubeck, N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-Armed Bandit
  Problems*][BubeckCesaBianchi2012]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset
open scoped BigOperators

/-! ### Importance-weighted single-arm estimator -/

section Estimator

variable {ι : Type*} [DecidableEq ι]

/-- Importance-weighted single-arm estimator `(step.value / p step.arm) * 1_{i = step.arm}`
([AuerCesaBianchiFreundSchapire2002, §3]; [BubeckCesaBianchi2012, §3.1], locators not re-verified
against primary PDF). -/
noncomputable def importanceWeightedEst (p : ι → ℝ) (step : BanditStep ι) (i : ι) : ℝ :=
  if i = step.arm then step.value / p step.arm else 0

@[simp]
theorem importanceWeightedEst_apply (p : ι → ℝ) (step : BanditStep ι) (i : ι) :
    importanceWeightedEst p step i = if i = step.arm then step.value / p step.arm else 0 := by
  rw [importanceWeightedEst]

theorem importanceWeightedEst_nonneg {p : ι → ℝ} {step : BanditStep ι}
    (hp : 0 ≤ p step.arm) (hv : 0 ≤ step.value) (i : ι) :
    0 ≤ importanceWeightedEst p step i := by
  rw [importanceWeightedEst_apply]
  split_ifs
  · exact div_nonneg hv hp
  · exact le_rfl

/-- **Unbiasedness of importance weighting**: drawing `a` with mass `p a` makes
`importanceWeightedEst p ⟨a, f a⟩ i` an unbiased estimator of `f i` whenever `p i ≠ 0`. -/
theorem sum_importanceWeightedEst [Fintype ι] {p : ι → ℝ} (f : ι → ℝ) {i : ι} (hp : p i ≠ 0) :
    ∑ a : ι, p a * importanceWeightedEst p ⟨a, f a⟩ i = f i := by
  rw [sum_eq_single i]
  · simp [importanceWeightedEst_apply, mul_div_cancel₀ _ hp]
  · intro a _ ha
    simp [importanceWeightedEst_apply, ha.symm]
  · simp

/-- Pathwise inner product `∑_i p(i) * ℓ̃(i)` recovers the realized scalar `step.value`. -/
theorem sum_mul_importanceWeightedEst [Fintype ι] {p : ι → ℝ} {step : BanditStep ι}
    (hp : p step.arm ≠ 0) :
    ∑ i : ι, p i * importanceWeightedEst p step i = step.value := by
  rw [sum_eq_single step.arm]
  · simp [importanceWeightedEst_apply, mul_div_cancel₀ _ hp]
  · intro i _ hi
    simp [importanceWeightedEst_apply, hi]
  · simp

/-- Pathwise weighted second moment `∑_i p(i) * ℓ̃(i)² = step.value² / p(step.arm)`. -/
theorem sum_mul_sq_importanceWeightedEst [Fintype ι] {p : ι → ℝ} {step : BanditStep ι}
    (hp : p step.arm ≠ 0) :
    ∑ i : ι, p i * importanceWeightedEst p step i ^ 2 = step.value ^ 2 / p step.arm := by
  rw [sum_eq_single step.arm]
  · simp only [importanceWeightedEst_apply, ↓reduceIte]
    field_simp
  · intro i _ hi
    simp [importanceWeightedEst_apply, hi]
  · simp

/-- Expected weighted second moment under `a ∼ p` equals `∑_a f(a)²`. -/
theorem sum_expected_sq_importanceWeightedEst [Fintype ι] {p : ι → ℝ} (f : ι → ℝ)
    (hp : ∀ a, p a ≠ 0) :
    ∑ a : ι, p a * (∑ i : ι, p i * importanceWeightedEst p ⟨a, f a⟩ i ^ 2) =
      ∑ a : ι, f a ^ 2 := by
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul_sq_importanceWeightedEst (hp a), mul_div_cancel₀ _ (hp a)]

end Estimator

/-! ### Tower-property expectations along `trajectoryPMF` -/

section Tower

variable {ι : Type*} [Fintype ι]

/-- General tower-property expectation along `trajectoryPMF`: if each round's observable
`f t hist a` has constant conditional expectation `c t` under `pol.play hist`, then the expected
cumulative sum of `f t (prefixHistory env traj t) (traj t)` equals `∑ t < T, c t`. -/
private theorem expected_sum_prefix_eq (pol : RandomizedPolicy ι) (env : ℕ → ι → ℝ)
    (f : ℕ → List (BanditStep ι) → ι → ℝ) (c : ℕ → ℝ)
    (hcond : ∀ (t : ℕ) (hist : List (BanditStep ι)),
      ∑ a : ι, (pol.play hist a).toReal * f t hist a = c t)
    (T : ℕ) :
    (∑ traj : Fin T → ι, (trajectoryPMF pol env T traj).toReal *
      ∑ t : Fin T, f t (prefixHistory env traj t.val t.isLt.le) (traj t)) =
      ∑ t ∈ range T, c t := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [trajectoryPMF_succ, Cslib.Probability.PMF.sum_bind_mul, sum_range_succ, ← ih]
    have hstep : ∀ prev : Fin T → ι,
        (∑ b : Fin (T + 1) → ι,
          (((pol.play (historyOfArms env prev)).map
            (Fin.snoc (α := fun _ => ι) prev)) b).toReal *
            ∑ t : Fin (T + 1), f t (prefixHistory env b t.val t.isLt.le) (b t)) =
          (∑ t : Fin T, f t (prefixHistory env prev t.val t.isLt.le) (prev t)) + c T := by
      intro prev
      rw [Cslib.Probability.PMF.sum_map_mul]
      have hsnoc : ∀ a : ι,
          (∑ t : Fin (T + 1), f t
            (prefixHistory env (Fin.snoc (α := fun _ => ι) prev a) t.val t.isLt.le)
            (Fin.snoc (α := fun _ => ι) prev a t)) =
            (∑ t : Fin T, f t (prefixHistory env prev t.val t.isLt.le) (prev t)) +
              f T (historyOfArms env prev) a := fun a => by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
        rw [prefixHistory_snoc_last]
        congr 1
        exact sum_congr rfl fun t _ => by rw [prefixHistory_snoc_of_le env prev a (hs := t.isLt.le)]
      simp only [hsnoc, mul_add, sum_add_distrib, ← sum_mul,
        Cslib.Probability.PMF.sum_toReal, one_mul, hcond T (historyOfArms env prev)]
    simp only [hstep, mul_add, sum_add_distrib, ← sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Tower-property unbiasedness of cumulative importance-weighted estimates along `trajectoryPMF`
for any randomized policy `pol` with strictly positive arm probabilities `probFn`. -/
theorem expected_sum_importanceWeightedEst_eq [DecidableEq ι] (pol : RandomizedPolicy ι)
    (probFn : List (BanditStep ι) → ι → ℝ)
    (hplay : ∀ hist a, (pol.play hist a).toReal = probFn hist a)
    (hne : ∀ hist a, probFn hist a ≠ 0)
    (env : ℕ → ι → ℝ) (T : ℕ) (i : ι) :
    (∑ traj : Fin T → ι, (trajectoryPMF pol env T traj).toReal *
      ∑ t : Fin T, importanceWeightedEst (probFn (prefixHistory env traj t.val t.isLt.le))
        ⟨traj t, env t (traj t)⟩ i) =
      ∑ t ∈ range T, env t i :=
  expected_sum_prefix_eq pol env
    (fun t hist a => importanceWeightedEst (probFn hist) ⟨a, env t a⟩ i)
    (fun t => env t i)
    (fun t hist => by
      simp_rw [hplay]
      exact sum_importanceWeightedEst (env t) (hne hist i))
    T

/-- Tower-property second-moment identity `𝔼[∑_t v_t(I_t)² / p_t(I_t)] = ∑_{t < T} ∑_a v_t(a)²`
for any randomized policy `pol` with strictly positive arm probabilities `probFn`. -/
theorem expected_sum_sq_div_probFn_eq (pol : RandomizedPolicy ι)
    (probFn : List (BanditStep ι) → ι → ℝ)
    (hplay : ∀ hist a, (pol.play hist a).toReal = probFn hist a)
    (hne : ∀ hist a, probFn hist a ≠ 0)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    (∑ traj : Fin T → ι, (trajectoryPMF pol env T traj).toReal *
      ∑ t : Fin T, env t (traj t) ^ 2 / probFn (prefixHistory env traj t.val t.isLt.le) (traj t)) =
      ∑ t ∈ range T, ∑ a : ι, env t a ^ 2 :=
  expected_sum_prefix_eq pol env
    (fun t hist a => env t a ^ 2 / probFn hist a)
    (fun t => ∑ a : ι, env t a ^ 2)
    (fun t hist => by
      simp_rw [hplay]
      exact sum_congr rfl fun a _ => mul_div_cancel₀ _ (hne hist a))
    T

end Tower

end Cslib.MachineLearning.OnlineLearning.Bandits
