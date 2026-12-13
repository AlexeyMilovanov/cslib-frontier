/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
import CslibFrontier.Probability.Distinguishing

/-!
# Attack success from a witness: an upper bound on the trace count

`Probability/Distinguishing` bounds the advantage of every test from above, so a target
advantage needs many traces. This file proves the converse for one concrete test, so that the
trace count of a design is bracketed from both sides.

**Witness.** Two secrets whose traces have, at one sample `t`, means `m₀` and `m₁` with
`|m₀ - m₁| ≥ Δ ≥ 0` (non-trivial when `Δ > 0`). The attacker knows `m₀` and `m₁` (a profiled
setting), takes the sample `t` of each of `N` independent traces, and answers the secret whose mean
is nearer to the average of these samples, `0` on ties. The set of records on which it answers `0`
is `Cslib.Probability.nearestMeanTest`, stated with the sum `∑ j, (f (x j) - m_b)`, which is `N`
times the distance of the average from `m_b`. When the noise at `t` has the same variance under
both secrets, this is the likelihood-ratio test for the samples at `t`.

**Statement.** If the centred sample is sub-Gaussian with parameter `c` under each secret
(`ProbabilityTheory.HasSubgaussianMGF`), independently across traces, the test errs with
probability at most `exp (-(N Δ²) / (8 c))` under each secret
(`Cslib.Probability.measureReal_pi_compl_nearestMeanTest_le`,
`Cslib.Probability.measureReal_pi_nearestMeanTest_le`), so its advantage is at least
`1 - 2 exp (-(N Δ²) / (8 c))`, and at least `1 - 2 δ` once `8 c ln (1 / δ) ≤ N Δ²`
(`Cslib.Probability.one_sub_two_mul_le_measureReal_pi_nearestMeanTest_sub`). The error event is
that the sum of `N` independent centred noises reaches `N Δ / 2` (in the direction of the other
mean), and Hoeffding's inequality for sub-Gaussian sums
(`ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`) bounds it by
`exp (-(N Δ / 2)² / (2 N c))`. Only the sub-Gaussian property is used, so the statement covers
noise that is not Gaussian, for example noise in an interval of length `2 s`, which has parameter
`s²` by Hoeffding's lemma (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`).

**Gaussian noise.** For traces with the law of `Probability/Distinguishing`, mean vector `m_b`
plus Gaussian noise of variance `v ≤ σ²`, independent across samples and traces, the centred
sample at `t` is sub-Gaussian with parameter `σ²`, so the advantage is at least `1 - 2 δ` once
`8 σ² ln (1 / δ) ≤ N Δ²`
(`Cslib.Probability.one_sub_two_mul_le_measureReal_pi_gaussianReal_nearestMeanTest_sub`).

**The bracket.** With the noise variance exactly `v > 0` and the mean vectors within `a` of each
other in Euclidean norm, `8 v ln (1 / δ) ≤ N Δ²` traces suffice for advantage `1 - 2 δ`, and every
test with that advantage needs `4 (1 - 2 δ)² v ≤ N a²`
(`Cslib.Probability.trace_count_bracket_pi_gaussianReal`, the second half by
`Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub`). With `Δ = a`
both ends are `v / a²` times a factor depending only on `δ`. The upper end is about this test,
not the best attack.

The test is profiled: it uses the true means. An unprofiled attack, which estimates the means from
the same traces over several key hypotheses, is not covered here.

## Main results

* `Cslib.Probability.nearestMeanTest`, `Cslib.Probability.mem_nearestMeanTest`,
  `Cslib.Probability.measurableSet_nearestMeanTest`: the profiled nearest-mean test set, its
  membership characterization, and its measurability.
* `Cslib.Probability.measureReal_pi_compl_nearestMeanTest_le`,
  `Cslib.Probability.measureReal_pi_nearestMeanTest_le`: the error bound under each secret.
* `Cslib.Probability.one_sub_two_mul_le_measureReal_pi_nearestMeanTest_sub`: the trace count for
  advantage `1 - 2 δ` under sub-Gaussian noise.
* `Cslib.Probability.one_sub_two_mul_le_measureReal_pi_gaussianReal_nearestMeanTest_sub`: the same
  under Gaussian noise of variance at most `σ²`.
* `Cslib.Probability.trace_count_bracket_pi_gaussianReal`: the bracket.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {N : ℕ} {Ω : Type*}

/-- The profiled **nearest-mean test** at an observable `f`: the records of `N` traces on which
the average of `f` over the traces is at least as close to `m₀` as to `m₁`, that is, on which the
test answers `0`. It is written with sums, `|∑ j, (f (x j) - m₀)| ≤ |∑ j, (f (x j) - m₁)|`, which
is `N` times the comparison of distances from the average. -/
def nearestMeanTest (N : ℕ) (f : Ω → ℝ) (m₀ m₁ : ℝ) : Set (Fin N → Ω) :=
  {x | |∑ j, (f (x j) - m₀)| ≤ |∑ j, (f (x j) - m₁)|}

/-- A trace record lies in `nearestMeanTest N f m₀ m₁` iff its summed deviation from `m₀` is at
most its summed deviation from `m₁` in absolute value. -/
@[simp]
theorem mem_nearestMeanTest {f : Ω → ℝ} {m₀ m₁ : ℝ} {x : Fin N → Ω} :
    x ∈ nearestMeanTest N f m₀ m₁ ↔ |∑ j, (f (x j) - m₀)| ≤ |∑ j, (f (x j) - m₁)| :=
  Iff.rfl

variable [MeasurableSpace Ω]

/-- The nearest-mean test at a measurable observable is a measurable set. -/
theorem measurableSet_nearestMeanTest {f : Ω → ℝ} (hf : Measurable f) (m₀ m₁ : ℝ) :
    MeasurableSet (nearestMeanTest N f m₀ m₁) :=
  measurableSet_le (by fun_prop) (by fun_prop)

/-- Hoeffding's inequality for independent traces: if `g` is sub-Gaussian with parameter `c`
under each trace law, then `∑ j, g (x j) ≥ ε ≥ 0` has probability at most
`exp (-ε² / (2 N c))` under the product law. -/
private theorem measureReal_pi_le_sum_le {μ : Fin N → Measure Ω} [∀ j, IsProbabilityMeasure (μ j)]
    {g : Ω → ℝ} {c : ℝ≥0} (hg : ∀ j, HasSubgaussianMGF g c (μ j)) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real {x | ε ≤ ∑ j, g (x j)} ≤ exp (-ε ^ 2 / (2 * (N * c))) := by
  have hind : iIndepFun (fun j (x : Fin N → Ω) => g (x j)) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => g) fun j => (hg j).aemeasurable
  have hsub (j : Fin N) : HasSubgaussianMGF (fun x : Fin N → Ω => g (x j)) c (Measure.pi μ) :=
    HasSubgaussianMGF.of_map (Y := Function.eval j) (measurable_pi_apply j).aemeasurable
      (by rw [(measurePreserving_eval μ j).map_eq]; exact hg j)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => c)
    (s := Finset.univ) (fun j _ => hsub j) hε
  simpa using h

/-- **The geometry of an error.** If `y - n E` is at least as close to `0` as `y` is, with
`n > 0` and `|E| ≥ Δ > 0`, then `y` has moved at least `n Δ / 2` in the direction of `E`. -/
private theorem le_ite_mul_of_abs_sub_le {y E Δ n : ℝ} (hn : 0 < n) (hΔ : 0 < Δ)
    (hE : Δ ≤ |E|) (h : |y - n * E| ≤ |y|) :
    n * Δ / 2 ≤ (if 0 ≤ E then (1 : ℝ) else -1) * y := by
  have h2 : n * E ^ 2 ≤ 2 * E * y := by
    have := sq_le_sq.2 h
    nlinarith
  split_ifs with hE0
  · rw [abs_of_nonneg hE0] at hE
    have h3 : n * E ≤ 2 * y := le_of_mul_le_mul_left (by nlinarith) (hΔ.trans_le hE)
    nlinarith [mul_le_mul_of_nonneg_left hE hn.le]
  · rw [abs_of_neg (not_le.1 hE0)] at hE
    have h3 : -(n * E) ≤ -(2 * y) := le_of_mul_le_mul_left (by nlinarith) (hΔ.trans_le hE)
    nlinarith [mul_le_mul_of_nonneg_left hE hn.le]

/-- **The error bound, generic form.** Under a product law whose centred observable
`f - m` is sub-Gaussian with parameter `c` in every trace, a nearest-mean comparison between `m`
and another mean `m'` with `|m - m'| ≥ Δ ≥ 0` puts `m'` at least as near with probability at
most `exp (-(N Δ²) / (8 c))`. -/
private theorem measureReal_pi_abs_sum_sub_le_le {μ : Fin N → Measure Ω}
    [∀ j, IsProbabilityMeasure (μ j)] {f : Ω → ℝ} {m m' Δ : ℝ} {c : ℝ≥0} (hΔ : 0 ≤ Δ)
    (hw : Δ ≤ |m - m'|) (hf : ∀ j, HasSubgaussianMGF (fun ω => f ω - m) c (μ j)) :
    (Measure.pi μ).real {x | |∑ j, (f (x j) - m')| ≤ |∑ j, (f (x j) - m)|} ≤
      exp (-(N * Δ ^ 2) / (8 * c)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rcases hΔ.eq_or_lt with rfl | hΔ
  · simp
  set r : ℝ := if 0 ≤ m' - m then 1 else -1
  have hsub (j : Fin N) : HasSubgaussianMGF (fun ω => r * (f ω - m)) c (μ j) := by
    convert (hf j).const_mul r using 1
    ext
    change (c : ℝ) = r ^ 2 * c
    rw [show r ^ 2 = 1 by dsimp only [r]; split_ifs <;> norm_num, one_mul]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  calc (Measure.pi μ).real {x | |∑ j, (f (x j) - m')| ≤ |∑ j, (f (x j) - m)|}
      ≤ (Measure.pi μ).real {x | N * Δ / 2 ≤ ∑ j, r * (f (x j) - m)} := by
        refine measureReal_mono (fun x hx => ?_)
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [← Finset.mul_sum]
        refine le_ite_mul_of_abs_sub_le hN' hΔ (by rwa [abs_sub_comm]) ?_
        convert hx using 2
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
    _ ≤ exp (-(N * Δ / 2) ^ 2 / (2 * (N * c))) := measureReal_pi_le_sum_le hsub (by positivity)
    _ = exp (-(N * Δ ^ 2) / (8 * c)) := by
        rcases eq_or_ne (c : ℝ) 0 with hc | hc
        · simp [hc]
        · congr 1
          field_simp
          ring

variable {μ₀ μ₁ : Fin N → Measure Ω} [∀ j, IsProbabilityMeasure (μ₀ j)]
  [∀ j, IsProbabilityMeasure (μ₁ j)] {f : Ω → ℝ} {m₀ m₁ Δ : ℝ} {c : ℝ≥0}

/-- **Error under secret `0`.** If the centred observable `f - m₀` is sub-Gaussian with parameter
`c` in every trace under secret `0`, independently across traces, and `|m₀ - m₁| ≥ Δ ≥ 0`, the
nearest-mean test answers `1` with probability at most `exp (-(N Δ²) / (8 c))`. -/
theorem measureReal_pi_compl_nearestMeanTest_le (hΔ : 0 ≤ Δ) (hw : Δ ≤ |m₀ - m₁|)
    (h₀ : ∀ j, HasSubgaussianMGF (fun ω => f ω - m₀) c (μ₀ j)) :
    (Measure.pi μ₀).real (nearestMeanTest N f m₀ m₁)ᶜ ≤ exp (-(N * Δ ^ 2) / (8 * c)) :=
  (measureReal_mono fun _ hx => by
    simp only [Set.mem_compl_iff, mem_nearestMeanTest, not_le] at hx
    exact hx.le).trans
    (measureReal_pi_abs_sum_sub_le_le hΔ hw h₀)

/-- **Error under secret `1`.** If the centred observable `f - m₁` is sub-Gaussian with parameter
`c` in every trace under secret `1`, independently across traces, and `|m₀ - m₁| ≥ Δ ≥ 0`, the
nearest-mean test answers `0` with probability at most `exp (-(N Δ²) / (8 c))`. -/
theorem measureReal_pi_nearestMeanTest_le (hΔ : 0 ≤ Δ) (hw : Δ ≤ |m₀ - m₁|)
    (h₁ : ∀ j, HasSubgaussianMGF (fun ω => f ω - m₁) c (μ₁ j)) :
    (Measure.pi μ₁).real (nearestMeanTest N f m₀ m₁) ≤ exp (-(N * Δ ^ 2) / (8 * c)) :=
  measureReal_pi_abs_sum_sub_le_le hΔ (by rwa [abs_sub_comm]) h₁

/-- **Trace count for advantage `1 - 2 δ`, sub-Gaussian noise.** In the setting of
`measureReal_pi_compl_nearestMeanTest_le` and `measureReal_pi_nearestMeanTest_le`, with `c > 0`:
once `8 c ln (1 / δ) ≤ N Δ²`, the nearest-mean test errs with probability at most `δ` under each
secret, so its advantage is at least `1 - 2 δ`. -/
theorem one_sub_two_mul_le_measureReal_pi_nearestMeanTest_sub (hc : 0 < c) (hΔ : 0 ≤ Δ)
    (hw : Δ ≤ |m₀ - m₁|) (h₀ : ∀ j, HasSubgaussianMGF (fun ω => f ω - m₀) c (μ₀ j))
    (h₁ : ∀ j, HasSubgaussianMGF (fun ω => f ω - m₁) c (μ₁ j)) {δ : ℝ} (hδ : 0 < δ)
    (hN : 8 * c * log (1 / δ) ≤ N * Δ ^ 2) :
    1 - 2 * δ ≤
      (Measure.pi μ₀).real (nearestMeanTest N f m₀ m₁) -
        (Measure.pi μ₁).real (nearestMeanTest N f m₀ m₁) := by
  have hc' : (0 : ℝ) < c := hc
  have hexp : exp (-(N * Δ ^ 2) / (8 * c)) ≤ δ := by
    rw [← exp_log hδ, exp_le_exp, div_le_iff₀ (by positivity)]
    rw [one_div, log_inv] at hN
    linarith
  have e₀ := measureReal_pi_compl_nearestMeanTest_le hΔ hw h₀
  have e₁ := measureReal_pi_nearestMeanTest_le (μ₁ := μ₁) hΔ hw h₁
  have huniv := measureReal_union_le (μ := Measure.pi μ₀)
    (nearestMeanTest N f m₀ m₁) (nearestMeanTest N f m₀ m₁)ᶜ
  rw [Set.union_compl_self, probReal_univ] at huniv
  linarith

/-- **Gaussian noise is sub-Gaussian at every sample.** For a trace with mean vector `m` and
Gaussian noise of variance `v ≤ σ²` independent across samples, the centred sample `x t - m t` is
sub-Gaussian with parameter `σ²`. -/
private theorem hasSubgaussianMGF_pi_gaussianReal_sub {d : ℕ} {m : Fin d → ℝ} {v σsq : ℝ≥0}
    (hv : v ≤ σsq) (t : Fin d) :
    HasSubgaussianMGF (fun x : Fin d → ℝ => x t - m t) σsq
      (Measure.pi fun k => gaussianReal (m k) v) := by
  have hlaw : HasLaw (fun x : Fin d → ℝ => x t - m t) (gaussianReal 0 v)
      (Measure.pi fun k => gaussianReal (m k) v) := by
    have h : HasLaw (fun x : Fin d → ℝ => x t) (gaussianReal (m t) v)
        (Measure.pi fun k => gaussianReal (m k) v) :=
      ⟨(measurable_pi_apply t).aemeasurable, (measurePreserving_eval _ t).map_eq⟩
    simpa using gaussianReal_sub_const h (m t)
  refine ⟨fun s => ?_, fun s => ?_⟩
  · rw [← mgf_pos_iff, mgf_gaussianReal hlaw]
    exact exp_pos _
  · rw [mgf_gaussianReal hlaw, zero_mul, zero_add, exp_le_exp]
    have : (v : ℝ) ≤ σsq := hv
    nlinarith [sq_nonneg s]

variable {d : ℕ} {m₀ m₁ : Fin d → ℝ} {v σsq : ℝ≥0}

/-- **Trace count for advantage `1 - 2 δ`, Gaussian noise.** Let `N` independent traces of `d`
samples be the mean vector `m_b` plus Gaussian noise of variance `v ≤ σ²`, `σ² > 0`, independent
across samples and traces, and let the means differ by at least `Δ ≥ 0` at the sample `t`. Once
`8 σ² ln (1 / δ) ≤ N Δ²`, the nearest-mean test at `t` has advantage at least `1 - 2 δ`. -/
theorem one_sub_two_mul_le_measureReal_pi_gaussianReal_nearestMeanTest_sub (hσ : 0 < σsq)
    (hv : v ≤ σsq) {t : Fin d} (hΔ : 0 ≤ Δ) (hw : Δ ≤ |m₀ t - m₁ t|) {δ : ℝ} (hδ : 0 < δ)
    (hN : 8 * σsq * log (1 / δ) ≤ N * Δ ^ 2) :
    1 - 2 * δ ≤
      (Measure.pi fun _ : Fin N => Measure.pi fun k => gaussianReal (m₀ k) v).real
          (nearestMeanTest N (fun x => x t) (m₀ t) (m₁ t)) -
        (Measure.pi fun _ : Fin N => Measure.pi fun k => gaussianReal (m₁ k) v).real
          (nearestMeanTest N (fun x => x t) (m₀ t) (m₁ t)) :=
  one_sub_two_mul_le_measureReal_pi_nearestMeanTest_sub hσ hΔ hw
    (fun _ => hasSubgaussianMGF_pi_gaussianReal_sub hv t)
    (fun _ => hasSubgaussianMGF_pi_gaussianReal_sub hv t) hδ hN

/-- **The trace-count bracket for Gaussian noise.** Consider independent traces of `d` samples
given by the mean vector `m_b` plus Gaussian noise of variance exactly `v > 0`, independent across
samples and traces. Let the means differ by at least `Δ ≥ 0` at the sample `t` and by at most `a`
in Euclidean norm, and let `0 < δ ≤ 1 / 2`. Then:
* for every `N` with `8 v ln (1 / δ) ≤ N Δ²`, `N` traces suffice: the nearest-mean test at `t` has
  advantage at least `1 - 2 δ`;
* for every `N`, every measurable test on `N` traces with advantage at least `1 - 2 δ` needs
  `4 (1 - 2 δ)² v ≤ N a²` (`four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub`). -/
theorem trace_count_bracket_pi_gaussianReal (hv : 0 < v) {t : Fin d} (hΔ : 0 ≤ Δ)
    (hw : Δ ≤ |m₀ t - m₁ t|) {a : ℝ} (ha : ∑ k, (m₀ k - m₁ k) ^ 2 ≤ a ^ 2) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) :
    (∀ N : ℕ, 8 * v * log (1 / δ) ≤ N * Δ ^ 2 →
      1 - 2 * δ ≤
        |(Measure.pi fun _ : Fin N => Measure.pi fun k => gaussianReal (m₀ k) v).real
            (nearestMeanTest N (fun x => x t) (m₀ t) (m₁ t)) -
          (Measure.pi fun _ : Fin N => Measure.pi fun k => gaussianReal (m₁ k) v).real
            (nearestMeanTest N (fun x => x t) (m₀ t) (m₁ t))|) ∧
    ∀ (N : ℕ) (A : Set (Fin N → Fin d → ℝ)), MeasurableSet A →
      1 - 2 * δ ≤
        |(Measure.pi fun _ : Fin N => Measure.pi fun k => gaussianReal (m₀ k) v).real A -
          (Measure.pi fun _ : Fin N => Measure.pi fun k => gaussianReal (m₁ k) v).real A| →
      4 * (1 - 2 * δ) ^ 2 * v ≤ N * a ^ 2 :=
  ⟨fun _N hN => (one_sub_two_mul_le_measureReal_pi_gaussianReal_nearestMeanTest_sub hv le_rfl hΔ
      hw hδ hN).trans (le_abs_self _),
    fun _N _A hA hadv => four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub
      (s₀ := fun _ => m₀) (s₁ := fun _ => m₁) hv le_rfl (fun _ => ha) hA (by linarith) hadv⟩

end Cslib.Probability
