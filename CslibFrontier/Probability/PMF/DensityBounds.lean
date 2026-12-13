/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Composing multiplicative bounds on discrete distributions

## Main results

* `Cslib.Probability.PMF.eq_of_le`: pointwise inequality between two `PMF`s forces equality.
* `Cslib.Probability.PMF.mul_map_apply_le`: deterministic maps preserve lower density bounds.
* `Cslib.Probability.PMF.bind_apply_le_mul_of_le_mul`,
  `Cslib.Probability.PMF.mul_bind_apply_le_of_mul_le`,
  `Cslib.Probability.PMF.mul_bind_apply_le`: density bounds multiply under sequential sampling,
  including when the second distribution depends on the first result or only one outcome is
  compared.
* `Cslib.Probability.PMF.bind_apply_le_mul_bind_apply_add_on_support`,
  `Cslib.Probability.PMF.bind_apply_le_mul_bind_apply_add`,
  `Cslib.Probability.PMF.bind_apply_le_mul_bind_apply_on_support`,
  `Cslib.Probability.PMF.bind_apply_le_mul_bind_apply`: an affine bound at one outcome of every
  continuation (even when assumed only on `p.support`) survives the initial draw, and so does its
  multiplicative case `ε = 0`.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α β : Type*}

/-- Two discrete probability distributions ordered pointwise are equal. -/
theorem eq_of_le {p q : PMF α} (hle : ∀ x, p x ≤ q x) : p = q := by
  have hdiff : ∑' x, (q x - p x) = 0 := by
    have hadd : ∑' x, p x + ∑' x, (q x - p x) = ∑' x, q x := by
      rw [← tsum_add]
      exact tsum_congr fun x => add_tsub_cancel_of_le (hle x)
    rw [p.tsum_coe, q.tsum_coe] at hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hadd.trans (add_zero 1).symm)
  ext x
  exact le_antisymm (hle x) (tsub_eq_zero_iff_le.mp (tsum_eq_zero_iff.mp hdiff x))

/-- A deterministic map preserves a pointwise lower density bound. -/
theorem mul_map_apply_le {p q : PMF α} {c : ℝ≥0∞} (h : ∀ a, c * q a ≤ p a)
    (f : α → β) (b : β) : c * q.map f b ≤ p.map f b := by
  classical
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  split_ifs
  · exact h a
  · simp

/-- Upper density factors for the initial draw and every continuation multiply. -/
theorem bind_apply_le_mul_of_le_mul {p q : PMF α} {f g : α → PMF β} {c d : ℝ≥0∞}
    (hp : ∀ a, p a ≤ c * q a) (hf : ∀ a b, f a b ≤ d * g a b) (b : β) :
    p.bind f b ≤ (c * d) * q.bind g b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  calc
    p a * f a b ≤ (c * q a) * (d * g a b) := mul_le_mul' (hp a) (hf a b)
    _ = c * d * (q a * g a b) := by ac_rfl

/-- A bound by `c` times another continuation plus a constant `ε`, at one outcome on `p.support`,
survives the same initial draw: the constant is averaged against a probability distribution, so it
is not multiplied. -/
theorem bind_apply_le_mul_bind_apply_add_on_support (p : PMF α) {f g : α → PMF β} {c ε : ℝ≥0∞}
    {b : β} (h : ∀ a ∈ p.support, f a b ≤ c * g a b + ε) :
    p.bind f b ≤ c * p.bind g b + ε := by
  simp only [PMF.bind_apply]
  exact (tsum_mul_mono_support p h).trans_eq (tsum_mul_affine p (fun a => g a b) c ε)

/-- A bound by `c` times another continuation plus a constant `ε`, at one outcome, survives the
same initial draw: the constant is averaged against a probability distribution, so it is not
multiplied. -/
theorem bind_apply_le_mul_bind_apply_add (p : PMF α) {f g : α → PMF β} {c ε : ℝ≥0∞} {b : β}
    (h : ∀ a, f a b ≤ c * g a b + ε) : p.bind f b ≤ c * p.bind g b + ε :=
  bind_apply_le_mul_bind_apply_add_on_support p fun a _ => h a

/-- A bound by `c` times another continuation at one outcome survives the same initial draw: the
case `ε = 0` of `bind_apply_le_mul_bind_apply_add`. Unlike `bind_apply_le_mul_of_le_mul`, the
continuations are compared only at `b`. -/
theorem bind_apply_le_mul_bind_apply (p : PMF α) {f g : α → PMF β} {c : ℝ≥0∞} {b : β}
    (h : ∀ a, f a b ≤ c * g a b) : p.bind f b ≤ c * p.bind g b := by
  simpa using bind_apply_le_mul_bind_apply_add p (ε := 0) (fun a => by simpa using h a)

/-- A variant of `bind_apply_le_mul_bind_apply` requiring the pointwise continuation bound only
on `p.support`. -/
theorem bind_apply_le_mul_bind_apply_on_support (p : PMF α) {f g : α → PMF β} {c : ℝ≥0∞} {b : β}
    (h : ∀ a ∈ p.support, f a b ≤ c * g a b) : p.bind f b ≤ c * p.bind g b := by
  simpa using bind_apply_le_mul_bind_apply_add_on_support p (ε := 0)
    (fun a ha => by simpa using h a ha)

/-- Lower density factors for the initial draw and every continuation multiply. -/
theorem mul_bind_apply_le_of_mul_le {p q : PMF α} {f g : α → PMF β} {c d : ℝ≥0∞}
    (hp : ∀ a, c * q a ≤ p a) (hf : ∀ a b, d * g a b ≤ f a b) (b : β) :
    (c * d) * q.bind g b ≤ p.bind f b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  calc
    c * d * (q a * g a b) = (c * q a) * (d * g a b) := by ac_rfl
    _ ≤ p a * f a b := mul_le_mul' (hp a) (hf a b)

/-- A lower density factor `c` on every continuation at one outcome `b` survives the same initial
draw `p`. Unlike `mul_bind_apply_le_of_mul_le`, the continuations are compared only at `b`. -/
theorem mul_bind_apply_le (p : PMF α) {f g : α → PMF β} {c : ℝ≥0∞} {b : β}
    (h : ∀ a, c * f a b ≤ g a b) : c * p.bind f b ≤ p.bind g b := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h a) zero_le

end Cslib.Probability.PMF
