/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to Cslib/Crypto/Game.lean)

public import CslibFrontier.Crypto.Game
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal

/-!
# Comparing success probabilities

A bound on the mass of `true` in one experiment transfers to its success probability, without
unfolding `succProbability` or discharging the finiteness of a probability mass by hand. A bound on
the distinguishing advantage of two experiments bounds one success probability by the other.

## Main results

* `Cslib.Crypto.Game.succProbability_mono`: success probability is monotone in the mass of
  `true`.
* `Cslib.Crypto.Game.succProbability_bind_pure_le_add`: union bound for Boolean tests of one
  distribution.
* `Cslib.Crypto.Game.succProbability_le_add_of_advantage_le`,
  `Cslib.Crypto.Game.coe_succProbability_le_add_of_advantage_le`: bound a game's success probability
  by another game's success probability plus their distinguishing advantage.
* `Cslib.Crypto.Game.apply_true_le_of_advantage_le`: an `ℝ≥0` advantage bound between two games
  implies mutual `ℝ≥0∞` upper bounds on their acceptance probabilities.
* `Cslib.Crypto.Game.succProbability_sub_eq_of_add_eq`: signed success-probability difference
  equality from a cross-added `ℝ≥0∞` probability identity on games.
* `Cslib.Crypto.Game.sq_sub_mul_le_bind`: pointwise quadratic bounds
  `ε(a) ^ 2 - κ * ε(a) ≤ ε'(a)` survive averaging over `a ← ν` by Jensen's inequality.
* `Cslib.Crypto.Game.succProbability_bind_le_of_imp`,
  `Cslib.Crypto.Game.succProbability_bind_eq_one_of_forall`,
  `Cslib.Crypto.Game.succProbability_bind_ite_pure_true_le`: pointwise implication, exact
  probability-`1` lifting, and two-branch hit-or-tail union bounds across `PMF.bind`.
-/

public section

namespace Cslib.Crypto.Game

open scoped ENNReal NNReal

/-- Success probability is monotone in the mass of `true`. -/
theorem succProbability_mono {g₁ g₂ : Game} (h : g₁ true ≤ g₂ true) :
    g₁.succProbability ≤ g₂.succProbability :=
  ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) h

/-- **Union bound for Boolean tests of one distribution**: if `f a` implies `g₁ a ∨ g₂ a` on the
support of `p`, then testing `f` succeeds with probability at most the sum for `g₁` and `g₂`. -/
theorem succProbability_bind_pure_le_add {α : Type} (p : PMF α) {f g₁ g₂ : α → Bool}
    (h : ∀ a ∈ p.support, f a = true → g₁ a = true ∨ g₂ a = true) :
    succProbability (p.bind fun a => PMF.pure (f a)) ≤
      succProbability (p.bind fun a => PMF.pure (g₁ a)) +
        succProbability (p.bind fun a => PMF.pure (g₂ a)) := by
  unfold succProbability
  rw [← ENNReal.toNNReal_add (PMF.apply_ne_top _ true) (PMF.apply_ne_top _ true)]
  exact ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ true, PMF.apply_ne_top _ true⟩)
    (Probability.PMF.map_true_le_add p h)

/-- Bounding `advantage g₀ g₁ ≤ B` bounds `succProbability g₀ ≤ succProbability g₁ + B`. -/
theorem succProbability_le_add_of_advantage_le {g₀ g₁ : Game} {B : ℝ≥0}
    (h : advantage g₀ g₁ ≤ B) :
    succProbability g₀ ≤ succProbability g₁ + B := by
  have htri := advantage_triangle g₀ g₁ (PMF.pure false)
  rw [advantage_pure_false, advantage_pure_false, add_comm] at htri
  exact htri.trans (add_le_add le_rfl h)

/-- Real-valued version of `succProbability_le_add_of_advantage_le`. -/
theorem coe_succProbability_le_add_of_advantage_le {g₀ g₁ : Game} {B : ℝ}
    (h : (advantage g₀ g₁ : ℝ) ≤ B) :
    (succProbability g₀ : ℝ) ≤ (succProbability g₁ : ℝ) + B := by
  have htri := NNReal.coe_le_coe.mpr
    (succProbability_le_add_of_advantage_le (g₀ := g₀) (g₁ := g₁) le_rfl)
  rw [NNReal.coe_add] at htri
  exact htri.trans (add_le_add le_rfl h)

/-- An `ℝ≥0` advantage bound between two games implies mutual `ℝ≥0∞` upper bounds on their
acceptance probabilities. -/
theorem apply_true_le_of_advantage_le {g₁ g₂ : Game} {c : ℝ≥0}
    (h : advantage g₁ g₂ ≤ c) :
    g₁ true ≤ g₂ true + (c : ℝ≥0∞) ∧ g₂ true ≤ g₁ true + (c : ℝ≥0∞) := by
  have hle {a b : Game} (hab : advantage a b ≤ c) : a true ≤ b true + (c : ℝ≥0∞) := by
    have hsucc := ENNReal.coe_le_coe.mpr (succProbability_le_add_of_advantage_le hab)
    rwa [ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top a true),
      ENNReal.coe_toNNReal (PMF.apply_ne_top b true)] at hsucc
  exact ⟨hle h, hle (advantage_comm g₂ g₁ ▸ h)⟩

/-- Signed difference equality from a cross-added `ENNReal` probability identity on games. -/
theorem succProbability_sub_eq_of_add_eq {g₁ g₂ h₁ h₂ : Game}
    (h : g₁ true + h₂ true = g₂ true + h₁ true) :
    (succProbability g₁ : ℝ) - succProbability g₂ =
      (succProbability h₁ : ℝ) - succProbability h₂ := by
  rw [sub_eq_sub_iff_add_eq_add, coe_succProbability, coe_succProbability,
    coe_succProbability, coe_succProbability,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h, add_comm (g₂ true)]

/-- Pointwise quadratic bounds `ε(a) ^ 2 - κ * ε(a) ≤ ε'(a)` on game success probabilities survive
averaging over `a ← ν` by Jensen's inequality (`Probability.PMF.sq_tsum_le_tsum_sq`). -/
theorem sq_sub_mul_le_bind {α : Type*} (ν : PMF α) (G H : α → Game) {κ : ℝ}
    (h : ∀ a ∈ ν.support,
      (succProbability (G a) : ℝ) ^ 2 - κ * succProbability (G a) ≤ succProbability (H a)) :
    (succProbability (ν.bind G) : ℝ) ^ 2 - κ * succProbability (ν.bind G) ≤
      succProbability (ν.bind H) := by
  simp only [succProbability, ENNReal.coe_toNNReal_eq_toReal] at h ⊢
  set g : α → ℝ := fun a => (G a true).toReal
  set f : α → ℝ := fun a => (H a true).toReal
  have hg0 (a : α) : 0 ≤ g a := ENNReal.toReal_nonneg
  have hg1 (a : α) : g a ≤ 1 := Probability.PMF.toReal_apply_le_one (G a) true
  have hbounded {k : α → ℝ} (k0 : ∀ a, 0 ≤ k a) (k1 : ∀ a, k a ≤ 1) :
      Summable fun a => (ν a).toReal * k a :=
    Probability.PMF.summable_toReal_mul_of_abs_le ν k (C := 1) fun a _ =>
      (abs_of_nonneg (k0 a)).trans_le (k1 a)
  have hsumg := hbounded hg0 hg1
  have hsumg2 := hbounded (fun a => sq_nonneg (g a)) fun a => pow_le_one₀ (hg0 a) (hg1 a)
  have hsumf := hbounded (fun _ => ENNReal.toReal_nonneg) fun a =>
    Probability.PMF.toReal_apply_le_one (H a) true
  have hpoint (a : α) :
      (ν a).toReal * g a ^ 2 - κ * ((ν a).toReal * g a) ≤ (ν a).toReal * f a := by
    by_cases ha : a ∈ ν.support
    · calc _ = (ν a).toReal * (g a ^ 2 - κ * g a) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
    · simp [(PMF.apply_eq_zero_iff ν a).mpr ha]
  rw [Probability.PMF.bind_apply_toReal_tsum, Probability.PMF.bind_apply_toReal_tsum]
  calc (∑' a, (ν a).toReal * g a) ^ 2 - κ * (∑' a, (ν a).toReal * g a)
      ≤ ∑' a, (ν a).toReal * g a ^ 2 - κ * (∑' a, (ν a).toReal * g a) := by
        gcongr
        exact Probability.PMF.sq_tsum_le_tsum_sq ν hg0 hg1
    _ = ∑' a, ((ν a).toReal * g a ^ 2 - κ * ((ν a).toReal * g a)) := by
        rw [hsumg2.tsum_sub (hsumg.mul_left κ), tsum_mul_left]
    _ ≤ ∑' a, (ν a).toReal * f a :=
        (hsumg2.sub (hsumg.mul_left κ)).tsum_le_tsum hpoint hsumf

/-- Pointwise implication on supported sample-and-output pairs lifts `Game.succProbability` across
dependent `PMF.bind` experiments. -/
theorem succProbability_bind_le_of_imp {α : Type*} {β : α → Type*}
    (μ : PMF α) (f : ∀ a, PMF (β a)) (p q : ∀ a, β a → Prop)
    (hpq : ∀ a ∈ μ.support, ∀ b ∈ (f a).support, p a b → q a b) :
    succProbability (μ.bind fun a => (f a).map fun b =>
        @decide (p a b) (Classical.propDecidable _)) ≤
      succProbability (μ.bind fun a => (f a).map fun b =>
        @decide (q a b) (Classical.propDecidable _)) :=
  succProbability_mono <|
    Probability.PMF.bind_apply_mono_on_support μ true fun a ha =>
      Probability.PMF.map_true_mono (f a) fun b hb hp => by
        classical
        simpa using hpq a ha b hb (by simpa using hp)

/-- If every supported sample-and-output pair satisfies `p a b`, then testing `p` in `μ.bind f`
succeeds with probability `1`. -/
theorem succProbability_bind_eq_one_of_forall {α : Type*} {β : α → Type*}
    (μ : PMF α) (f : ∀ a, PMF (β a)) (p : ∀ a, β a → Prop)
    (hp : ∀ a ∈ μ.support, ∀ b ∈ (f a).support, p a b) :
    succProbability (μ.bind fun a => (f a).map fun b =>
        @decide (p a b) (Classical.propDecidable _)) = 1 := by
  have h1 : (μ.bind fun a => (f a).map fun b =>
      @decide (p a b) (Classical.propDecidable _)) = PMF.pure true :=
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun a ha =>
      Probability.PMF.map_eq_pure_iff.mpr fun b hb =>
        @decide_eq_true _ (Classical.propDecidable _) (hp a ha b hb)
  simp [h1, succProbability]

/-- **Two-branch union bound**: if a first-stage check `hit` causes immediate acceptance and
otherwise execution falls back to `tail`, the combined success probability is at most the hitting
probability plus the uniform support tail bound `c₂` over missed samples. -/
theorem succProbability_bind_ite_pure_true_le {α : Type*} (p : PMF α) (hit : α → Bool)
    (tail : α → Game) {c₂ : ℝ≥0}
    (h2 : ∀ x ∈ p.support, hit x = false → succProbability (tail x) ≤ c₂) :
    succProbability (p.bind fun x => if hit x then PMF.pure true else tail x) ≤
      succProbability (p.bind fun x => PMF.pure (hit x)) + c₂ := by
  have hle :
      (p.bind fun x => if hit x then PMF.pure true else tail x) true ≤
        (p.bind fun x => PMF.pure (hit x)) true + (c₂ : ℝ≥0∞) := by
    refine Probability.PMF.bind_apply_le_add_const_on_support p true fun x hx => ?_
    cases hhit : hit x
    · have ht : (tail x) true ≤ (c₂ : ℝ≥0∞) := by
        simpa only [succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)] using
          (ENNReal.coe_le_coe.mpr (h2 x hx hhit))
      simp [PMF.pure_apply, ht]
    · simp
  exact ENNReal.coe_le_coe.mp <| by
    simpa only [succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), ENNReal.coe_add]
      using hle

end Cslib.Crypto.Game
