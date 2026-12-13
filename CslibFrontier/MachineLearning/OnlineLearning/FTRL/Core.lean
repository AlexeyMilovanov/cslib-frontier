/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.Strong
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Compact
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Follow the regularized leader: general and strongly convex core

In online convex optimization a learner plays a point `x t` of a set `K` and then suffers the loss
`ℓ t (x t)`. *Follow the regularized leader* (FTRL) [Orabona2019, Algorithm 7.1]
[Hazan2022, Algorithm 13] plays a minimizer over `K` of a regularizer plus the losses seen so far:

* **Constant regularizer** (`IsFTRL K ψ ℓ x`):
  `x t ∈ argmin_{y ∈ K} ftrlObjective ψ ℓ t y`, `ftrlObjective ψ ℓ t y = ψ y + ∑ s < t, ℓ s y`.
* **Time-varying regularizers** (`IsTimeVaryingFTRL K ψ ℓ x`, for `ψ : ℕ → E → ℝ`):
  `x t ∈ argmin_{y ∈ K} timeVaryingFtrlObjective ψ ℓ t y`,
  `timeVaryingFtrlObjective ψ ℓ t y = ψ t y + ∑ s < t, ℓ s y`.

Rounds are indexed from `0`, so `x t`, `ℓ t` and `ψ t` are the source's `x_{t+1}`, `ℓ_{t+1}` and
`ψ_{t+1}`. Minimizers need not be unique, so `IsFTRL` and `IsTimeVaryingFTRL` describe families of
runs. They exist when `K` is compact and nonempty and the regularizers and losses are continuous on
`K` (`exists_isFTRL`, `exists_isTimeVaryingFTRL`), and the run is unique under positive strong
convexity (`IsFTRL.unique`, `IsTimeVaryingFTRL.unique`).

The analysis follows [Orabona2019, §7]:
* Regret equalities `timeVaryingFtrl_regret_eq`, `timeVaryingFtrl_regret_eq_succ`, and
  `ftrl_regret_eq` [Orabona2019, Lemma 7.1].
* "Be the leader" and stability bounds `IsFTRL.add_sum_le`, `IsFTRL.regret_le_add_sum_sub`
  [Hazan2022, Lemmas 5.3–5.4], and their time-varying forms
  `IsTimeVaryingFTRL.regret_le_add_sum_sub` and `IsTimeVaryingFTRL.regret_le_add_sum_sub_of_mono`.
* Local-norm stability [Orabona2019, Lemma 7.8] (`IsTimeVaryingFTRL.regret_le_of_localNorm`,
  `.regret_le_of_localNorm_succ`, `.regret_le_of_strongConvexOnWrt`, `.regret_le_div`) and anytime
  `O(√T)` regret bounds [Orabona2019, Corollary 7.9] (`IsTimeVaryingFTRL.regret_le_sqrt_anytime`,
  `.regret_le_sqrt_anytime_optimal`).
* Constant-regularizer specializations (`IsFTRL.regret_le_wrt`, `.regret_le_div_wrt`,
  `.regret_le_sqrt_wrt`, `.regret_le`, `.regret_le_div`, `.regret_le_sqrt`) and *FTRL with
  linearized losses* [Orabona2019, §7.3] (`IsFTRL.regret_le_of_subgradient`,
  `.regret_le_of_hasFDerivWithinAt`).

The Euclidean / lazy-projection specialization (`isFTRL_euclidean_iff`, `lazyOGD`) lives in
`CslibFrontier.MachineLearning.OnlineLearning.FTRL`, which re-exports this module.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.OCO.ftrlObjective`, `IsFTRL`: constant-regularizer FTRL.
* `Cslib.MachineLearning.OnlineLearning.OCO.timeVaryingFtrlObjective`, `IsTimeVaryingFTRL`:
  time-varying FTRL.

## Main results

* `Cslib.MachineLearning.OnlineLearning.OCO.timeVaryingFtrl_regret_eq`,
  `Cslib.MachineLearning.OnlineLearning.OCO.timeVaryingFtrl_regret_eq_succ`,
  `Cslib.MachineLearning.OnlineLearning.OCO.ftrl_regret_eq`: FTRL regret equalities.
* `Cslib.MachineLearning.OnlineLearning.OCO.IsTimeVaryingFTRL.regret_le_of_localNorm`,
  `.regret_le_of_strongConvexOnWrt`, `.regret_le_div`, `.regret_le_sqrt_anytime`,
  `.regret_le_sqrt_anytime_optimal`: local-norm and anytime `O(√T)` bounds.
* `Cslib.MachineLearning.OnlineLearning.OCO.IsFTRL.regret_le_wrt`, `.regret_le_div_wrt`,
  `.regret_le_sqrt_wrt`, `.regret_le`, `.regret_le_div`, `.regret_le_sqrt`,
  `.regret_le_of_subgradient`, `.regret_le_of_hasFDerivWithinAt`: strongly convex and linearized
  FTRL bounds.
* `Cslib.MachineLearning.OnlineLearning.OCO.exists_isTimeVaryingFTRL`, `exists_isFTRL`,
  `IsTimeVaryingFTRL.unique`, `IsFTRL.unique`: existence and uniqueness.

## References

* [E. Hazan, *Introduction to Online Convex Optimization*, 2nd ed.][Hazan2022]
* [F. Orabona, *A Modern Introduction to Online Learning*][Orabona2019]
-/

public section

open Finset Real Set

namespace Cslib.MachineLearning.OnlineLearning.OCO

section TimeVarying

variable {E : Type*}

/-- The time-varying FTRL objective at round `t`: the round-`t` regularizer `ψ t` plus the losses
of the rounds before `t`. -/
noncomputable def timeVaryingFtrlObjective (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) : ℝ :=
  ψ t y + ∑ s ∈ range t, ℓ s y

theorem timeVaryingFtrlObjective_def (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) :
    timeVaryingFtrlObjective ψ ℓ t y = ψ t y + ∑ s ∈ range t, ℓ s y := by
  rw [timeVaryingFtrlObjective]

@[simp] theorem timeVaryingFtrlObjective_zero (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (y : E) :
    timeVaryingFtrlObjective ψ ℓ 0 y = ψ 0 y := by
  rw [timeVaryingFtrlObjective_def, range_zero, sum_empty, add_zero]

theorem timeVaryingFtrlObjective_succ (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) :
    timeVaryingFtrlObjective ψ ℓ (t + 1) y =
      timeVaryingFtrlObjective ψ ℓ t y + ℓ t y + (ψ (t + 1) y - ψ t y) := by
  rw [timeVaryingFtrlObjective_def, timeVaryingFtrlObjective_def, sum_range_succ]
  ring

/-- `x` is a run of follow the regularized leader on `K` with time-varying regularizers `ψ` and
losses `ℓ` [Orabona2019, Algorithm 7.1]: every `x t` lies in `K` and minimizes
`ψ t + ∑ s < t, ℓ s` there. -/
structure IsTimeVaryingFTRL (K : Set E) (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) : Prop where
  mem : ∀ t, x t ∈ K
  isMinOn : ∀ t, IsMinOn (timeVaryingFtrlObjective ψ ℓ t) K (x t)

variable {K : Set E} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → ℝ} {x : ℕ → E}

theorem IsTimeVaryingFTRL.objective_le (h : IsTimeVaryingFTRL K ψ ℓ x) (t : ℕ) {u : E}
    (hu : u ∈ K) : timeVaryingFtrlObjective ψ ℓ t (x t) ≤ timeVaryingFtrlObjective ψ ℓ t u :=
  h.isMinOn t hu

/-- Shifting each round's regularizer by a constant independent of `y` preserves
`IsTimeVaryingFTRL`. -/
theorem IsTimeVaryingFTRL.add_const (h : IsTimeVaryingFTRL K ψ ℓ x) (c : ℕ → ℝ) :
    IsTimeVaryingFTRL K (fun t y => ψ t y + c t) ℓ x :=
  ⟨h.mem, fun t y hy => by
    have hmin := h.objective_le t hy
    change timeVaryingFtrlObjective (fun t y => ψ t y + c t) ℓ t (x t) ≤
      timeVaryingFtrlObjective (fun t y => ψ t y + c t) ℓ t y
    simp only [timeVaryingFtrlObjective_def] at hmin ⊢
    linarith⟩

/-- **The time-varying FTRL regret equality** [Orabona2019, Lemma 7.1]: holds for every sequence
`x` and comparator `u`. When `x` is an FTRL run and `u ∈ K`, the final difference
`F T (x T) - F T u` is nonpositive. -/
theorem timeVaryingFtrl_regret_eq (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) =
      ψ T u - ψ 0 (x 0) +
        ∑ t ∈ range T, (timeVaryingFtrlObjective ψ ℓ t (x t) -
          timeVaryingFtrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t)) +
        (timeVaryingFtrlObjective ψ ℓ T (x T) - timeVaryingFtrlObjective ψ ℓ T u) := by
  induction T with
  | zero => simp only [range_zero, sum_empty, timeVaryingFtrlObjective_zero]; ring
  | succ T ih =>
    rw [sum_range_succ, ih, sum_range_succ, timeVaryingFtrlObjective_succ ψ ℓ T u]
    ring

/-- **Time-varying FTRL regret equality over `T + 1` rounds without `ψ (T + 1)`** (compare
[Orabona2019, Lemma 7.1]): isolates the final round's stability term
`F T (x T) + ℓ T (x T) - (F T u + ℓ T u)`, so only `ψ 0, …, ψ T` and `x 0, …, x T` appear. -/
theorem timeVaryingFtrl_regret_eq_succ (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E)
    (T : ℕ) :
    ∑ t ∈ range (T + 1), (ℓ t (x t) - ℓ t u) =
      ψ T u - ψ 0 (x 0) +
        ∑ t ∈ range T, (timeVaryingFtrlObjective ψ ℓ t (x t) -
          timeVaryingFtrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t)) +
        (timeVaryingFtrlObjective ψ ℓ T (x T) + ℓ T (x T) -
          (timeVaryingFtrlObjective ψ ℓ T u + ℓ T u)) := by
  rw [sum_range_succ, timeVaryingFtrl_regret_eq ψ ℓ x u T]
  ring

/-- **Time-varying FTRL stability inequality** [Orabona2019, Lemma 7.1]: bounds regret by
`ψ T u - ψ 0 (x 0)` plus the per-round stability terms `ℓ t (x t) - ℓ t (x (t + 1))` minus the
regularizer increments `ψ (t + 1) (x (t + 1)) - ψ t (x (t + 1))`. -/
theorem IsTimeVaryingFTRL.regret_le_add_sum_sub (h : IsTimeVaryingFTRL K ψ ℓ x) {u : E}
    (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ T u - ψ 0 (x 0) +
        ∑ t ∈ range T,
          (ℓ t (x t) - ℓ t (x (t + 1)) - (ψ (t + 1) (x (t + 1)) - ψ t (x (t + 1)))) := by
  rw [timeVaryingFtrl_regret_eq ψ ℓ x u T]
  have hsum : ∑ t ∈ range T, (timeVaryingFtrlObjective ψ ℓ t (x t) -
      timeVaryingFtrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t)) ≤
      ∑ t ∈ range T,
        (ℓ t (x t) - ℓ t (x (t + 1)) - (ψ (t + 1) (x (t + 1)) - ψ t (x (t + 1)))) :=
    sum_le_sum fun t _ => by
      have hmin := h.objective_le t (h.mem (t + 1))
      rw [timeVaryingFtrlObjective_succ]
      linarith
  linarith [h.objective_le T hu]

/-- For nondecreasing regularizers (`ψ t y ≤ ψ (t + 1) y` on `K`), the regularizer increments drop
out of the time-varying FTRL stability bound. -/
theorem IsTimeVaryingFTRL.regret_le_add_sum_sub_of_mono (h : IsTimeVaryingFTRL K ψ ℓ x)
    (hmono : ∀ t, ∀ y ∈ K, ψ t y ≤ ψ (t + 1) y) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ T u - ψ 0 (x 0) + ∑ t ∈ range T, (ℓ t (x t) - ℓ t (x (t + 1))) := by
  refine (h.regret_le_add_sum_sub hu T).trans ?_
  rw [add_le_add_iff_left]
  exact sum_le_sum fun t _ => by linarith [hmono t (x (t + 1)) (h.mem (t + 1))]

/-- **Existence of time-varying FTRL runs**: on a compact nonempty `K`, with regularizers and losses
continuous on `K`, every round's objective has a minimizer on `K`. -/
theorem exists_isTimeVaryingFTRL [TopologicalSpace E] (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ∀ t, ContinuousOn (ψ t) K) (hℓ : ∀ t, ContinuousOn (ℓ t) K) :
    ∃ x, IsTimeVaryingFTRL K ψ ℓ x := by
  choose x hx hxmin using fun t =>
    hK.exists_isMinOn hne ((hψ t).add (continuousOn_finsetSum _ fun s _ => hℓ s))
  exact ⟨x, hx, hxmin⟩

end TimeVarying

section General

variable {E : Type*}

/-- The FTRL objective at round `t`: the regularizer plus the losses of the rounds before `t`. -/
noncomputable def ftrlObjective (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) : ℝ :=
  ψ y + ∑ s ∈ range t, ℓ s y

theorem ftrlObjective_def (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) :
    ftrlObjective ψ ℓ t y = ψ y + ∑ s ∈ range t, ℓ s y := by
  rw [ftrlObjective]

@[simp] theorem ftrlObjective_zero (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (y : E) :
    ftrlObjective ψ ℓ 0 y = ψ y := by
  rw [ftrlObjective_def, range_zero, sum_empty, add_zero]

theorem ftrlObjective_succ (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) :
    ftrlObjective ψ ℓ (t + 1) y = ftrlObjective ψ ℓ t y + ℓ t y := by
  rw [ftrlObjective_def, ftrlObjective_def, sum_range_succ, add_assoc]

@[simp] theorem timeVaryingFtrlObjective_const (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) :
    timeVaryingFtrlObjective (fun _ => ψ) ℓ t = ftrlObjective ψ ℓ t := by
  funext y
  rw [timeVaryingFtrlObjective_def, ftrlObjective_def]

/-- `x` is a run of follow the regularized leader on `K` with regularizer `ψ` and losses `ℓ`
[Orabona2019, Algorithm 7.1]: every `x t` lies in `K` and minimizes `ψ + ∑ s < t, ℓ s` there. -/
structure IsFTRL (K : Set E) (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) : Prop where
  mem : ∀ t, x t ∈ K
  isMinOn : ∀ t, IsMinOn (ftrlObjective ψ ℓ t) K (x t)

variable {K : Set E} {ψ : E → ℝ} {ℓ : ℕ → E → ℝ} {x : ℕ → E}

theorem IsFTRL.objective_le (h : IsFTRL K ψ ℓ x) (t : ℕ) {u : E} (hu : u ∈ K) :
    ftrlObjective ψ ℓ t (x t) ≤ ftrlObjective ψ ℓ t u :=
  h.isMinOn t hu

/-- Constant-regularizer FTRL is the special case of `IsTimeVaryingFTRL` with `fun _ => ψ`. -/
theorem isTimeVaryingFTRL_const_iff {ψ₀ : E → ℝ} :
    IsTimeVaryingFTRL K (fun _ => ψ₀) ℓ x ↔ IsFTRL K ψ₀ ℓ x :=
  ⟨fun h => ⟨h.mem, fun t => timeVaryingFtrlObjective_const ψ₀ ℓ t ▸ h.isMinOn t⟩,
    fun h => ⟨h.mem, fun t => (timeVaryingFtrlObjective_const ψ₀ ℓ t).symm ▸ h.isMinOn t⟩⟩

/-- **The FTRL regret equality** [Orabona2019, Lemma 7.1], for a constant regularizer. It holds
for every sequence `x` and comparator `u`; FTRL makes the last two terms `F T (x T) - F T u`
nonpositive for `u ∈ K`, where `F = ftrlObjective ψ ℓ`. -/
theorem ftrl_regret_eq (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) =
      ψ u - ψ (x 0) +
        ∑ t ∈ range T, (ftrlObjective ψ ℓ t (x t) - ftrlObjective ψ ℓ (t + 1) (x (t + 1)) +
          ℓ t (x t)) +
        (ftrlObjective ψ ℓ T (x T) - ftrlObjective ψ ℓ T u) := by
  simpa only [timeVaryingFtrlObjective_const] using
    timeVaryingFtrl_regret_eq (fun _ => ψ) ℓ x u T

/-- **Be the leader** [Hazan2022, Lemma 5.4]: playing each round's minimizer one round early
does at least as well as every fixed `u ∈ K`, regularizer included. -/
theorem IsFTRL.add_sum_le (h : IsFTRL K ψ ℓ x) {u : E} (hu : u ∈ K) (T : ℕ) :
    ψ (x 0) + ∑ t ∈ range T, ℓ t (x (t + 1)) ≤ ψ u + ∑ t ∈ range T, ℓ t u := by
  induction T generalizing u with
  | zero => simpa using h.objective_le 0 hu
  | succ T ih =>
    have h2 := h.objective_le (T + 1) hu
    simp only [ftrlObjective_def, sum_range_succ] at h2 ⊢
    linarith [ih (h.mem (T + 1))]

/-- **Regret is at most stability** [Hazan2022, Lemma 5.3]: the regret of FTRL against `u ∈ K` is
at most `ψ u - ψ (x 0)` plus the stability terms `ℓ t (x t) - ℓ t (x (t + 1))`. -/
theorem IsFTRL.regret_le_add_sum_sub (h : IsFTRL K ψ ℓ x) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ u - ψ (x 0) + ∑ t ∈ range T, (ℓ t (x t) - ℓ t (x (t + 1))) := by
  rw [sum_sub_distrib, sum_sub_distrib]
  linarith [h.add_sum_le hu T]

/-- **Existence of FTRL runs**: on a compact nonempty `K`, with a regularizer and losses continuous
on `K`, every round's objective has a minimizer on `K`. -/
theorem exists_isFTRL [TopologicalSpace E] (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ContinuousOn ψ K) (hℓ : ∀ t, ContinuousOn (ℓ t) K) : ∃ x, IsFTRL K ψ ℓ x :=
  let ⟨x, hx⟩ := exists_isTimeVaryingFTRL hK hne (fun _ => hψ) hℓ
  ⟨x, isTimeVaryingFTRL_const_iff.mp hx⟩

end General

section LocalNorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → ℝ}
  {x : ℕ → E}

/-- The time-varying FTRL objective inherits `StrongConvexOnWrt` from `ψ t` when the losses are
convex. -/
theorem strongConvexOnWrt_timeVaryingFtrlObjective {N : E → ℝ} {μ : ℝ} {t : ℕ}
    (hψ : StrongConvexOnWrt K N μ (ψ t)) (hℓ : ∀ s < t, ConvexOn ℝ K (ℓ s)) :
    StrongConvexOnWrt K N μ (timeVaryingFtrlObjective ψ ℓ t) := by
  suffices ∀ k ≤ t, StrongConvexOnWrt K N μ (fun y => ψ t y + ∑ s ∈ range k, ℓ s y) from
    this t le_rfl
  intro k hk
  induction k with
  | zero => simpa only [range_zero, sum_empty, add_zero] using hψ
  | succ k ih =>
    have hsum := (ih (Nat.le_of_succ_le hk)).add_convexOn (hℓ k hk)
    refine ⟨hsum.1, fun a ha b hb p q hp hq hpq => ?_⟩
    simpa only [Pi.add_apply, sum_range_succ, add_assoc] using hsum.2 ha hb hp hq hpq

/-- With `μ t`-strongly convex regularizers (`μ t > 0`) with respect to positive-definite local
norms `N t` and convex losses, the time-varying FTRL run is unique. -/
theorem IsTimeVaryingFTRL.unique {x' : ℕ → E} {N : ℕ → E → ℝ} {μ : ℕ → ℝ}
    (h : IsTimeVaryingFTRL K ψ ℓ x) (h' : IsTimeVaryingFTRL K ψ ℓ x')
    (hψ : ∀ t, StrongConvexOnWrt K (N t) (μ t) (ψ t)) (hμ : ∀ t, 0 < μ t)
    (hN : ∀ t v, N t v = 0 → v = 0) (hℓ : ∀ t, ConvexOn ℝ K (ℓ t)) : x = x' :=
  funext fun t =>
    ((strongConvexOnWrt_timeVaryingFtrlObjective (hψ t) fun s _ => hℓ s).strictConvexOn
      (hμ t) (hN t)).eq_of_isMinOn (h.isMinOn t) (h'.isMinOn t) (h.mem t) (h'.mem t)

omit [Module ℝ E] in
/-- **Local-norm stability step for time-varying FTRL** [Orabona2019, Lemma 7.8]: if `ψ t ≤ ψ (t+1)`
on `K`, `F t` satisfies local-norm quadratic growth at `x t` with modulus `μ > 0`, and
`ℓ t (x t) - ℓ t y ≤ L * N (x t - y)` on `K`, then the round-`t` stability term in the regret
equality is at most `L ^ 2 / (2 * μ)`. -/
theorem IsTimeVaryingFTRL.stability_le_of_quad_growth (h : IsTimeVaryingFTRL K ψ ℓ x) {t : ℕ}
    {N : E → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hmono : ∀ y ∈ K, ψ t y ≤ ψ (t + 1) y)
    (hquad : ∀ y ∈ K, timeVaryingFtrlObjective ψ ℓ t (x t) + μ / 2 * N (x t - y) ^ 2 ≤
      timeVaryingFtrlObjective ψ ℓ t y)
    (hL : ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L * N (x t - y)) :
    timeVaryingFtrlObjective ψ ℓ t (x t) -
        timeVaryingFtrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t) ≤
      L ^ 2 / (2 * μ) := by
  have hy := h.mem (t + 1)
  have hst := sub_le_of_quad_growth hμ (hquad _ hy) (hL _ hy)
  rw [timeVaryingFtrlObjective_succ]
  linarith [hmono _ hy]

omit [Module ℝ E] in
/-- **Time-varying FTRL regret under local-norm quadratic growth** [Orabona2019, Lemmas 7.1, 7.8]:
if `ψ t y ≤ ψ (t + 1) y` on `K`, each `F t` satisfies local-norm quadratic growth at `x t` with
modulus `μ t > 0` and local norm `N t`, and `ℓ t (x t) - ℓ t y ≤ L t * N t (x t - y)` for `t < T`,
then against every `u ∈ K`,
`∑ t < T, (ℓ t (x t) - ℓ t u) ≤ ψ T u - ψ 0 (x 0) + ∑ t < T, L t ^ 2 / (2 * μ t)`. -/
theorem IsTimeVaryingFTRL.regret_le_of_localNorm (h : IsTimeVaryingFTRL K ψ ℓ x)
    {N : ℕ → E → ℝ} {μ L : ℕ → ℝ} {T : ℕ}
    (hmono : ∀ t < T, ∀ y ∈ K, ψ t y ≤ ψ (t + 1) y)
    (hμ : ∀ t < T, 0 < μ t)
    (hquad : ∀ t < T, ∀ y ∈ K,
      timeVaryingFtrlObjective ψ ℓ t (x t) + μ t / 2 * N t (x t - y) ^ 2 ≤
        timeVaryingFtrlObjective ψ ℓ t y)
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N t (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ T u - ψ 0 (x 0) + ∑ t ∈ range T, L t ^ 2 / (2 * μ t) := by
  rw [timeVaryingFtrl_regret_eq ψ ℓ x u T]
  have hsum : ∑ t ∈ range T, (timeVaryingFtrlObjective ψ ℓ t (x t) -
      timeVaryingFtrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t)) ≤
      ∑ t ∈ range T, L t ^ 2 / (2 * μ t) :=
    sum_le_sum fun t ht =>
      have hlt := mem_range.mp ht
      h.stability_le_of_quad_growth (hμ t hlt) (hmono t hlt) (hquad t hlt) (hL t hlt)
  linarith [h.objective_le T hu]

omit [Module ℝ E] in
/-- **Time-varying FTRL regret over `T + 1` rounds without `ψ (T + 1)`**: uses the `T`-th
regularizer `ψ T u` rather than `ψ (T + 1) u`, by applying local-norm stability directly to
`F T (x T) + ℓ T (x T) - (F T u + ℓ T u)`. -/
theorem IsTimeVaryingFTRL.regret_le_of_localNorm_succ (h : IsTimeVaryingFTRL K ψ ℓ x)
    {N : ℕ → E → ℝ} {μ L : ℕ → ℝ} {T : ℕ}
    (hmono : ∀ t < T, ∀ y ∈ K, ψ t y ≤ ψ (t + 1) y)
    (hμ : ∀ t ≤ T, 0 < μ t)
    (hquad : ∀ t ≤ T, ∀ y ∈ K,
      timeVaryingFtrlObjective ψ ℓ t (x t) + μ t / 2 * N t (x t - y) ^ 2 ≤
        timeVaryingFtrlObjective ψ ℓ t y)
    (hL : ∀ t ≤ T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N t (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range (T + 1), (ℓ t (x t) - ℓ t u) ≤
      ψ T u - ψ 0 (x 0) + ∑ t ∈ range (T + 1), L t ^ 2 / (2 * μ t) := by
  rw [timeVaryingFtrl_regret_eq_succ ψ ℓ x u T, sum_range_succ]
  have hsum : ∑ t ∈ range T, (timeVaryingFtrlObjective ψ ℓ t (x t) -
      timeVaryingFtrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t)) ≤
      ∑ t ∈ range T, L t ^ 2 / (2 * μ t) :=
    sum_le_sum fun t ht =>
      have hlt := mem_range.mp ht
      h.stability_le_of_quad_growth (hμ t hlt.le) (hmono t hlt) (hquad t hlt.le) (hL t hlt.le)
  have hlast := sub_le_of_quad_growth (hμ T le_rfl) (hquad T le_rfl u hu) (hL T le_rfl u hu)
  linarith

/-- **Time-varying FTRL regret with local-norm strongly convex regularizers** [Orabona2019,
Lemmas 7.1 and 7.8]. -/
theorem IsTimeVaryingFTRL.regret_le_of_strongConvexOnWrt (h : IsTimeVaryingFTRL K ψ ℓ x)
    {N : ℕ → E → ℝ} {μ L : ℕ → ℝ} {T : ℕ}
    (hmono : ∀ t < T, ∀ y ∈ K, ψ t y ≤ ψ (t + 1) y)
    (hψ : ∀ t < T, StrongConvexOnWrt K (N t) (μ t) (ψ t)) (hμ : ∀ t < T, 0 < μ t)
    (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N t (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ T u - ψ 0 (x 0) + ∑ t ∈ range T, L t ^ 2 / (2 * μ t) :=
  h.regret_le_of_localNorm hmono hμ
    (fun t ht _ hy =>
      (strongConvexOnWrt_timeVaryingFtrlObjective (hψ t ht)
        fun s hs => hℓ s (lt_trans hs ht)).add_le_of_isMinOn (h.mem t) (h.isMinOn t) hy)
    hL hu

/-- **Time-varying FTRL regret over `T + 1` rounds with local-norm strongly convex regularizers**,
using `ψ T u` rather than `ψ (T + 1) u`. -/
theorem IsTimeVaryingFTRL.regret_le_of_strongConvexOnWrt_succ (h : IsTimeVaryingFTRL K ψ ℓ x)
    {N : ℕ → E → ℝ} {μ L : ℕ → ℝ} {T : ℕ}
    (hmono : ∀ t < T, ∀ y ∈ K, ψ t y ≤ ψ (t + 1) y)
    (hψ : ∀ t ≤ T, StrongConvexOnWrt K (N t) (μ t) (ψ t)) (hμ : ∀ t ≤ T, 0 < μ t)
    (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t ≤ T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N t (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range (T + 1), (ℓ t (x t) - ℓ t u) ≤
      ψ T u - ψ 0 (x 0) + ∑ t ∈ range (T + 1), L t ^ 2 / (2 * μ t) :=
  h.regret_le_of_localNorm_succ hmono hμ
    (fun t ht _ hy =>
      (strongConvexOnWrt_timeVaryingFtrlObjective (hψ t ht)
        fun s hs => hℓ s (lt_of_lt_of_le hs ht)).add_le_of_isMinOn (h.mem t) (h.isMinOn t) hy)
    hL hu

/-- **Time-varying learning rate** [Orabona2019, Corollary 7.9]: FTRL with regularizers
`ψ t y = R y / η t`, for a `σ`-strongly convex `R` (with respect to `N`, not required to be
nonnegative) and positive nonincreasing learning rates `η`, has regret over `T + 1` rounds at most
`(R u - R (x 0)) / η T + ∑ t ≤ T, η t * L t ^ 2 / (2 * σ)` against every `u ∈ K`. -/
theorem IsTimeVaryingFTRL.regret_le_div {R N : E → ℝ} {η L : ℕ → ℝ} {σ : ℝ} {T : ℕ}
    (h : IsTimeVaryingFTRL K (fun t y => R y / η t) ℓ x)
    (hR : StrongConvexOnWrt K N σ R) (hσ : 0 < σ)
    (hη : ∀ t, 0 < η t) (hanti : Antitone η) (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t ≤ T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range (T + 1), (ℓ t (x t) - ℓ t u) ≤
      (R u - R (x 0)) / η T + ∑ t ∈ range (T + 1), η t * L t ^ 2 / (2 * σ) := by
  have hshift : IsTimeVaryingFTRL K (fun t y => (R y - R (x 0)) / η t) ℓ x := by
    convert h.add_const (fun t => -(R (x 0) / η t)) using 1
    funext t y
    ring
  have hR0 : ∀ y ∈ K, 0 ≤ R y - R (x 0) := fun y hy => by
    have h0 := h.objective_le 0 hy
    simp only [timeVaryingFtrlObjective_zero] at h0
    rw [div_le_div_iff_of_pos_right (hη 0)] at h0
    linarith
  have hmono : ∀ t < T, ∀ y ∈ K,
      (R y - R (x 0)) / η t ≤ (R y - R (x 0)) / η (t + 1) := fun t _ y hy =>
    div_le_div_of_nonneg_left (hR0 y hy) (hη (t + 1)) (hanti (Nat.le_succ t))
  have hψ : ∀ t ≤ T, StrongConvexOnWrt K N ((η t)⁻¹ * σ) (fun y => (R y - R (x 0)) / η t) :=
    fun t _ => by
      have hsub : StrongConvexOnWrt K N σ (fun y => R y + (-R (x 0))) := hR.add_const (-R (x 0))
      have hsc := hsub.smul (inv_nonneg.mpr (hη t).le)
      convert hsc using 1
      funext y
      ring
  have hb := hshift.regret_le_of_strongConvexOnWrt_succ hmono hψ
    (fun t _ => mul_pos (inv_pos.mpr (hη t)) hσ) hℓ hL hu
  simp only [sub_self, zero_div, sub_zero] at hb
  exact hb.trans_eq (congrArg _ (sum_congr rfl fun t _ => by
    have hηt := (hη t).ne'
    field_simp))

/-- **Anytime `O(√T)` regret for time-varying FTRL** [Orabona2019, Corollary 7.9]: with
`η t = c / √(t + 1)` (`c > 0`), a `σ`-strongly convex `R` (w.r.t. `N`) with oscillation at most
`D ^ 2` on `K`, convex losses and `ℓ t (x t) - ℓ t y ≤ L * N (x t - y)`, the regret over any
horizon `T : ℕ` against every `u ∈ K` is at most `(D ^ 2 / c + c * L ^ 2 / σ) * √T`. -/
theorem IsTimeVaryingFTRL.regret_le_sqrt_anytime {R N : E → ℝ} {σ c D L : ℝ} {T : ℕ}
    (hσ : 0 < σ) (hc : 0 < c)
    (h : IsTimeVaryingFTRL K (fun t y => R y / (c / √((t : ℝ) + 1))) ℓ x)
    (hR : StrongConvexOnWrt K N σ R) (hRD : ∀ y ∈ K, ∀ z ∈ K, R y - R z ≤ D ^ 2)
    (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L * N (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤ (D ^ 2 / c + c * L ^ 2 / σ) * √(T : ℝ) := by
  cases T with
  | zero => simp
  | succ m =>
    set η : ℕ → ℝ := fun t => c / √((t : ℝ) + 1) with hηdef
    have hη : ∀ t, 0 < η t := fun t => div_pos hc (sqrt_pos.mpr (by positivity))
    have hanti : Antitone η := fun a b hab => by simp only [hηdef]; gcongr
    have hb := h.regret_le_div hR hσ hη hanti (fun t ht => hℓ t (Nat.lt_succ_of_lt ht))
      (L := fun _ => L) (fun t ht => hL t (Nat.lt_succ_iff.mpr ht)) hu
    change ∑ t ∈ range (m + 1), (ℓ t (x t) - ℓ t u) ≤
      (R u - R (x 0)) / η m + ∑ t ∈ range (m + 1), η t * L ^ 2 / (2 * σ) at hb
    have h1 : (R u - R (x 0)) / η m ≤ D ^ 2 / c * √((m : ℝ) + 1) := by
      have hD2 := hRD u hu (x 0) (h.mem 0)
      have hsq : 0 < √((m : ℝ) + 1) := sqrt_pos.mpr (by positivity)
      calc (R u - R (x 0)) / η m ≤ D ^ 2 / η m :=
            div_le_div_of_nonneg_right hD2 (hη m).le
        _ = D ^ 2 / c * √((m : ℝ) + 1) := by simp only [hηdef]; field_simp
    have h2 : ∑ t ∈ range (m + 1), η t * L ^ 2 / (2 * σ) ≤
        c * L ^ 2 / σ * √((m : ℝ) + 1) := by
      have hrew : ∑ t ∈ range (m + 1), η t * L ^ 2 / (2 * σ) =
          c * L ^ 2 / (2 * σ) * ∑ t ∈ range (m + 1), 1 / √((t : ℝ) + 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun t _ => by simp only [hηdef]; ring
      rw [hrew]
      have hsum := (sum_range_one_div_sqrt_succ_le m).trans (by linarith :
        2 * √((m : ℝ) + 1) - 1 ≤ 2 * √((m : ℝ) + 1))
      calc c * L ^ 2 / (2 * σ) * ∑ t ∈ range (m + 1), 1 / √((t : ℝ) + 1)
          ≤ c * L ^ 2 / (2 * σ) * (2 * √((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = c * L ^ 2 / σ * √((m : ℝ) + 1) := by ring
    cast_linarith

/-- **Optimally tuned anytime `O(√T)` regret for time-varying FTRL**: choosing
`η t = (D * √σ / L) / √(t + 1)` gives regret at most `2 * D * L * √(T / σ)` for every horizon
`T : ℕ` against every `u ∈ K`. -/
theorem IsTimeVaryingFTRL.regret_le_sqrt_anytime_optimal {R N : E → ℝ} {σ D L : ℝ} {T : ℕ}
    (hσ : 0 < σ) (hD : 0 < D) (hL0 : 0 < L)
    (h : IsTimeVaryingFTRL K (fun t y => R y / ((D * √σ / L) / √((t : ℝ) + 1))) ℓ x)
    (hR : StrongConvexOnWrt K N σ R) (hRD : ∀ y ∈ K, ∀ z ∈ K, R y - R z ≤ D ^ 2)
    (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L * N (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤ 2 * D * L * √(T / σ) := by
  have hc : 0 < D * √σ / L := by positivity
  refine (h.regret_le_sqrt_anytime hσ hc hR hRD hℓ hL hu).trans_eq ?_
  have hsσ : 0 < √σ := sqrt_pos.mpr hσ
  rw [sqrt_div (Nat.cast_nonneg T)]
  field_simp
  rw [sq_sqrt hσ.le]
  ring

/-- **Constant-regularizer FTRL regret with respect to an arbitrary `N : E → ℝ`**
([Orabona2019, Lemmas 7.1 and 7.8]): covers `ℓ¹`, `ℓ²` or any non-ambient norm. -/
theorem IsFTRL.regret_le_wrt {ψ₀ N : E → ℝ} {μ : ℝ} {L : ℕ → ℝ} {T : ℕ}
    (h : IsFTRL K ψ₀ ℓ x) (hψ : StrongConvexOnWrt K N μ ψ₀) (hμ : 0 < μ)
    (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ₀ u - ψ₀ (x 0) + ∑ t ∈ range T, L t ^ 2 / (2 * μ) :=
  (isTimeVaryingFTRL_const_iff.mpr h).regret_le_of_strongConvexOnWrt
    (fun _ _ _ _ => le_rfl) (fun _ _ => hψ) (fun _ _ => hμ) hℓ hL hu

/-- **Constant learning rate with respect to `N : E → ℝ`**: FTRL with regularizer `R / η` for a
`σ`-strongly convex `R` (w.r.t. `N`) and `σ, η > 0` has regret at most
`(R u - R (x 0)) / η + η / (2 * σ) * ∑ t < T, L t ^ 2` against every `u ∈ K`. -/
theorem IsFTRL.regret_le_div_wrt {R N : E → ℝ} {η σ : ℝ} {L : ℕ → ℝ} {T : ℕ}
    (h : IsFTRL K (fun y => R y / η) ℓ x)
    (hR : StrongConvexOnWrt K N σ R) (hσ : 0 < σ) (hη : 0 < η)
    (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * N (x t - y))
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      (R u - R (x 0)) / η + η / (2 * σ) * ∑ t ∈ range T, L t ^ 2 := by
  have hscale : StrongConvexOnWrt K N (η⁻¹ * σ) fun y => R y / η := by
    simpa only [div_eq_inv_mul] using hR.smul (inv_nonneg.mpr hη.le)
  rw [sub_div, mul_sum]
  exact (h.regret_le_wrt hscale (mul_pos (inv_pos.mpr hη) hσ) hℓ hL hu).trans_eq
    (congrArg _ (sum_congr rfl fun _ _ => by field_simp))

/-- **Tuned learning rate with respect to `N : E → ℝ`**: if `R` is `σ`-strongly convex (w.r.t. `N`)
with `R y - R z ≤ D ^ 2` on `K`, the losses are convex and `ℓ t (x t) - ℓ t y ≤ L * N (x t - y)`
for `t < T`, then FTRL with regularizer `R / (D / L * √(2 * σ / T))` has regret at most
`D * L * √(2 * T / σ)` over `T ≥ 1` rounds against every `u ∈ K`. -/
theorem IsFTRL.regret_le_sqrt_wrt {R N : E → ℝ} {σ D L : ℝ} {T : ℕ} (hσ : 0 < σ) (hD : 0 < D)
    (hL0 : 0 < L) (hT : 0 < T)
    (h : IsFTRL K (fun y => R y / (D / L * √(2 * σ / T))) ℓ x) (hR : StrongConvexOnWrt K N σ R)
    (hRD : ∀ y ∈ K, ∀ z ∈ K, R y - R z ≤ D ^ 2) (hℓ : ∀ t < T, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t < T, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L * N (x t - y)) {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤ D * L * √(2 * T / σ) := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set s := √(2 * σ / T) with hs
  have hs0 : 0 < s := sqrt_pos.mpr (by positivity)
  have hss : s * s = 2 * σ / T := mul_self_sqrt (by positivity)
  have hη : 0 < D / L * s := by positivity
  have hb := h.regret_le_div_wrt hR hσ hη hℓ (L := fun _ => L) hL hu
  have hD2 := hRD u hu (x 0) (h.mem 0)
  simp only [sum_const, card_range, nsmul_eq_mul] at hb
  have hsq : √(2 * T / σ) = 2 / s := by
    rw [eq_div_iff hs0.ne', hs, ← sqrt_mul (by positivity)]
    have : 2 * (T : ℝ) / σ * (2 * σ / T) = 2 ^ 2 := by field_simp
    rw [this, sqrt_sq (by norm_num)]
  have e1 : (R u - R (x 0)) / (D / L * s) ≤ D * L / s := by
    rw [div_le_div_iff₀ hη hs0]
    calc (R u - R (x 0)) * s ≤ D ^ 2 * s := mul_le_mul_of_nonneg_right hD2 hs0.le
      _ = D * L * (D / L * s) := by field_simp
  have e2 : D / L * s / (2 * σ) * (T * L ^ 2) = D * L / s := by
    rw [eq_div_iff hs0.ne']
    calc D / L * s / (2 * σ) * (T * L ^ 2) * s = D * L * T * (s * s) / (2 * σ) := by
          field_simp
      _ = D * L := by
          rw [hss]
          field_simp
  rw [hsq, show D * L * (2 / s) = D * L / s + D * L / s by ring]
  linarith

end LocalNorm

section StronglyConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {ψ : E → ℝ}
  {ℓ : ℕ → E → ℝ} {x : ℕ → E} {μ : ℝ}

/-- The FTRL objective inherits the strong convexity of the regularizer. -/
theorem strongConvexOn_ftrlObjective (hψ : StrongConvexOn K μ ψ)
    (hℓ : ∀ t, ConvexOn ℝ K (ℓ t)) (t : ℕ) : StrongConvexOn K μ (ftrlObjective ψ ℓ t) := by
  rw [strongConvexOn_iff_wrt_norm, ← timeVaryingFtrlObjective_const]
  exact strongConvexOnWrt_timeVaryingFtrlObjective (ψ := fun _ => ψ)
    (strongConvexOn_iff_wrt_norm.mp hψ) (fun s _ => hℓ s)

/-- With a `μ`-strongly convex regularizer (`μ > 0`) and convex losses, the FTRL run is unique. -/
theorem IsFTRL.unique {x' : ℕ → E} (h : IsFTRL K ψ ℓ x) (h' : IsFTRL K ψ ℓ x')
    (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ) (hℓ : ∀ t, ConvexOn ℝ K (ℓ t)) : x = x' :=
  (isTimeVaryingFTRL_const_iff.mpr h).unique (isTimeVaryingFTRL_const_iff.mpr h')
    (fun _ => strongConvexOn_iff_wrt_norm.mp hψ) (fun _ => hμ) (fun _ _ => norm_eq_zero.mp) hℓ

/-- **Stability of FTRL** (compare [Orabona2019, Lemma 7.8]): with a `μ`-strongly convex
regularizer and convex losses, if `ℓ t (x t) - ℓ t y ≤ L * ‖x t - y‖` for `y ∈ K`, then the
stability term of round `t` in the regret equality is at most `L ^ 2 / (2 μ)`. -/
theorem IsFTRL.stability_le (h : IsFTRL K ψ ℓ x) (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hℓ : ∀ t, ConvexOn ℝ K (ℓ t)) {t : ℕ} {L : ℝ}
    (hL : ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L * ‖x t - y‖) :
    ftrlObjective ψ ℓ t (x t) - ftrlObjective ψ ℓ (t + 1) (x (t + 1)) + ℓ t (x t) ≤
      L ^ 2 / (2 * μ) := by
  rw [ftrlObjective_succ]
  linarith [(strongConvexOn_ftrlObjective hψ hℓ t).sub_le_of_isMinOn hμ (h.mem t) (h.isMinOn t)
    (h.mem (t + 1)) (ℓ := ℓ t) (hL _ (h.mem (t + 1)))]

/-- **Regret of FTRL with a strongly convex regularizer** ([Orabona2019, Lemmas 7.1 and 7.8];
compare [Hazan2022, Theorem 5.2]). If `ψ` is `μ`-strongly convex on `K` with `μ > 0`, the losses
are convex on `K` and `ℓ t (x t) - ℓ t y ≤ L t * ‖x t - y‖` for `y ∈ K` (for instance, `ℓ t` is
`L t`-Lipschitz on `K`), then the regret against every `u ∈ K` is at most
`ψ u - ψ (x 0) + ∑ t < T, L t ^ 2 / (2 μ)`. -/
theorem IsFTRL.regret_le (h : IsFTRL K ψ ℓ x) (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hℓ : ∀ t, ConvexOn ℝ K (ℓ t)) {L : ℕ → ℝ}
    (hL : ∀ t, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * ‖x t - y‖) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      ψ u - ψ (x 0) + ∑ t ∈ range T, L t ^ 2 / (2 * μ) :=
  h.regret_le_wrt (strongConvexOn_iff_wrt_norm.mp hψ) hμ (fun t _ => hℓ t) (fun t _ => hL t) hu

/-- **Constant learning rate** ([Orabona2019, Corollary 7.9] with `η_t = η`): FTRL with the
regularizer `R / η`, for a `σ`-strongly convex `R` with `σ, η > 0`, has regret at most
`(R u - R (x 0)) / η + η / (2 σ) ∑ t < T, L t ^ 2` against every `u ∈ K`. Since `x 0` minimizes
`R` on `K`, `R u - R (x 0) = R u - min_K R`. -/
theorem IsFTRL.regret_le_div {R : E → ℝ} {η σ : ℝ} (h : IsFTRL K (fun y => R y / η) ℓ x)
    (hR : StrongConvexOn K σ R) (hσ : 0 < σ) (hη : 0 < η) (hℓ : ∀ t, ConvexOn ℝ K (ℓ t))
    {L : ℕ → ℝ} (hL : ∀ t, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * ‖x t - y‖) {u : E} (hu : u ∈ K)
    (T : ℕ) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤
      (R u - R (x 0)) / η + η / (2 * σ) * ∑ t ∈ range T, L t ^ 2 :=
  h.regret_le_div_wrt (strongConvexOn_iff_wrt_norm.mp hR) hσ hη (fun t _ => hℓ t)
    (fun t _ => hL t) hu

/-- **Tuned learning rate.** If `R` is `σ`-strongly convex on `K` with `R y - R z ≤ D ^ 2` for
`y z ∈ K`, the losses are convex and `ℓ t (x t) - ℓ t y ≤ L * ‖x t - y‖` on `K`, then FTRL with
regularizer `R / η` for `η = D / L * √(2 σ / T)` has regret at most `D L √(2 T / σ)` over
`T ≥ 1` rounds against every `u ∈ K`. -/
theorem IsFTRL.regret_le_sqrt {R : E → ℝ} {σ D L : ℝ} {T : ℕ} (hσ : 0 < σ) (hD : 0 < D)
    (hL0 : 0 < L) (hT : 0 < T)
    (h : IsFTRL K (fun y => R y / (D / L * √(2 * σ / T))) ℓ x) (hR : StrongConvexOn K σ R)
    (hRD : ∀ y ∈ K, ∀ z ∈ K, R y - R z ≤ D ^ 2) (hℓ : ∀ t, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L * ‖x t - y‖) {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (ℓ t (x t) - ℓ t u) ≤ D * L * √(2 * T / σ) :=
  h.regret_le_sqrt_wrt hσ hD hL0 hT (strongConvexOn_iff_wrt_norm.mp hR) hRD (fun t _ => hℓ t)
    (fun t _ => hL t) hu

/-- **FTRL with linearized losses** [Orabona2019, §7.3]: run FTRL on the linear losses given by
subgradients `g t` of convex losses `f t` at the played points, i.e.
`f t (x t) + g t (y - x t) ≤ f t y` for `y ∈ K`. With a `μ`-strongly convex regularizer, the
regret on the losses `f t` against every `u ∈ K` is at most
`ψ u - ψ (x 0) + ∑ t < T, ‖g t‖ ^ 2 / (2 μ)`, with the operator norm (dual norm) `‖g t‖`. The
`g t` may depend on `x t`, so this covers gradients revealed at the played points. -/
theorem IsFTRL.regret_le_of_subgradient {f : ℕ → E → ℝ} {g : ℕ → E →L[ℝ] ℝ}
    (h : IsFTRL K ψ (fun t y => g t y) x) (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hsub : ∀ t, ∀ y ∈ K, f t (x t) + g t (y - x t) ≤ f t y) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ ψ u - ψ (x 0) + ∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * μ) := by
  refine (sum_le_sum fun t _ => ?_).trans
    (h.regret_le hψ hμ (fun t => (g t).toLinearMap.convexOn hψ.1) (L := fun t => ‖g t‖)
      (fun t y _ => (le_norm_self _).trans (map_sub (g t) _ _ ▸ (g t).le_opNorm _)) hu T)
  have := hsub t u hu
  rw [map_sub] at this; linarith

/-- FTRL with linearized losses for convex losses `f t` differentiable within `K` at the played
points, with derivatives `f' t` (`IsFTRL.regret_le_of_subgradient` with `g t = f' t`). -/
theorem IsFTRL.regret_le_of_hasFDerivWithinAt {f : ℕ → E → ℝ} {f' : ℕ → E →L[ℝ] ℝ}
    (h : IsFTRL K ψ (fun t y => f' t y) x) (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hf : ∀ t, ConvexOn ℝ K (f t)) (hd : ∀ t, HasFDerivWithinAt (f t) (f' t) K (x t))
    {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      ψ u - ψ (x 0) + ∑ t ∈ range T, ‖f' t‖ ^ 2 / (2 * μ) :=
  h.regret_le_of_subgradient hψ hμ
    (fun t _ hy =>
      Cslib.ForMathlib.ConvexOn.add_le_of_hasFDerivWithinAt (hf t) (h.mem t) hy (hd t)) hu T

end StronglyConvex

end Cslib.MachineLearning.OnlineLearning.OCO
