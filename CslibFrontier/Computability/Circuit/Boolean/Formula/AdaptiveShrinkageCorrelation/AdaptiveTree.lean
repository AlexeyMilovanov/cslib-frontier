/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.SiblingClean
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive heavy-variable restriction tree and finite-tree supermartingales

This module formalizes the finite adaptive heavy-variable restriction process and its two
elementary supermartingales used in the Komargodski–Raz correlation bound [KomargodskiRaz2013],
entirely via finite tree induction without `MeasureTheory` or Azuma–Hoeffding filtrations:

1. **Adaptive restriction expectation (`adaptiveExpect`) and exact uniformity
   (`adaptiveExpect_finishUniform`):** starting from all `m` coordinates live, the tree repeatedly
   sibling-cleans the formula, restricts an `M`-heavy live variable (`L ≤ M * occ v`) with a fair
   coin when `2 ≤ L`, and otherwise picks a uniformly random live variable and bit, stopping once
   `live.card ≤ 2 * K_live`. Finishing the remaining live coordinates uniformly reproduces the exact
   uniform average on `BitString m`.
2. **State invariant (`AdaptiveStateInv`):** tracks dead-variable elimination, cylinder semantic
   agreement with `F₀`, exponential shrinkage under heavy steps, the `⌈M * log L₀⌉₊` heavy-step
   cap, and `2 * K_live ≤ live.card`.
3. **Shrinkage supermartingale (`shrinkPot`, `adaptiveExpect_shrinkPot_le`):**
   `L_t ^ (ε₀ * M) * (n_t + 1) ^ (-γ)` with `γ = (3 / 2) * (1 - ε₀) * (ε₀ * M)` is a
   supermartingale along the adaptive tree.
4. **Block-survival convexity supermartingale (`blockPot`, `adaptiveExpect_blockPot_le`):**
   `2 ^ (H_max - H_t) * (1 - K_live / n_t) ^ (live_t ∩ B).card` is a supermartingale for every
   target coordinate block `B`.

## Main definitions

* `Cslib.Circuits.Boolean.AdaptiveShrinkage.adaptiveExpect`: finite-tree expectation under the
  adaptive heavy-variable restriction process.
* `Cslib.Circuits.Boolean.AdaptiveShrinkage.AdaptiveStateInv`: `Prop`-valued record of invariants
  maintained along every path of the adaptive restriction tree.
* `Cslib.Circuits.Boolean.AdaptiveShrinkage.finishUniform`: uniform average of a function over
  completions of a partial assignment on `live`.
* `Cslib.Circuits.Boolean.AdaptiveShrinkage.shrinkPot`: shrinkage supermartingale potential.
* `Cslib.Circuits.Boolean.AdaptiveShrinkage.blockPot`: block-survival convexity supermartingale
  potential.

## Main results

* `Cslib.Circuits.Boolean.AdaptiveShrinkage.adaptiveExpect_finishUniform`: exact uniformity of
  the adaptive restriction tree followed by uniform completion.
* `Cslib.Circuits.Boolean.AdaptiveShrinkage.adaptiveExpect_shrinkPot_le`: shrinkage
  supermartingale inequality.
* `Cslib.Circuits.Boolean.AdaptiveShrinkage.adaptiveExpect_blockPot_le`: block-survival
  supermartingale inequality.

## Implementation notes

* `AdaptiveStateInv` is a `Prop`-valued `structure` with named fields rather than a nested
  conjunction so transition lemmas and downstream correlation proofs access invariants by field
  name (`hinv.occ_eq_zero`, `hinv.eval_eq`, `hinv.heavySteps_le`, `hinv.two_mul_le_card`).
* `adaptiveExpect`, `finishUniform`, `shrinkPot`, and `blockPot` are marked `@[expose]` where
  needed so `FiniteBound` can unfold their defining expressions under Lean's `module` system while
  keeping the elementary analytical step lemmas strictly private to this file.

## References

* [KomargodskiRaz2013]
* [Subbotovskaya1961]
-/

public section

namespace Cslib.Circuits.Boolean.AdaptiveShrinkage

open Cslib.BitString Finset Function
open Cslib.Circuits.Formula.Hastad

variable {m : ℕ}

/-! ### Elementary supermartingale step inequalities -/

/-- Truncated Subbotovskaya MGF inequality: for `0 ≤ ε₀`, `0 ≤ Y ≤ 1`, and `M * Y ≤ 2`,
`(1 - Y) ^ (ε₀ * M) ≤ 1 - (1 - ε₀) * (ε₀ * M) * Y`. -/
private theorem rpow_one_sub_le_linear {M : ℕ} {ε₀ Y : ℝ}
    (hε₀0 : 0 ≤ ε₀) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (hMY : (M : ℝ) * Y ≤ 2) :
    (1 - Y) ^ (ε₀ * (M : ℝ)) ≤ 1 - (1 - ε₀) * (ε₀ * (M : ℝ)) * Y := by
  have h1 : 1 - Y ≤ Real.exp (-Y) := by linarith [Real.add_one_le_exp (-Y)]
  have hlam : 0 ≤ ε₀ * (M : ℝ) := by positivity
  have h2 : (1 - Y) ^ (ε₀ * (M : ℝ)) ≤ Real.exp (-(ε₀ * (M : ℝ) * Y)) := by
    calc (1 - Y) ^ (ε₀ * (M : ℝ))
        ≤ (Real.exp (-Y)) ^ (ε₀ * (M : ℝ)) := Real.rpow_le_rpow (by linarith) h1 hlam
      _ = Real.exp (-Y * (ε₀ * (M : ℝ))) := (Real.exp_mul (-Y) _).symm
      _ = Real.exp (-(ε₀ * (M : ℝ) * Y)) := by ring_nf
  have h3 := Real.exp_neg_le_one_sub_add_sq_div_two (x := ε₀ * (M : ℝ) * Y) (by positivity)
  have hsq : (ε₀ * (M : ℝ) * Y) ^ 2 / 2 ≤ ε₀ * (ε₀ * (M : ℝ) * Y) := by
    calc (ε₀ * (M : ℝ) * Y) ^ 2 / 2
        = (ε₀ * (ε₀ * (M : ℝ) * Y)) * ((M : ℝ) * Y / 2) := by ring
      _ ≤ (ε₀ * (ε₀ * (M : ℝ) * Y)) * 1 := by
          gcongr
          linarith
      _ = ε₀ * (ε₀ * (M : ℝ) * Y) := mul_one _
  linarith

/-- Deterministic drift comparison `exp (-γ / n) * n ^ (-γ) ≤ (n + 1) ^ (-γ)` for `n ≥ 1` and
`γ ≥ 0`. -/
private theorem exp_neg_div_mul_rpow_le {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.exp (-γ / (n : ℝ)) * (n : ℝ) ^ (-γ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-γ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    have hEq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 := by
      push_cast
      field_simp
      ring
    rw [hEq]
    exact Real.add_one_le_exp _
  real_log [hstep]

/-- Bernoulli tangent inequality: `u ^ (A - 1) * (u + A * δ) ≤ (u + δ) ^ A` for `u, δ ≥ 0` and
`A ≥ 1`. -/
private theorem pow_mul_add_mul_le_add_pow {u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 ≤ δ) :
    ∀ {A : ℕ}, 1 ≤ A → u ^ (A - 1) * (u + (A : ℝ) * δ) ≤ (u + δ) ^ A
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_mul_add_mul_le_add_pow hu hδ (A := k + 1) (by omega)
    have hrem : 0 ≤ ((k : ℝ) + 1) * u ^ k * δ ^ 2 := by positivity
    have hdiff : (u + δ) * (u ^ k * (u + ((k + 1 : ℕ) : ℝ) * δ)) -
        u ^ (k + 1) * (u + ((k + 2 : ℕ) : ℝ) * δ) = ((k : ℝ) + 1) * u ^ k * δ ^ 2 := by
      push_cast
      ring
    calc u ^ (k + 1) * (u + ((k + 2 : ℕ) : ℝ) * δ)
        ≤ (u + δ) * (u ^ k * (u + ((k + 1 : ℕ) : ℝ) * δ)) := by linarith
      _ ≤ (u + δ) * (u + δ) ^ (k + 1) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (u + δ) ^ (k + 2) := by ring

/-- Exact one-step convexity supermartingale inequality for block survival on a non-heavy step. -/
private theorem block_convexity_step {n K A : ℕ} (hnK : 2 * K < n) (hAn : A ≤ n) :
    ((A : ℝ) / (n : ℝ)) * (1 - (K : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (A - 1) +
      (1 - (A : ℝ) / (n : ℝ)) * (1 - (K : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ A ≤
      (1 - (K : ℝ) / (n : ℝ)) ^ A := by
  by_cases hA : A = 0
  · subst hA
    simp
  by_cases hK : K = 0
  · subst hK
    simp
  have hA1 : 1 ≤ A := Nat.pos_of_ne_zero hA
  have hn1 : 1 ≤ n - 1 := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  set u : ℝ := 1 - (K : ℝ) / ((n - 1 : ℕ) : ℝ)
  set δ : ℝ := (K : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))
  have hu : 0 ≤ u := by
    rw [sub_nonneg, div_le_one hnm1]
    exact_mod_cast (show K ≤ n - 1 by omega)
  have hδ : 0 ≤ δ := by positivity
  have hud : u + δ = 1 - (K : ℝ) / (n : ℝ) := by
    simp only [u, δ, hnm1_eq]
    have hnm1' : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hlhs : ((A : ℝ) / (n : ℝ)) * u ^ (A - 1) + (1 - (A : ℝ) / (n : ℝ)) * u ^ A =
      u ^ (A - 1) * (u + (A : ℝ) * δ) := by
    have hpow : u ^ A = u ^ (A - 1) * u := by
      conv_lhs => rw [← Nat.sub_add_cancel hA1, pow_succ]
    rw [hpow]
    simp only [u, δ]
    have hn_ne : (n : ℝ) ≠ 0 := hn0.ne'
    have hnm1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := hnm1.ne'
    field_simp
    ring
  rw [hlhs, ← hud]
  exact pow_mul_add_mul_le_add_pow hu hδ hA1

/-! ### Finite adaptive heavy-variable restriction tree and state invariant -/

/-- Expectation of a terminal payoff `Φ F_T live_T y_T H_T` under the finite adaptive
heavy-variable restriction tree stopping once `live.card ≤ 2 * K_live`. -/
@[expose] noncomputable def adaptiveExpect (M K_live : ℕ)
    (Φ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) : ℝ :=
  let F' := F.siblingClean
  if live.card ≤ 2 * K_live then
    Φ F' live y H
  else if hheavy : 2 ≤ F'.leafSize ∧ ∃ v ∈ live, F'.leafSize ≤ M * F'.occ v then
    (1 / 2 : ℝ) *
      (adaptiveExpect M K_live Φ (F'.restrictSimplify (Classical.choose hheavy.2) false)
          (live.erase (Classical.choose hheavy.2))
          (Function.update y (Classical.choose hheavy.2) false) (H + 1) +
        adaptiveExpect M K_live Φ (F'.restrictSimplify (Classical.choose hheavy.2) true)
          (live.erase (Classical.choose hheavy.2))
          (Function.update y (Classical.choose hheavy.2) true) (H + 1))
  else
    (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
      (adaptiveExpect M K_live Φ (F'.restrictSimplify v.val false) (live.erase v.val)
          (Function.update y v.val false) H +
        adaptiveExpect M K_live Φ (F'.restrictSimplify v.val true) (live.erase v.val)
          (Function.update y v.val true) H)
termination_by live.card
decreasing_by
  all_goals
    first
    | exact Finset.card_erase_lt_of_mem v.property
    | exact Finset.card_erase_lt_of_mem (Classical.choose_spec hheavy.2).1

private theorem leafSize_restrictSimplify_le_of_heavy {M : ℕ} (hM : 1 ≤ M)
    {F : DMFormula m} {v : Fin m} (hheavy : F.leafSize ≤ M * F.occ v) (b : Bool) :
    ((F.restrictSimplify v b).leafSize : ℝ) ≤ (1 - 1 / (M : ℝ)) * (F.leafSize : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have h1 : ((F.restrictSimplify v b).leafSize : ℝ) + (F.occ v : ℝ) ≤ (F.leafSize : ℝ) := by
    exact_mod_cast DMFormula.leafSize_restrictSimplify_add_occ_le F v b
  have h2 : (F.leafSize : ℝ) / (M : ℝ) ≤ (F.occ v : ℝ) :=
    (div_le_iff₀' hMpos).mpr (by exact_mod_cast hheavy)
  have h3 : (1 - 1 / (M : ℝ)) * (F.leafSize : ℝ) =
      (F.leafSize : ℝ) - (F.leafSize : ℝ) / (M : ℝ) := by ring
  linarith

/-- State invariant maintained along every path of the adaptive heavy-variable restriction tree. -/
structure AdaptiveStateInv (L₀ M K_live : ℕ) (F₀ : DMFormula m)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) : Prop where
  /-- Variables outside `live` no longer occur in `F`. -/
  occ_eq_zero : ∀ v, v ∉ live → F.occ v = 0
  /-- On inputs agreeing with `y` outside `live`, `F` agrees with `F₀`. -/
  eval_eq : ∀ z : BitString m, (∀ i, i ∉ live → z i = y i) → F.eval z = F₀.eval z
  /-- Heavy-variable steps shrink `F.leafSize` exponentially in `H / M`. -/
  leafSize_mul_exp_le : (F.leafSize : ℝ) * Real.exp ((H : ℝ) / (M : ℝ)) ≤ L₀
  /-- The count of heavy steps never exceeds `⌈M * log L₀⌉₊`. -/
  heavySteps_le : H ≤ ⌈(M : ℝ) * Real.log L₀⌉₊
  /-- At least `2 * K_live` variables remain live. -/
  two_mul_le_card : 2 * K_live ≤ live.card

/-- Initial root state satisfies `AdaptiveStateInv`. -/
theorem AdaptiveStateInv.init {L₀ M K_live : ℕ} (hK : 2 * K_live ≤ m)
    (F₀ : DMFormula m) (hL : F₀.leafSize ≤ L₀) :
    AdaptiveStateInv L₀ M K_live F₀ F₀ univ (fun _ => false) 0 where
  occ_eq_zero _ hv := (hv (mem_univ _)).elim
  eval_eq _ _ := rfl
  leafSize_mul_exp_le := by
    simp only [Nat.cast_zero, zero_div, Real.exp_zero, mul_one]
    exact_mod_cast hL
  heavySteps_le := Nat.zero_le _
  two_mul_le_card := by simpa using hK

private theorem AdaptiveStateInv.siblingClean {L₀ M K_live : ℕ} {F₀ F : DMFormula m}
    {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (h : AdaptiveStateInv L₀ M K_live F₀ F live y H) :
    AdaptiveStateInv L₀ M K_live F₀ F.siblingClean live y H where
  occ_eq_zero v hv :=
    Nat.eq_zero_of_le_zero ((DMFormula.occ_siblingClean_le F v).trans_eq (h.occ_eq_zero v hv))
  eval_eq z hz := (DMFormula.eval_siblingClean F z).trans (h.eval_eq z hz)
  leafSize_mul_exp_le := by
    have hL : (F.siblingClean.leafSize : ℝ) ≤ F.leafSize :=
      Nat.cast_le.mpr (DMFormula.leafSize_siblingClean_le F)
    exact (mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le).trans h.leafSize_mul_exp_le
  heavySteps_le := h.heavySteps_le
  two_mul_le_card := h.two_mul_le_card

private theorem AdaptiveStateInv.nonHeavyStep {L₀ M K_live : ℕ} {F₀ F : DMFormula m}
    {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (h : AdaptiveStateInv L₀ M K_live F₀ F live y H) (hlt : 2 * K_live < live.card)
    {v : Fin m} (hv : v ∈ live) (b : Bool) :
    AdaptiveStateInv L₀ M K_live F₀ (F.restrictSimplify v b) (live.erase v)
      (Function.update y v b) H where
  occ_eq_zero w hw := by
    by_cases hwv : w = v
    · subst hwv
      exact DMFormula.occ_restrictSimplify_self F w b
    · have hwl : w ∉ live := fun hmem => hw (mem_erase.mpr ⟨hwv, hmem⟩)
      exact Nat.eq_zero_of_le_zero ((DMFormula.occ_restrictSimplify_le F v w b).trans_eq
        (h.occ_eq_zero w hwl))
  eval_eq z hz := by
    rw [DMFormula.eval_restrictSimplify]
    have hzv : z v = b := by simpa using hz v (notMem_erase v live)
    have hupd : Function.update z v b = z := by
      funext i
      by_cases hi : i = v
      · subst hi
        simp [hzv]
      · simp [Function.update_of_ne hi]
    rw [hupd]
    refine h.eval_eq z fun i hi => ?_
    have hiv : i ≠ v := fun heq => hi (heq ▸ hv)
    simpa [Function.update_of_ne hiv] using hz i (fun hmem => hi (mem_of_mem_erase hmem))
  leafSize_mul_exp_le := by
    have hL : ((F.restrictSimplify v b).leafSize : ℝ) ≤ F.leafSize :=
      Nat.cast_le.mpr (DMFormula.leafSize_restrictSimplify_le F v b)
    exact (mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le).trans h.leafSize_mul_exp_le
  heavySteps_le := h.heavySteps_le
  two_mul_le_card := by
    rw [card_erase_of_mem hv]
    omega

private theorem AdaptiveStateInv.heavyStep {L₀ M K_live : ℕ}
    {F₀ F : DMFormula m} {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (h : AdaptiveStateInv L₀ M K_live F₀ F live y H) (hlt : 2 * K_live < live.card)
    (hF2 : 2 ≤ F.leafSize) {v : Fin m} (hv : v ∈ live) (hheavy : F.leafSize ≤ M * F.occ v)
    (b : Bool) :
    AdaptiveStateInv L₀ M K_live F₀ (F.restrictSimplify v b) (live.erase v)
      (Function.update y v b) (H + 1) := by
  have hM1 : 1 ≤ M := by
    by_contra hM0
    have hEq : M = 0 := by omega
    subst hEq
    simp only [Nat.zero_mul] at hheavy
    omega
  have hbase := h.nonHeavyStep hlt hv b
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hdrop := leafSize_restrictSimplify_le_of_heavy hM1 hheavy b
  -- Step 1: heavy-variable drop offsets the extra `exp(1 / M)` factor.
  have hshrink' : ((F.restrictSimplify v b).leafSize : ℝ) *
      Real.exp (((H + 1 : ℕ) : ℝ) / (M : ℝ)) ≤ L₀ := by
    have hexp1 : 1 - 1 / (M : ℝ) ≤ Real.exp (-(1 / (M : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (M : ℝ)))]
    have hprod : Real.exp (-(1 / (M : ℝ))) * Real.exp (((H + 1 : ℕ) : ℝ) / (M : ℝ)) =
        Real.exp ((H : ℝ) / (M : ℝ)) := by real_log
    calc ((F.restrictSimplify v b).leafSize : ℝ) * Real.exp (((H + 1 : ℕ) : ℝ) / (M : ℝ))
        ≤ (1 - 1 / (M : ℝ)) * (F.leafSize : ℝ) * Real.exp (((H + 1 : ℕ) : ℝ) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hdrop (Real.exp_pos _).le
      _ ≤ Real.exp (-(1 / (M : ℝ))) * (F.leafSize : ℝ) *
            Real.exp (((H + 1 : ℕ) : ℝ) / (M : ℝ)) := by gcongr
      _ = (F.leafSize : ℝ) * (Real.exp (-(1 / (M : ℝ))) *
            Real.exp (((H + 1 : ℕ) : ℝ) / (M : ℝ))) := by ring
      _ = (F.leafSize : ℝ) * Real.exp ((H : ℝ) / (M : ℝ)) := by rw [hprod]
      _ ≤ L₀ := h.leafSize_mul_exp_le
  -- Step 2: since `2 ≤ F.leafSize`, `2 * exp(H / M) ≤ L₀` implies `H < M * log L₀`.
  have hH' : H + 1 ≤ ⌈(M : ℝ) * Real.log L₀⌉₊ := by
    have h2e : (2 : ℝ) * Real.exp ((H : ℝ) / (M : ℝ)) ≤ (L₀ : ℝ) :=
      (mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.mpr hF2) (Real.exp_pos _).le).trans
        h.leafSize_mul_exp_le
    have hL₀pos : (0 : ℝ) < L₀ := by
      have hexp : (1 : ℝ) ≤ Real.exp ((H : ℝ) / (M : ℝ)) := Real.one_le_exp (by positivity)
      nlinarith
    have hltH : (H : ℝ) < (M : ℝ) * Real.log L₀ := by
      have hlog : Real.log 2 + (H : ℝ) / (M : ℝ) ≤ Real.log L₀ := by real_log [h2e]
      have hmul := mul_le_mul_of_nonneg_left hlog hMpos.le
      field_simp at hmul
      nlinarith [Real.log_two_gt_d9]
    exact Nat.lt_ceil.mpr hltH
  exact ⟨hbase.occ_eq_zero, hbase.eval_eq, hshrink', hH', hbase.two_mul_le_card⟩

/-! ### Linearity, monotonicity, and exact uniformity of `adaptiveExpect` -/

section AdaptiveExpectAPI

variable {M K_live : ℕ}

/-- Monotonicity of `adaptiveExpect` restricted to reachable states satisfying
`AdaptiveStateInv`. -/
theorem adaptiveExpect_mono_on {L₀ : ℕ}
    {F₀ : DMFormula m} {Φ₁ Φ₂ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ}
    (hle : ∀ F live y H, AdaptiveStateInv L₀ M K_live F₀ F live y H → live.card ≤ 2 * K_live →
      Φ₁ F live y H ≤ Φ₂ F live y H)
    {F : DMFormula m} {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (hinv : AdaptiveStateInv L₀ M K_live F₀ F live y H) :
    adaptiveExpect M K_live Φ₁ F live y H ≤ adaptiveExpect M K_live Φ₂ F live y H := by
  induction live using Finset.strongInduction generalizing F y H with
  | H live ih =>
    rw [adaptiveExpect, adaptiveExpect]
    dsimp only
    have hinv' := hinv.siblingClean
    split_ifs with hstop hheavy
    · exact hle _ _ _ _ hinv' hstop
    · have hlt : 2 * K_live < live.card := by omega
      have hv := (Classical.choose_spec hheavy.2).1
      have hh := (Classical.choose_spec hheavy.2).2
      gcongr
      · exact ih _ (erase_ssubset hv) (hinv'.heavyStep hlt hheavy.1 hv hh false)
      · exact ih _ (erase_ssubset hv) (hinv'.heavyStep hlt hheavy.1 hv hh true)
    · have hlt : 2 * K_live < live.card := by omega
      gcongr with v _
      · exact ih _ (erase_ssubset v.property) (hinv'.nonHeavyStep hlt v.property false)
      · exact ih _ (erase_ssubset v.property) (hinv'.nonHeavyStep hlt v.property true)

/-- Additivity of `adaptiveExpect`. -/
theorem adaptiveExpect_add
    (Φ₁ Φ₂ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun F' l' y' H' => Φ₁ F' l' y' H' + Φ₂ F' l' y' H') F live y H =
      adaptiveExpect M K_live Φ₁ F live y H + adaptiveExpect M K_live Φ₂ F live y H := by
  induction live using Finset.strongInduction generalizing F y H with
  | H live ih =>
    rw [adaptiveExpect, adaptiveExpect, adaptiveExpect]
    dsimp only
    split_ifs with hstop hheavy
    · rfl
    · have hv := (Classical.choose_spec hheavy.2).1
      rw [ih _ (erase_ssubset hv), ih _ (erase_ssubset hv)]
      ring
    · rw [← mul_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      rw [ih _ (erase_ssubset v.property), ih _ (erase_ssubset v.property)]
      ring

private theorem adaptiveExpect_eq_of_step
    (Φ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (hclean : ∀ F live y H, Φ F.siblingClean live y H = Φ F live y H)
    (hstep : ∀ F live y H, 2 * K_live < live.card → ∀ v ∈ live, ∀ dH ≤ 1,
      (1 / 2 : ℝ) * (Φ (F.restrictSimplify v false) (live.erase v)
          (Function.update y v false) (H + dH) +
        Φ (F.restrictSimplify v true) (live.erase v)
          (Function.update y v true) (H + dH)) = Φ F live y H)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live Φ F live y H = Φ F live y H := by
  induction live using Finset.strongInduction generalizing F y H with
  | H live ih =>
    rw [adaptiveExpect]
    dsimp only
    split_ifs with hstop hheavy
    · exact hclean F live y H
    · have hv := (Classical.choose_spec hheavy.2).1
      rw [ih _ (erase_ssubset hv), ih _ (erase_ssubset hv),
        hstep _ _ _ _ (by omega) _ hv 1 le_rfl, hclean]
    · have hpos : (live.card : ℝ) ≠ 0 := by exact_mod_cast (show 0 < live.card by omega).ne'
      have hcongr : ∀ v ∈ live.attach,
          adaptiveExpect M K_live Φ (F.siblingClean.restrictSimplify v.val false)
            (live.erase v.val) (Function.update y v.val false) H +
          adaptiveExpect M K_live Φ (F.siblingClean.restrictSimplify v.val true)
            (live.erase v.val) (Function.update y v.val true) H = 2 * Φ F live y H := by
        intro v _
        rw [ih _ (erase_ssubset v.property), ih _ (erase_ssubset v.property)]
        have := hstep F.siblingClean live y H (by omega) v.val v.property 0 (Nat.zero_le 1)
        rw [Nat.add_zero, hclean] at this
        linarith
      rw [sum_congr rfl hcongr, sum_const, card_attach, nsmul_eq_mul]
      field_simp

/-- Expectation of a constant payoff under `adaptiveExpect`. -/
theorem adaptiveExpect_const (c : ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun _ _ _ _ => c) F live y H = c :=
  adaptiveExpect_eq_of_step _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => by ring) F live y H

/-- Finite linearity of `adaptiveExpect` over `Finset.sum`. -/
theorem adaptiveExpect_sum {ι : Type*} (s : Finset ι)
    (Φ : ι → DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun F' l' y' H' => ∑ i ∈ s, Φ i F' l' y' H') F live y H =
      ∑ i ∈ s, adaptiveExpect M K_live (Φ i) F live y H := by
  classical
  induction s using Finset.induction with
  | empty => simpa using adaptiveExpect_const (M := M) (K_live := K_live) 0 F live y H
  | insert a s ha ih =>
    have h1 : (fun F' l' y' H' => ∑ i ∈ insert a s, Φ i F' l' y' H') =
        (fun F' l' y' H' => Φ a F' l' y' H' + ∑ i ∈ s, Φ i F' l' y' H') := by
      funext F' l' y' H'
      exact sum_insert ha
    rw [h1, adaptiveExpect_add, ih, sum_insert ha]

/-- Scalar homogeneity of `adaptiveExpect`. -/
theorem adaptiveExpect_const_mul (c : ℝ)
    (Φ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun F' l' y' H' => c * Φ F' l' y' H') F live y H =
      c * adaptiveExpect M K_live Φ F live y H := by
  induction live using Finset.strongInduction generalizing F y H with
  | H live ih =>
    rw [adaptiveExpect, adaptiveExpect]
    dsimp only
    split_ifs with hstop hheavy
    · rfl
    · have hv := (Classical.choose_spec hheavy.2).1
      rw [ih _ (erase_ssubset hv), ih _ (erase_ssubset hv)]
      ring
    · conv_rhs => rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      rw [ih _ (erase_ssubset v.property), ih _ (erase_ssubset v.property), mul_add]

/-- Average of `f` over all completions of `y` on the remaining live coordinates `live`. -/
@[expose] noncomputable def finishUniform (f : BitString m → ℝ) (live : Finset (Fin m))
    (y : BitString m) : ℝ :=
  (1 / (2 : ℝ) ^ live.card) *
    ∑ z ∈ Finset.univ.filter (fun z : BitString m => ∀ i, i ∉ live → z i = y i), f z

/-- One fair-coin coordinate split leaves `finishUniform` invariant. -/
theorem finishUniform_step (f : BitString m → ℝ) (live : Finset (Fin m))
    (y : BitString m) {v : Fin m} (hv : v ∈ live) :
    (1 / 2 : ℝ) * (finishUniform f (live.erase v) (Function.update y v false) +
      finishUniform f (live.erase v) (Function.update y v true)) = finishUniform f live y := by
  let S := Finset.univ.filter (fun z : BitString m => ∀ i, i ∉ live → z i = y i)
  let Sb : Bool → Finset (BitString m) := fun b =>
    Finset.univ.filter (fun z : BitString m =>
      ∀ i, i ∉ live.erase v → z i = Function.update y v b i)
  -- Partition the cylinder `S` according to the bit `z v`.
  have hSb : ∀ b : Bool, Sb b = S.filter (fun z => z v = b) := by
    intro b
    ext z
    simp only [S, Sb, mem_filter, mem_univ, true_and, mem_erase, not_and_or, not_not]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, by simpa using h v (Or.inl rfl)⟩
      have hiv : i ≠ v := fun heq => hi (heq ▸ hv)
      simpa [Function.update_of_ne hiv] using h i (Or.inr hi)
    · rintro ⟨hz, hzv⟩ i (rfl | hi)
      · simpa using hzv
      · by_cases hiv : i = v
        · subst hiv
          simpa using hzv
        · simpa [Function.update_of_ne hiv] using hz i hi
  have hS1 : Sb true = S.filter (fun z => ¬ z v = false) := by
    rw [hSb true]
    ext z
    simp only [mem_filter, Bool.eq_false_iff, not_not]
  have hsum : ∑ z ∈ Sb false, f z + ∑ z ∈ Sb true, f z = ∑ z ∈ S, f z := by
    rw [hSb false, hS1]
    exact sum_filter_add_sum_filter_not S (fun z => z v = false) f
  have hcard : live.card = (live.erase v).card + 1 := (card_erase_add_one hv).symm
  simp only [finishUniform]
  change (1 / 2 : ℝ) * ((1 / 2 ^ (live.erase v).card) * ∑ z ∈ Sb false, f z +
      (1 / 2 ^ (live.erase v).card) * ∑ z ∈ Sb true, f z) = (1 / 2 ^ live.card) * ∑ z ∈ S, f z
  rw [← mul_add, hsum, hcard, pow_succ]
  ring

/-- **Exact uniformity of the adaptive heavy-variable restriction tree**: finishing the remaining
live coordinates with independent fair coins reproduces the exact uniform average on
`BitString m`. -/
theorem adaptiveExpect_finishUniform (f : BitString m → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun _ l' y' _ => finishUniform f l' y') F live y H =
      finishUniform f live y :=
  adaptiveExpect_eq_of_step _ (fun _ _ _ _ => rfl)
    (fun _ live y _ _ _ hv _ _ => finishUniform_step f live y hv) F live y H

end AdaptiveExpectAPI

/-! ### Shrinkage supermartingale -/

/-- Shrinkage supermartingale potential: `0` once `F.leafSize ≤ 1`, otherwise
`F.leafSize ^ lam * (live.card + 1) ^ (-γ)`. -/
@[expose] noncomputable def shrinkPot (lam γ : ℝ) (F : DMFormula m)
    (live : Finset (Fin m)) : ℝ :=
  if F.leafSize ≤ 1 then 0
  else (F.leafSize : ℝ) ^ lam * ((live.card + 1 : ℕ) : ℝ) ^ (-γ)

/-- `shrinkPot` is always nonnegative. -/
theorem shrinkPot_nonneg (lam γ : ℝ) (F : DMFormula m) (live : Finset (Fin m)) :
    0 ≤ shrinkPot lam γ F live := by
  simp only [shrinkPot]
  split_ifs
  · exact le_rfl
  · positivity

private theorem shrinkPot_siblingClean_le {lam γ : ℝ} (hlam : 0 ≤ lam)
    (F : DMFormula m) (live : Finset (Fin m)) :
    shrinkPot lam γ F.siblingClean live ≤ shrinkPot lam γ F live := by
  simp only [shrinkPot]
  have hle := DMFormula.leafSize_siblingClean_le F
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · omega
  · gcongr

/-- Truncated relative leaf-size drop `(min (L - L(F ↾ v=b)) (2 * occ v)) / L`. -/
private noncomputable def truncDropFrac (F : DMFormula m) (v : Fin m) (b : Bool) : ℝ :=
  ((min (F.leafSize - (F.restrictSimplify v b).leafSize) (2 * F.occ v) : ℕ) : ℝ) /
    (F.leafSize : ℝ)

private theorem shrinkPot_heavy_step_le {M K_live : ℕ}
    {ε₀ : ℝ} (hε₀0 : 0 ≤ ε₀) (hε₀1 : ε₀ ≤ 1)
    (hheavy_cond : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ (2 * K_live : ℕ))
    {F' : DMFormula m} {live : Finset (Fin m)} {v : Fin m}
    (hlt : 2 * K_live < live.card) (hL2 : 2 ≤ F'.leafSize) (hv : v ∈ live)
    (hh : F'.leafSize ≤ M * F'.occ v) (b : Bool) :
    shrinkPot (ε₀ * M) ((3 / 2) * (1 - ε₀) * (ε₀ * M)) (F'.restrictSimplify v b) (live.erase v) ≤
      shrinkPot (ε₀ * M) ((3 / 2) * (1 - ε₀) * (ε₀ * M)) F' live := by
  have hM1 : 1 ≤ M := by
    by_contra hM0
    have hEq : M = 0 := by omega
    subst hEq
    simp only [Nat.zero_mul] at hh
    omega
  set lam : ℝ := ε₀ * M
  set γ : ℝ := (3 / 2) * (1 - ε₀) * lam
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlam : 0 ≤ lam := by positivity
  have h1e : 0 ≤ 1 - ε₀ := by linarith
  have hγ : 0 ≤ γ := by positivity
  have hnot1 : ¬ F'.leafSize ≤ 1 := by omega
  simp only [shrinkPot, hnot1, ↓reduceIte]
  split_ifs with hb
  · positivity
  · -- Step 1: heavy-variable drop shrinks `leafSize ^ lam` by at least `exp (-ε₀)`.
    have hLpos : (0 : ℝ) < F'.leafSize := Nat.cast_pos.mpr (by omega)
    have hdrop := leafSize_restrictSimplify_le_of_heavy hM1 hh b
    have h1M : 1 - 1 / (M : ℝ) ≤ Real.exp (-(1 / (M : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (M : ℝ)))]
    have h1M_nn : 0 ≤ 1 - 1 / (M : ℝ) := by
      rw [sub_nonneg, div_le_one hMpos]
      exact_mod_cast hM1
    have hLrpow : ((F'.restrictSimplify v b).leafSize : ℝ) ^ lam ≤
        Real.exp (-ε₀) * (F'.leafSize : ℝ) ^ lam := by
      calc ((F'.restrictSimplify v b).leafSize : ℝ) ^ lam
          ≤ ((1 - 1 / (M : ℝ)) * (F'.leafSize : ℝ)) ^ lam :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hdrop hlam
        _ = (1 - 1 / (M : ℝ)) ^ lam * (F'.leafSize : ℝ) ^ lam := Real.mul_rpow h1M_nn hLpos.le
        _ ≤ (Real.exp (-(1 / (M : ℝ)))) ^ lam * (F'.leafSize : ℝ) ^ lam := by gcongr
        _ = Real.exp (-(1 / (M : ℝ)) * lam) * (F'.leafSize : ℝ) ^ lam := by rw [← Real.exp_mul]
        _ = Real.exp (-ε₀) * (F'.leafSize : ℝ) ^ lam := by
            congr 2
            simp only [lam]
            field_simp
    -- Step 2: `γ / live.card ≤ ε₀` lets the drop absorb the `(live.card + 1) ^ (-γ)` drift.
    have hcard_pos : 1 ≤ live.card := by omega
    have hγ_le : γ / (live.card : ℝ) ≤ ε₀ := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hcard_pos)]
      simp only [γ, lam]
      cast_nlinarith
    have hexp_le : Real.exp (-ε₀) ≤ Real.exp (-γ / (live.card : ℝ)) :=
      Real.exp_le_exp.mpr (by
        rw [neg_div]
        linarith)
    have hdrift := exp_neg_div_mul_rpow_le hcard_pos hγ
    rw [card_erase_add_one hv]
    calc ((F'.restrictSimplify v b).leafSize : ℝ) ^ lam * (live.card : ℝ) ^ (-γ)
        ≤ (Real.exp (-ε₀) * (F'.leafSize : ℝ) ^ lam) * (live.card : ℝ) ^ (-γ) := by gcongr
      _ ≤ (Real.exp (-γ / (live.card : ℝ)) * (F'.leafSize : ℝ) ^ lam) *
            (live.card : ℝ) ^ (-γ) := by gcongr
      _ = (F'.leafSize : ℝ) ^ lam *
            (Real.exp (-γ / (live.card : ℝ)) * (live.card : ℝ) ^ (-γ)) := by ring
      _ ≤ (F'.leafSize : ℝ) ^ lam * ((live.card + 1 : ℕ) : ℝ) ^ (-γ) := by gcongr

private theorem shrinkPot_nonHeavy_child_le {M : ℕ}
    {ε₀ : ℝ} (hε₀0 : 0 ≤ ε₀)
    {F' : DMFormula m} {live : Finset (Fin m)} {v : Fin m}
    (hL2 : 2 ≤ F'.leafSize) (hv : v ∈ live) (hno : M * F'.occ v < F'.leafSize) (b : Bool) :
    shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ)))
        (F'.restrictSimplify v b) (live.erase v) ≤
      (1 - (1 - ε₀) * (ε₀ * (M : ℝ)) * truncDropFrac F' v b) *
        ((F'.leafSize : ℝ) ^ (ε₀ * (M : ℝ)) *
          (live.card : ℝ) ^ (-((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ))))) := by
  set lam : ℝ := ε₀ * M
  set γ : ℝ := (3 / 2) * (1 - ε₀) * lam
  set Y : ℝ := truncDropFrac F' v b
  have hLpos : (0 : ℝ) < F'.leafSize := Nat.cast_pos.mpr (by omega)
  have hlam : 0 ≤ lam := by positivity
  have hY0 : 0 ≤ Y := by
    simp only [Y, truncDropFrac]
    positivity
  have hY1 : Y ≤ 1 := by
    simp only [Y, truncDropFrac]
    rw [div_le_one hLpos]
    exact_mod_cast (min_le_left _ _).trans (Nat.sub_le _ _)
  have hMY : (M : ℝ) * Y ≤ 2 := by
    simp only [Y, truncDropFrac]
    rw [mul_div_assoc', div_le_iff₀ hLpos]
    cast_nlinarith [min_le_right (F'.leafSize - (F'.restrictSimplify v b).leafSize) (2 * F'.occ v),
      hno]
  have hlin := rpow_one_sub_le_linear hε₀0 hY0 hY1 hMY
  simp only [shrinkPot, card_erase_add_one hv]
  split_ifs with hb
  · have hnn : 0 ≤ 1 - (1 - ε₀) * lam * Y := le_trans (Real.rpow_nonneg (by linarith) lam) hlin
    positivity
  · have hLle : ((F'.restrictSimplify v b).leafSize : ℝ) / (F'.leafSize : ℝ) ≤ 1 - Y := by
      have hle1 : (min (F'.leafSize - (F'.restrictSimplify v b).leafSize) (2 * F'.occ v) : ℕ) ≤
          F'.leafSize - (F'.restrictSimplify v b).leafSize := min_le_left _ _
      have hle2 := DMFormula.leafSize_restrictSimplify_le F' v b
      have hle3 : ((F'.restrictSimplify v b).leafSize : ℝ) +
          ((min (F'.leafSize - (F'.restrictSimplify v b).leafSize) (2 * F'.occ v) : ℕ) : ℝ) ≤
          (F'.leafSize : ℝ) := by exact_mod_cast (show _ + _ ≤ _ by omega)
      simp only [Y, truncDropFrac]
      rw [le_sub_iff_add_le, ← add_div, div_le_one hLpos]
      exact hle3
    have hrp : ((F'.restrictSimplify v b).leafSize : ℝ) ^ lam ≤
        (1 - Y) ^ lam * (F'.leafSize : ℝ) ^ lam := by
      have hdiv : ((F'.restrictSimplify v b).leafSize : ℝ) =
          (((F'.restrictSimplify v b).leafSize : ℝ) / (F'.leafSize : ℝ)) * (F'.leafSize : ℝ) := by
        field_simp
      rw [hdiv, Real.mul_rpow (by positivity) hLpos.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hLle hlam)
        (by positivity)
    calc ((F'.restrictSimplify v b).leafSize : ℝ) ^ lam * (live.card : ℝ) ^ (-γ)
        ≤ ((1 - Y) ^ lam * (F'.leafSize : ℝ) ^ lam) * (live.card : ℝ) ^ (-γ) := by gcongr
      _ ≤ ((1 - (1 - ε₀) * lam * Y) * (F'.leafSize : ℝ) ^ lam) * (live.card : ℝ) ^ (-γ) := by
          gcongr
      _ = (1 - (1 - ε₀) * lam * Y) * ((F'.leafSize : ℝ) ^ lam * (live.card : ℝ) ^ (-γ)) := by ring

private theorem sum_truncated_drop_ge_three {F' : DMFormula m} {live : Finset (Fin m)}
    (hclean : F'.IsSiblingClean) (hocc : ∀ v, v ∉ live → F'.occ v = 0) (hL2 : 2 ≤ F'.leafSize) :
    (3 : ℝ) ≤ ∑ v ∈ live, (truncDropFrac F' v false + truncDropFrac F' v true) := by
  have hLpos : (0 : ℝ) < F'.leafSize := Nat.cast_pos.mpr (by omega)
  have hocc_sum : ∑ v ∈ live, F'.occ v = F'.leafSize := by
    rw [← DMFormula.sum_occ_eq_leafSize F']
    exact sum_subset (subset_univ live) fun v _ hv => hocc v hv
  calc (3 : ℝ) = (3 * (F'.leafSize : ℝ)) / (F'.leafSize : ℝ) := by field_simp
    _ = (∑ v ∈ live, (3 * (F'.occ v : ℝ))) / (F'.leafSize : ℝ) := by
        rw [← mul_sum]
        congr 2
        exact_mod_cast hocc_sum.symm
    _ = ∑ v ∈ live, (3 * (F'.occ v : ℝ)) / (F'.leafSize : ℝ) := sum_div _ _ _
    _ ≤ _ := sum_le_sum fun v _ => by
        have hsub : (3 * (F'.occ v : ℝ)) ≤
            ((min (F'.leafSize - (F'.restrictSimplify v false).leafSize) (2 * F'.occ v) : ℕ) : ℝ)
            + ((min (F'.leafSize - (F'.restrictSimplify v true).leafSize) (2 * F'.occ v) : ℕ) :
              ℝ) := by exact_mod_cast DMFormula.min_drop_false_add_true_ge hclean hL2 v
        simp only [truncDropFrac]
        rw [← add_div]
        exact div_le_div_of_nonneg_right hsub hLpos.le

private theorem shrinkPot_nonHeavy_avg_le {M : ℕ}
    {ε₀ : ℝ} (hε₀0 : 0 ≤ ε₀) (hε₀1 : ε₀ ≤ 1)
    {F' : DMFormula m} {live : Finset (Fin m)}
    (hclean : F'.IsSiblingClean) (hocc : ∀ v, v ∉ live → F'.occ v = 0)
    (hcard_pos : 1 ≤ live.card) (hL2 : 2 ≤ F'.leafSize)
    (hnoheavy : ∀ v ∈ live, M * F'.occ v < F'.leafSize) :
    (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
      (shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ)))
          (F'.restrictSimplify v.val false) (live.erase v.val) +
        shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ)))
          (F'.restrictSimplify v.val true) (live.erase v.val)) ≤
      shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ))) F' live := by
  set lam : ℝ := ε₀ * M
  set γ : ℝ := (3 / 2) * (1 - ε₀) * lam
  have hcard_posR : (0 : ℝ) < live.card := Nat.cast_pos.mpr hcard_pos
  have hlam : 0 ≤ lam := by positivity
  have h1e : 0 ≤ 1 - ε₀ := by linarith
  have hγ : 0 ≤ γ := by positivity
  set W : ℝ := (F'.leafSize : ℝ) ^ lam * (live.card : ℝ) ^ (-γ)
  -- Step 1: linearize each child potential via `shrinkPot_nonHeavy_child_le` and sum drops `≥ 3`.
  have hsum_drop : (3 : ℝ) ≤ ∑ v ∈ live, (truncDropFrac F' v false + truncDropFrac F' v true) :=
    sum_truncated_drop_ge_three hclean hocc hL2
  have hsum_le : ∑ v ∈ live.attach,
      (shrinkPot lam γ (F'.restrictSimplify v.val false) (live.erase v.val) +
        shrinkPot lam γ (F'.restrictSimplify v.val true) (live.erase v.val)) ≤
      (2 * (live.card : ℝ) - (1 - ε₀) * lam * 3) * W := by
    calc _ ≤ ∑ v ∈ live,
          (2 - (1 - ε₀) * lam * (truncDropFrac F' v false + truncDropFrac F' v true)) * W := by
          rw [← sum_attach live (fun v =>
            (2 - (1 - ε₀) * lam * (truncDropFrac F' v false + truncDropFrac F' v true)) * W)]
          refine sum_le_sum fun v _ => ?_
          have hc := shrinkPot_nonHeavy_child_le hε₀0 hL2 v.property (hnoheavy _ v.property)
          linarith [hc false, hc true]
      _ = (∑ v ∈ live,
            (2 - (1 - ε₀) * lam * (truncDropFrac F' v false + truncDropFrac F' v true))) * W :=
          (sum_mul ..).symm
      _ ≤ (2 * (live.card : ℝ) - (1 - ε₀) * lam * 3) * W := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
          have : 0 ≤ (1 - ε₀) * lam := by positivity
          nlinarith
  -- Step 2: convert the average shrinkage factor `1 - γ / n_t` to `exp (-γ / n_t)` and apply drift.
  have h1sub : (1 / (2 * (live.card : ℝ))) * (2 * (live.card : ℝ) - (1 - ε₀) * lam * 3) =
      1 - γ / (live.card : ℝ) := by
    simp only [γ]
    field_simp
  have hexp : 1 - γ / (live.card : ℝ) ≤ Real.exp (-γ / (live.card : ℝ)) := by
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(γ / (live.card : ℝ)))]
  have hdrift := exp_neg_div_mul_rpow_le hcard_pos hγ
  have hnot1 : ¬ F'.leafSize ≤ 1 := by omega
  simp only [shrinkPot, hnot1, ↓reduceIte]
  calc (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
        (shrinkPot lam γ (F'.restrictSimplify v.val false) (live.erase v.val) +
          shrinkPot lam γ (F'.restrictSimplify v.val true) (live.erase v.val))
      ≤ (1 / (2 * (live.card : ℝ))) * ((2 * (live.card : ℝ) - (1 - ε₀) * lam * 3) * W) := by gcongr
    _ ≤ Real.exp (-γ / (live.card : ℝ)) * W := by
          rw [← mul_assoc, h1sub]
          gcongr
    _ ≤ (F'.leafSize : ℝ) ^ lam * ((live.card + 1 : ℕ) : ℝ) ^ (-γ) := by
          simp only [W]
          rw [mul_left_comm]
          gcongr

private theorem occ_restrictSimplify_eq_zero_of_not_mem_erase {F' : DMFormula m}
    {live : Finset (Fin m)} (hocc' : ∀ w, w ∉ live → F'.occ w = 0)
    (v : Fin m) (b : Bool) (w : Fin m) (hw : w ∉ live.erase v) :
    (F'.restrictSimplify v b).occ w = 0 := by
  by_cases hwv : w = v
  · subst hwv
    exact DMFormula.occ_restrictSimplify_self F' w b
  · exact Nat.eq_zero_of_le_zero ((DMFormula.occ_restrictSimplify_le F' v w b).trans_eq
      (hocc' w (fun hmem => hw (mem_erase.mpr ⟨hwv, hmem⟩))))

/-- **Shrinkage supermartingale**: under the adaptive heavy-variable restriction tree,
`shrinkPot (ε₀ * M) ((3 / 2) * (1 - ε₀) * (ε₀ * M))` is a supermartingale. -/
theorem adaptiveExpect_shrinkPot_le {M K_live : ℕ}
    {ε₀ : ℝ} (hε₀0 : 0 ≤ ε₀) (hε₀1 : ε₀ ≤ 1)
    (hheavy_cond : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ (2 * K_live : ℕ))
    {F : DMFormula m} {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (hocc : ∀ v, v ∉ live → F.occ v = 0) :
    adaptiveExpect M K_live
        (fun F' l' _ _ => shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ))) F' l')
        F live y H ≤
      shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ))) F live := by
  set lam : ℝ := ε₀ * M
  set γ : ℝ := (3 / 2) * (1 - ε₀) * lam
  have hlam : 0 ≤ lam := by positivity
  induction live using Finset.strongInduction generalizing F y H with
  | H live ih =>
    rw [adaptiveExpect]
    dsimp only
    have hocc' : ∀ v, v ∉ live → F.siblingClean.occ v = 0 := fun v hv =>
      Nat.eq_zero_of_le_zero ((DMFormula.occ_siblingClean_le F v).trans_eq (hocc v hv))
    refine le_trans ?_ (shrinkPot_siblingClean_le (γ := γ) hlam F live)
    set F' := F.siblingClean
    have hocc_step := occ_restrictSimplify_eq_zero_of_not_mem_erase hocc'
    split_ifs with hstop hheavy
    · exact le_rfl
    · -- Heavy branch: both children satisfy the deterministic one-step bound.
      have hv := (Classical.choose_spec hheavy.2).1
      have hh := (Classical.choose_spec hheavy.2).2
      set v := Classical.choose hheavy.2
      have h0 := (ih _ (erase_ssubset hv) (y := Function.update y v false) (H := H + 1)
        (hocc_step v false)).trans
        (shrinkPot_heavy_step_le hε₀0 hε₀1 hheavy_cond (by omega) hheavy.1 hv hh false)
      have h1 := (ih _ (erase_ssubset hv) (y := Function.update y v true) (H := H + 1)
        (hocc_step v true)).trans
        (shrinkPot_heavy_step_le hε₀0 hε₀1 hheavy_cond (by omega) hheavy.1 hv hh true)
      linarith
    · -- Non-heavy branch: apply the induction hypothesis and either freeze (`leafSize ≤ 1`) or
      -- invoke the uniform-average truncated Subbotovskaya bound.
      refine le_trans (b := (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
          (shrinkPot lam γ (F'.restrictSimplify v.val false) (live.erase v.val) +
            shrinkPot lam γ (F'.restrictSimplify v.val true) (live.erase v.val))) ?_ ?_
      · gcongr with v _
        · exact ih _ (erase_ssubset v.property) (hocc_step _ false)
        · exact ih _ (erase_ssubset v.property) (hocc_step _ true)
      · by_cases hsmall : F'.leafSize ≤ 1
        · rw [Finset.sum_eq_zero fun v _ => ?_, mul_zero]
          · exact shrinkPot_nonneg lam γ F' live
          · have h0 := (DMFormula.leafSize_restrictSimplify_le F' v.val false).trans hsmall
            have h1 := (DMFormula.leafSize_restrictSimplify_le F' v.val true).trans hsmall
            simp [shrinkPot, h0, h1]
        · exact shrinkPot_nonHeavy_avg_le hε₀0 hε₀1 (DMFormula.isSiblingClean_siblingClean F)
            hocc' (by omega) (by omega) fun v hv => by
              by_contra hcon
              refine hheavy ⟨?_, v, hv, ?_⟩
              · change 2 ≤ F'.leafSize
                omega
              · change F'.leafSize ≤ M * F'.occ v
                omega

/-! ### Block-survival convexity supermartingale -/

/-- Block-survival convexity supermartingale potential:
`2 ^ (H_max - H) * (1 - K_live / live.card) ^ (live ∩ B).card`. -/
@[expose] noncomputable def blockPot (H_max K_live : ℕ) (B : Finset (Fin m))
    (live : Finset (Fin m)) (H : ℕ) : ℝ :=
  (2 : ℝ) ^ (H_max - H) * (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live ∩ B).card

private theorem sum_pow_card_erase_inter (B live : Finset (Fin m)) (q : ℝ) :
    ∑ v ∈ live, q ^ ((live.erase v ∩ B).card) =
      ((live ∩ B).card : ℝ) * q ^ ((live ∩ B).card - 1) +
        ((live.card - (live ∩ B).card : ℕ) : ℝ) * q ^ (live ∩ B).card := by
  let A := (live ∩ B).card
  rw [← sum_filter_add_sum_filter_not live (fun v => v ∈ B)]
  have h1 : live.filter (fun v => v ∈ B) = live ∩ B := by
    ext x
    simp [mem_inter]
  have h2 : ∑ v ∈ live.filter (fun v => v ∈ B), q ^ ((live.erase v ∩ B).card) =
      (A : ℝ) * q ^ (A - 1) := by
    have hc : ∀ v ∈ live.filter (fun v => v ∈ B), (live.erase v ∩ B).card = A - 1 := by
      intro v hv
      have heq : live.erase v ∩ B = (live ∩ B).erase v := by
        ext x
        simp only [mem_inter, mem_erase]
        tauto
      rw [heq, card_erase_of_mem (h1 ▸ hv)]
    rw [sum_congr rfl (fun v hv => by rw [hc v hv]), sum_const, h1, nsmul_eq_mul]
  have h3 : ∑ v ∈ live.filter (fun v => v ∉ B), q ^ ((live.erase v ∩ B).card) =
      ((live.card - A : ℕ) : ℝ) * q ^ A := by
    have hc : ∀ v ∈ live.filter (fun v => v ∉ B), (live.erase v ∩ B).card = A := by
      intro v hv
      have hvB : v ∉ B := (mem_filter.mp hv).2
      have heq : live.erase v ∩ B = live ∩ B := by
        ext x
        simp only [mem_inter, mem_erase]
        exact ⟨fun ⟨⟨_, hxl⟩, hxB⟩ => ⟨hxl, hxB⟩,
          fun ⟨hxl, hxB⟩ => ⟨⟨fun h => hvB (h ▸ hxB), hxl⟩, hxB⟩⟩
      rw [heq]
    have hcard_not : (live.filter (fun v => v ∉ B)).card = live.card - A := by
      have := card_filter_add_card_filter_not (s := live) (p := fun v => v ∈ B)
      rw [h1] at this
      omega
    rw [sum_congr rfl (fun v hv => by rw [hc v hv]), sum_const, hcard_not, nsmul_eq_mul]
  rw [h2, h3]

/-- One non-heavy step of `blockPot`. -/
private theorem blockPot_nonHeavy_avg_le {H_max K_live : ℕ} {B live : Finset (Fin m)} {H : ℕ}
    (hlt : 2 * K_live < live.card) :
    (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
      (blockPot H_max K_live B (live.erase v.val) H +
        blockPot H_max K_live B (live.erase v.val) H) ≤
      blockPot H_max K_live B live H := by
  have hcard_pos : (0 : ℝ) < live.card := Nat.cast_pos.mpr (by omega)
  let A := (live ∩ B).card
  have hAn : A ≤ live.card := card_le_card inter_subset_left
  let q : ℝ := 1 - (K_live : ℝ) / ((live.card - 1 : ℕ) : ℝ)
  have hconv := block_convexity_step (K := K_live) hlt hAn
  have hsubR : ((live.card - A : ℕ) : ℝ) / (live.card : ℝ) = 1 - (A : ℝ) / (live.card : ℝ) := by
    rw [Nat.cast_sub hAn]
    field_simp
  have hsum_eq : ∑ v ∈ live.attach,
      (blockPot H_max K_live B (live.erase v.val) H +
          blockPot H_max K_live B (live.erase v.val) H) =
      2 * (2 : ℝ) ^ (H_max - H) * ∑ v ∈ live, q ^ ((live.erase v ∩ B).card) := by
    have hcongr : ∀ v ∈ live.attach,
        blockPot H_max K_live B (live.erase v.val) H +
            blockPot H_max K_live B (live.erase v.val) H =
          2 * (2 : ℝ) ^ (H_max - H) * q ^ ((live.erase v.val ∩ B).card) := by
      intro v _
      simp only [blockPot, card_erase_of_mem v.property, q]
      ring
    rw [sum_congr rfl hcongr, ← mul_sum, sum_attach live (fun v => q ^ ((live.erase v ∩ B).card))]
  rw [hsum_eq, sum_pow_card_erase_inter]
  simp only [blockPot]
  have hrew : (1 / (2 * (live.card : ℝ))) *
      (2 * (2 : ℝ) ^ (H_max - H) * ((A : ℝ) * q ^ (A - 1) + ((live.card - A : ℕ) : ℝ) * q ^ A)) =
      (2 : ℝ) ^ (H_max - H) * (((A : ℝ) / (live.card : ℝ)) * q ^ (A - 1) +
        (1 - (A : ℝ) / (live.card : ℝ)) * q ^ A) := by
    rw [← hsubR]
    field_simp
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hconv (by positivity)

private theorem blockPot_heavy_step_le {H_max K_live : ℕ} {B live : Finset (Fin m)} {H : ℕ}
    {v : Fin m} (hlt : 2 * K_live < live.card) (hv : v ∈ live)
    (hH1 : H + 1 ≤ H_max) :
    blockPot H_max K_live B (live.erase v) (H + 1) ≤ blockPot H_max K_live B live H := by
  by_cases hK0 : K_live = 0
  · subst hK0
    simp only [blockPot, Nat.cast_zero, zero_div, sub_zero, one_pow, mul_one]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hK : 1 ≤ K_live := Nat.pos_of_ne_zero hK0
  simp only [blockPot, card_erase_of_mem hv]
  have hpow2 : (2 : ℝ) ^ (H_max - H) = (2 : ℝ) ^ (H_max - (H + 1)) * 2 := by
    calc (2 : ℝ) ^ (H_max - H)
        = (2 : ℝ) ^ (H_max - H - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = (2 : ℝ) ^ (H_max - (H + 1)) * 2 := by rw [pow_succ, Nat.sub_sub]
  rw [hpow2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hn0 : (0 : ℝ) < live.card := Nat.cast_pos.mpr (by omega)
  have hnm1 : (0 : ℝ) < ((live.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_le : 1 - (K_live : ℝ) / ((live.card - 1 : ℕ) : ℝ) ≤
      1 - (K_live : ℝ) / (live.card : ℝ) := by
    have : (K_live : ℝ) / (live.card : ℝ) ≤ (K_live : ℝ) / ((live.card - 1 : ℕ) : ℝ) := by
      gcongr
      exact_mod_cast (show live.card - 1 ≤ live.card by omega)
    linarith
  have hq_nn : 0 ≤ 1 - (K_live : ℝ) / ((live.card - 1 : ℕ) : ℝ) := by
    rw [sub_nonneg, div_le_one hnm1]
    exact_mod_cast (show K_live ≤ live.card - 1 by omega)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (K_live : ℝ) / (live.card : ℝ) := by
    have : (K_live : ℝ) / (live.card : ℝ) ≤ 1 / 2 :=
      (div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)).mpr (by cast_linarith)
    linarith
  -- Erasing `v` removes at most one coordinate from `live ∩ B`; the factor of `2` absorbs it.
  have hA_cases : (live.erase v ∩ B).card = (live ∩ B).card ∨
      ((live.erase v ∩ B).card + 1 = (live ∩ B).card) := by
    have heq : live.erase v ∩ B = (live ∩ B).erase v := by
      ext x
      simp only [mem_inter, mem_erase]
      tauto
    rw [heq]
    by_cases hvB : v ∈ live ∩ B
    · exact Or.inr (card_erase_add_one hvB)
    · exact Or.inl (by rw [erase_eq_of_notMem hvB])
  rcases hA_cases with hEq | hDec
  · rw [hEq]
    have hpow := pow_le_pow_left₀ hq_nn hq_le (live ∩ B).card
    have hnn : 0 ≤ (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live ∩ B).card :=
      pow_nonneg (by linarith) _
    linarith
  · calc (1 - (K_live : ℝ) / ((live.card - 1 : ℕ) : ℝ)) ^ (live.erase v ∩ B).card
        ≤ (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live.erase v ∩ B).card :=
          pow_le_pow_left₀ hq_nn hq_le _
      _ ≤ 2 * (1 - (K_live : ℝ) / (live.card : ℝ)) *
            (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live.erase v ∩ B).card := by
          have hpow_nn : 0 ≤ (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live.erase v ∩ B).card :=
            pow_nonneg (by linarith) _
          nlinarith
      _ = 2 * (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live ∩ B).card := by
          rw [← hDec, pow_succ]
          ring

/-- **Block-survival convexity supermartingale**: for every target block `B : Finset (Fin m)`,
`blockPot ⌈M * log L₀⌉₊ K_live B` is a supermartingale along the adaptive tree. -/
theorem adaptiveExpect_blockPot_le {L₀ M K_live : ℕ}
    (B : Finset (Fin m)) {F₀ F : DMFormula m} {live : Finset (Fin m)}
    {y : BitString m} {H : ℕ} (hinv : AdaptiveStateInv L₀ M K_live F₀ F live y H) :
    adaptiveExpect M K_live
        (fun _ l' _ H' => blockPot ⌈(M : ℝ) * Real.log L₀⌉₊ K_live B l' H') F live y H ≤
      blockPot ⌈(M : ℝ) * Real.log L₀⌉₊ K_live B live H := by
  induction live using Finset.strongInduction generalizing F y H with
  | H live ih =>
    rw [adaptiveExpect]
    dsimp only
    have hinv' := hinv.siblingClean
    split_ifs with hstop hheavy
    · exact le_rfl
    · have hlt : 2 * K_live < live.card := by omega
      have hv := (Classical.choose_spec hheavy.2).1
      have hh := (Classical.choose_spec hheavy.2).2
      have hinv0 := hinv'.heavyStep hlt hheavy.1 hv hh false
      have h0 := ih _ (erase_ssubset hv) hinv0
      have h1 := ih _ (erase_ssubset hv) (hinv'.heavyStep hlt hheavy.1 hv hh true)
      have hstep := blockPot_heavy_step_le (B := B) hlt hv hinv0.heavySteps_le
      linarith
    · have hlt : 2 * K_live < live.card := by omega
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => add_le_add
        (ih _ (erase_ssubset v.property) (hinv'.nonHeavyStep hlt v.property false))
        (ih _ (erase_ssubset v.property) (hinv'.nonHeavyStep hlt v.property true)))
        (by positivity)) (blockPot_nonHeavy_avg_le hlt)

end Cslib.Circuits.Boolean.AdaptiveShrinkage
