/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Foundations.Data.List.Last
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Primal–Dual Fractional Covering

This module formalizes covering LP weak duality and the deterministic monotone online primal–dual
fractional covering framework of [BuchbinderNaor2009], together with the `aMin`-free truncated
covering compiler against `[0, 1]`-bounded optima.

## Main definitions

* `Cslib.Algorithms.Online.PrimalDualCovering.primalCost`, `dualObj`, `IsPrimalFeasible`,
  `IsDualFeasible`: covering LP objective and feasibility predicates.
* `Cslib.Algorithms.Online.PrimalDualCovering.ValidRow`: well-formed `(d, aMin)`-bounded covering
  row with positive entries in `[aMin, 1]`.
* `Cslib.Algorithms.Online.PrimalDualCovering.bnUpdate`, `bnSolve`, `bnSolveTruncated`:
  single-row Buchbinder–Naor multiplicative update, full online fractional covering solver, and
  `aMin`-free truncated covering compiler.

## Main results

* `Cslib.Algorithms.Online.PrimalDualCovering.dualObj_le_primalCost`: weak covering LP duality.
* `Cslib.Algorithms.Online.PrimalDualCovering.validRow_indicator`: `{0, 1}` indicator rows of
  nonempty bounded sets satisfy `ValidRow d 1`.
* `Cslib.Algorithms.Online.PrimalDualCovering.bnSolve_nil`, `bnSolve_append_singleton`,
  `bnSolve_mono_append`: online recursion equations and prefix monotonicity of `bnSolve`.
* `Cslib.Algorithms.Online.PrimalDualCovering.bnSolve_feasible_and_dual_bound`,
  `bnSolve_primalCost_le`: primal feasibility, scaled dual certificate, and competitive ratio
  `2 (e - 1) (log (d / aMin + 1) + 1)` of `bnSolve`.
* `Cslib.Algorithms.Online.PrimalDualCovering.bnSolveTruncated_primalCost_le`: `aMin`-free
  unconstrained feasibility and competitive ratio `4 (e - 1) (log (2 d² + 1) + 1)` against any
  `[0, 1]`-bounded feasible optimum `xStar ≤ 1`.

## Implementation notes

* The inner primal–dual analysis tracks the exponential invariant
  `x j + 1 / d = (1 / d) * exp (z j / c j)` and dual ceiling `z j / c j ≤ log (d / aMin + 1) + 1`
  through private `Prop`-valued structures (`BNStateInv`, `BNStepSpec`, `BNServeAuxSpec`,
  `BNServeRowSpec`, `BNRunSpec`), keeping `bnStep`, `bnServeAux`, `bnServeRow`, and `bnRunFrom`
  private.
* Only `bnUpdate` (the primal component of a single row update) and its recursion identity
  `bnSolve_append_singleton` are exposed publicly for downstream online set-cover rounding,
  allowing prefix states to be analyzed directly via the public `bnSolve` API.

## References

* [N. Buchbinder and J. Naor, *Online Primal-Dual Algorithms for Covering and
  Packing*][BuchbinderNaor2009]
-/

public section

namespace Cslib.Algorithms.Online.PrimalDualCovering

open Finset
open scoped BigOperators

/-! ### 1. Covering LP Duality -/

/-- Linear objective `∑ j, c j * x j` of a fractional primal vector `x : Fin n → ℝ`. -/
@[expose] noncomputable def primalCost {n : ℕ} (c x : Fin n → ℝ) : ℝ := ∑ j, c j * x j

/-- Dual objective `∑ t, y t` of a dual vector `y : Fin m → ℝ`. -/
@[expose] noncomputable def dualObj {m : ℕ} (y : Fin m → ℝ) : ℝ := ∑ t, y t

/-- Primal feasibility `x ≥ 0` and `∀ a ∈ rows, 1 ≤ a · x`. -/
@[expose] def IsPrimalFeasible {n : ℕ} (rows : List (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ a ∈ rows, 1 ≤ ∑ j, a j * x j

/-- Dual feasibility `y ≥ 0` and `Aᵀ y ≤ c`. -/
@[expose] def IsDualFeasible {n : ℕ} (rows : List (Fin n → ℝ)) (c : Fin n → ℝ)
    (y : Fin rows.length → ℝ) : Prop :=
  (∀ t, 0 ≤ y t) ∧ ∀ j, (∑ t : Fin rows.length, rows[t.val] j * y t) ≤ c j

/-- **Weak LP duality for covering programs:** `dualObj y ≤ primalCost c x`. -/
theorem dualObj_le_primalCost {n : ℕ} {rows : List (Fin n → ℝ)} {c x : Fin n → ℝ}
    {y : Fin rows.length → ℝ} (hx : IsPrimalFeasible rows x) (hy : IsDualFeasible rows c y) :
    dualObj y ≤ primalCost c x := by
  calc
    dualObj y = ∑ t : Fin rows.length, 1 * y t := by simp only [dualObj, one_mul]
    _ ≤ ∑ t : Fin rows.length, (∑ j, rows[t.val] j * x j) * y t := by
      refine Finset.sum_le_sum fun t _ => ?_
      exact mul_le_mul_of_nonneg_right (hx.2 rows[t.val] (List.getElem_mem t.isLt)) (hy.1 t)
    _ = ∑ j, (∑ t : Fin rows.length, rows[t.val] j * y t) * x j := by sum_ring
    _ ≤ ∑ j, c j * x j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j)
    _ = primalCost c x := rfl

/-! ### 2. Buchbinder–Naor Online Primal–Dual Fractional Covering -/

open scoped Classical in
/-- Well-formed `(d, aMin)`-bounded covering row with positive entries in `[aMin, 1]`. -/
@[expose] def ValidRow {n : ℕ} (d : ℕ) (aMin : ℝ) (a : Fin n → ℝ) : Prop :=
  (∃ j, 0 < a j) ∧ #{j : Fin n | 0 < a j} ≤ d ∧
    (∀ j, 0 ≤ a j ∧ a j ≤ 1) ∧ ∀ j, 0 < a j → aMin ≤ a j

/-- A `{0, 1}` indicator row of a nonempty set of size at most `d` satisfies `ValidRow d 1`. -/
theorem validRow_indicator {n d : ℕ} (S : Finset (Fin n)) (hSne : S.Nonempty)
    (hcard : #S ≤ d) : ValidRow d 1 (fun j => if j ∈ S then 1 else 0) := by
  classical
  obtain ⟨j0, hj0⟩ := hSne
  refine ⟨⟨j0, by simp only [hj0, ↓reduceIte, zero_lt_one]⟩, ?_, ?_, ?_⟩
  · have hfilt : (univ.filter fun j : Fin n => (0 : ℝ) < if j ∈ S then 1 else 0) = S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hj <;> simp [hj]
    rw [hfilt]
    exact hcard
  · intro j
    dsimp only
    split_ifs <;> norm_num
  · intro j hj
    dsimp only at hj ⊢
    split_ifs at hj with hjS
    · simp only [hjS, ↓reduceIte, le_refl]
    · exact absurd hj (lt_irrefl _)

open scoped Classical in
/-- Single discrete multiplicative primal–dual update with bottleneck step `δ = min c_j / a_j`. -/
private noncomputable def bnStep {n : ℕ} (d : ℕ) (c a x : Fin n → ℝ) : (Fin n → ℝ) × ℝ :=
  let supp := univ.filter fun j : Fin n => 0 < a j
  if h : supp.Nonempty then
    let δ := supp.inf' h fun j => c j / a j
    (fun j => if 0 < a j then (x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ)
              else x j, δ)
  else (x, 0)

open scoped Classical in
/-- Fuel-bounded inner loop raising `∑ j, a j * x j` to at least `1` monotonically. -/
private noncomputable def bnServeAux {n : ℕ} (d : ℕ) (c a : Fin n → ℝ) :
    ℕ → (Fin n → ℝ) → ℝ → (Fin n → ℝ) × ℝ
  | 0, x, yt => (x, yt)
  | fuel + 1, x, yt =>
      if 1 ≤ ∑ j, a j * x j then (x, yt)
      else
        let p := bnStep d c a x
        bnServeAux d c a fuel p.1 (yt + p.2)

/-- Serve one arriving row using iteration budget `⌈log (d / aMin + 1)⌉₊ + 1`. -/
private noncomputable def bnServeRow {n : ℕ} (d : ℕ) (aMin : ℝ) (c a x : Fin n → ℝ) :
    (Fin n → ℝ) × ℝ :=
  bnServeAux d c a (⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1) x 0

/-- Primal vector update performed by `bnSolve` upon receiving a single arriving row `a`. -/
noncomputable def bnUpdate {n : ℕ} (d : ℕ) (aMin : ℝ) (c a x : Fin n → ℝ) : Fin n → ℝ :=
  (bnServeRow d aMin c a x).1

/-- Online primal–dual execution emitting monotone primal states and unscaled dual variables. -/
private noncomputable def bnRunFrom {n : ℕ} (d : ℕ) (aMin : ℝ) (c x : Fin n → ℝ) :
    List (Fin n → ℝ) → List (Fin n → ℝ) × List ℝ
  | [] => ([], [])
  | a :: rs =>
      let step := bnServeRow d aMin c a x
      let rest := bnRunFrom d aMin c step.1 rs
      (step.1 :: rest.1, step.2 :: rest.2)

/-- Final fractional primal solution produced online from `0`. -/
noncomputable def bnSolve {n : ℕ} (d : ℕ) (aMin : ℝ) (c : Fin n → ℝ)
    (rows : List (Fin n → ℝ)) : Fin n → ℝ :=
  (bnRunFrom d aMin c (fun _ => 0) rows).1.getLastD (fun _ => 0)

/-- On the empty arrival list, `bnSolve` outputs the zero vector. -/
theorem bnSolve_nil {n : ℕ} (d : ℕ) (aMin : ℝ) (c : Fin n → ℝ) :
    bnSolve d aMin c [] = fun _ => 0 := by
  rfl

private theorem bnRunFrom_append {n d : ℕ} {aMin : ℝ} {c x : Fin n → ℝ}
    (rows₁ rows₂ : List (Fin n → ℝ)) :
    (bnRunFrom d aMin c x (rows₁ ++ rows₂)).1 =
      (bnRunFrom d aMin c x rows₁).1 ++
        (bnRunFrom d aMin c ((bnRunFrom d aMin c x rows₁).1.getLastD x) rows₂).1 := by
  induction rows₁ generalizing x with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.cons_append, bnRunFrom, List.getLastD_cons]
    rw [ih]

/-- Appending one arriving row advances `bnSolve` by one `bnUpdate` step. -/
theorem bnSolve_append_singleton {n : ℕ} (d : ℕ) (aMin : ℝ) (c : Fin n → ℝ)
    (rows : List (Fin n → ℝ)) (a : Fin n → ℝ) :
    bnSolve d aMin c (rows ++ [a]) = bnUpdate d aMin c a (bnSolve d aMin c rows) := by
  unfold bnSolve bnUpdate
  rw [bnRunFrom_append, List.getLastD_append]
  rfl

section BNAnalysis

variable {n d : ℕ} {aMin : ℝ} {c : Fin n → ℝ}

/-- Exponential primal–dual potential invariant maintained across Buchbinder–Naor updates. -/
private structure BNStateInv (d : ℕ) (aMin : ℝ) (c x z : Fin n → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ x j
  exp_eq : ∀ j, x j + 1 / (d : ℝ) = (1 / (d : ℝ)) * Real.exp (z j / c j)
  dual_le : ∀ j, z j / c j ≤ Real.log ((d : ℝ) / aMin + 1) + 1

/-- Postcondition of one multiplicative `bnStep` update with bottleneck index `j₀`. -/
private structure BNStepSpec (d : ℕ) (aMin : ℝ) (c a x z : Fin n → ℝ)
    (j₀ : Fin n) (p : (Fin n → ℝ) × ℝ) : Prop where
  δ_pos : 0 < p.2
  state : BNStateInv d aMin c p.1 (fun j => z j + a j * p.2)
  cost_le : primalCost c p.1 - primalCost c x ≤ 2 * (Real.exp 1 - 1) * p.2
  bottleneck_grow : p.1 j₀ + 1 / (d : ℝ) = (x j₀ + 1 / (d : ℝ)) * Real.exp 1

/-- Postcondition of the fuel-bounded inner loop `bnServeAux`. -/
private structure BNServeAuxSpec (d : ℕ) (aMin : ℝ) (c a : Fin n → ℝ) (j₀ : Fin n)
    (fuel : ℕ) (x z : Fin n → ℝ) (yt : ℝ) (res : (Fin n → ℝ) × ℝ) : Prop where
  y_ge : yt ≤ res.2
  state : BNStateInv d aMin c res.1 (fun j => z j + a j * (res.2 - yt))
  cost_le : primalCost c res.1 - primalCost c x ≤ 2 * (Real.exp 1 - 1) * (res.2 - yt)
  covered_or_grew : (1 ≤ ∑ j, a j * res.1 j) ∨
    (x j₀ + 1 / (d : ℝ)) * Real.exp (fuel : ℝ) ≤ res.1 j₀ + 1 / (d : ℝ)

/-- Postcondition of `bnServeRow`: coverage, state invariant, and amortized cost bound. -/
private structure BNServeRowSpec (d : ℕ) (aMin : ℝ) (c a x z : Fin n → ℝ)
    (res : (Fin n → ℝ) × ℝ) : Prop where
  y_nonneg : 0 ≤ res.2
  covered : 1 ≤ ∑ j, a j * res.1 j
  state : BNStateInv d aMin c res.1 (fun j => z j + a j * res.2)
  cost_le : primalCost c res.1 - primalCost c x ≤ 2 * (Real.exp 1 - 1) * res.2

private theorem bnRunFrom_snd_length (x : Fin n → ℝ) (rows : List (Fin n → ℝ)) :
    (bnRunFrom d aMin c x rows).2.length = rows.length := by
  induction rows generalizing x with
  | nil => rfl
  | cons a rs ih => simp only [bnRunFrom, List.length_cons, ih]

/-- Indexed dual output of `bnRunFrom`, avoiding repeated length-bound proofs. -/
private noncomputable def bnDualAt (d : ℕ) (aMin : ℝ) (c x : Fin n → ℝ)
    (rows : List (Fin n → ℝ)) (t : Fin rows.length) : ℝ :=
  (bnRunFrom d aMin c x rows).2[t.val]'(t.isLt.trans_eq (bnRunFrom_snd_length x rows).symm)

/-- Postcondition of `bnRunFrom` across a list of valid arriving rows. -/
private structure BNRunSpec (d : ℕ) (aMin : ℝ) (c x z : Fin n → ℝ)
    (rows : List (Fin n → ℝ)) : Prop where
  primalFeasible : IsPrimalFeasible rows ((bnRunFrom d aMin c x rows).1.getLastD x)
  dual_nonneg : ∀ t : Fin rows.length, 0 ≤ bnDualAt d aMin c x rows t
  dual_le : ∀ j, (z j + ∑ t : Fin rows.length, rows[t.val] j * bnDualAt d aMin c x rows t) / c j ≤
    Real.log ((d : ℝ) / aMin + 1) + 1
  cost_le : primalCost c ((bnRunFrom d aMin c x rows).1.getLastD x) - primalCost c x ≤
    2 * (Real.exp 1 - 1) * ∑ t : Fin rows.length, bnDualAt d aMin c x rows t

private theorem bnStep_mono {a x : Fin n → ℝ} (hc : ∀ j, 0 < c j) (hd : 1 ≤ d)
    (hx : ∀ j, 0 ≤ x j) :
    (∀ j, x j ≤ (bnStep d c a x).1 j) ∧ 0 ≤ (bnStep d c a x).2 := by
  classical
  unfold bnStep
  set supp := univ.filter fun j : Fin n => 0 < a j
  by_cases h : supp.Nonempty
  · simp only [h, ↓reduceDIte]
    set δ := supp.inf' h fun j => c j / a j
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff h).mpr fun j hj => div_pos (hc j) (Finset.mem_filter.mp hj).2
    refine ⟨fun j => ?_, hδ_pos.le⟩
    by_cases haj : 0 < a j
    · simp only [haj, ↓reduceIte]
      have harg : 0 ≤ a j * δ / c j := div_nonneg (mul_nonneg haj.le hδ_pos.le) (hc j).le
      have hexp : 1 ≤ Real.exp (a j * δ / c j) := Real.one_le_exp harg
      have hxd : 0 ≤ x j + 1 / (d : ℝ) := add_nonneg (hx j) (by positivity)
      nlinarith
    · simp only [haj, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceDIte, le_refl, implies_true, and_self]

private theorem bnServeAux_mono {a : Fin n → ℝ} (hc : ∀ j, 0 < c j) (hd : 1 ≤ d) :
    ∀ (fuel : ℕ) (x : Fin n → ℝ) (yt : ℝ), (∀ j, 0 ≤ x j) →
      (∀ j, x j ≤ (bnServeAux d c a fuel x yt).1 j) ∧ yt ≤ (bnServeAux d c a fuel x yt).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro x yt _
    exact ⟨fun _ => le_refl _, le_refl _⟩
  | succ fuel ih =>
    intro x yt hx
    unfold bnServeAux
    split_ifs
    · exact ⟨fun _ => le_refl _, le_refl _⟩
    · obtain ⟨hstep_x, hstep_y⟩ := bnStep_mono (a := a) hc hd hx
      obtain ⟨hrest_x, hrest_y⟩ := ih (bnStep d c a x).1 (yt + (bnStep d c a x).2)
        (fun j => le_trans (hx j) (hstep_x j))
      exact ⟨fun j => le_trans (hstep_x j) (hrest_x j), by linarith⟩

private theorem bnRunFrom_last_mono (hc : ∀ j, 0 < c j) (hd : 1 ≤ d) :
    ∀ (rows : List (Fin n → ℝ)) (x : Fin n → ℝ), (∀ j, 0 ≤ x j) →
      ∀ j, x j ≤ (bnRunFrom d aMin c x rows).1.getLastD x j := by
  intro rows
  induction rows with
  | nil =>
    intro x _ _
    exact le_refl _
  | cons a rs ih =>
    intro x hx j
    simp only [bnRunFrom, List.getLastD_cons]
    have h1 := (bnServeAux_mono (a := a) hc hd (⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1) x 0 hx).1
    exact le_trans (h1 j) (ih _ (fun k => le_trans (hx k) (h1 k)) j)

/-- `bnSolve` is coordinatewise monotone as additional rows arrive. -/
theorem bnSolve_mono_append (hc : ∀ j, 0 < c j) (hd : 1 ≤ d)
    (rows₁ rows₂ : List (Fin n → ℝ)) (j : Fin n) :
    bnSolve d aMin c rows₁ j ≤ bnSolve d aMin c (rows₁ ++ rows₂) j := by
  unfold bnSolve
  have hx1 : ∀ k, 0 ≤ (bnRunFrom d aMin c (fun _ => 0) rows₁).1.getLastD (fun _ => 0) k :=
    fun k => bnRunFrom_last_mono hc hd rows₁ (fun _ => 0) (fun _ => le_refl 0) k
  rw [bnRunFrom_append, List.getLastD_append]
  exact bnRunFrom_last_mono (aMin := aMin) hc hd rows₂ _ hx1 j

private theorem bnStep_primalCost_diff_le {δ : ℝ} {a x : Fin n → ℝ}
    (hd : 1 ≤ d) (hc : ∀ j, 0 < c j) (ha : ValidRow d aMin a)
    (hx_nonneg : ∀ j, 0 ≤ x j) (hsum_lt : ∑ j, a j * x j < 1)
    (hδ_pos : 0 < δ) (hδ_le : ∀ j, 0 < a j → a j * δ / c j ≤ 1) :
    primalCost c (fun j => if 0 < a j then
        (x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ) else x j) -
      primalCost c x ≤ 2 * (Real.exp 1 - 1) * δ := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  obtain ⟨_, hcard, hbounds, _⟩ := ha
  set supp := univ.filter fun j : Fin n => 0 < a j
  unfold primalCost
  rw [← Finset.sum_sub_distrib]
  -- Bound each coordinate's primal cost increase by convexity of `exp` on `[0, 1]`.
  have hterm : ∀ j : Fin n,
      c j * (if 0 < a j then (x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ)
        else x j) - c j * x j ≤
      (Real.exp 1 - 1) * δ * (a j * x j + (1 / (d : ℝ)) * a j) := by
    intro j
    by_cases haj : 0 < a j
    · simp only [haj, ↓reduceIte]
      have hdiff : c j * ((x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ)) -
          c j * x j = c j * (x j + 1 / (d : ℝ)) * (Real.exp (a j * δ / c j) - 1) := by ring
      rw [hdiff]
      have hu0 : 0 ≤ a j * δ / c j := div_nonneg (mul_nonneg haj.le hδ_pos.le) (hc j).le
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (sub_nonneg.mpr (hδ_le j haj)) hu0 (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
      have hexp : Real.exp (a j * δ / c j) - 1 ≤ (Real.exp 1 - 1) * (a j * δ / c j) := by
        linarith
      have hcoef : 0 ≤ c j * (x j + 1 / (d : ℝ)) :=
        mul_nonneg (hc j).le (add_nonneg (hx_nonneg j) (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hexp hcoef
      have hsimp : c j * (x j + 1 / (d : ℝ)) * ((Real.exp 1 - 1) * (a j * δ / c j)) =
          (Real.exp 1 - 1) * δ * (a j * x j + (1 / (d : ℝ)) * a j) := by
        have hcj : c j ≠ 0 := (hc j).ne'
        field_simp
      linarith
    · have ha0 : a j = 0 := le_antisymm (not_lt.mp haj) (hbounds j).1
      rw [ite_eq_right haj, ha0, zero_mul, mul_zero, add_zero, sub_self, mul_zero]
  -- Sum over coordinates using `∑ a_j * x_j < 1` and `∑ a_j ≤ |supp| ≤ d`.
  calc
    ∑ j : Fin n, (c j * (if 0 < a j then
          (x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ) else x j) - c j * x j)
        ≤ ∑ j : Fin n, (Real.exp 1 - 1) * δ * (a j * x j + (1 / (d : ℝ)) * a j) :=
      Finset.sum_le_sum fun j _ => hterm j
    _ = (Real.exp 1 - 1) * δ * ((∑ j, a j * x j) + (1 / (d : ℝ)) * ∑ j, a j) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (Real.exp 1 - 1) * δ * (1 + 1) := by
      have hsum_a : ∑ j, a j ≤ (d : ℝ) := by
        calc
          ∑ j, a j = ∑ j ∈ supp, a j := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
            have hnotpos : ¬0 < a j := fun h =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact le_antisymm (not_lt.mp hnotpos) (hbounds j).1
          _ ≤ ∑ _ ∈ supp, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hbounds j).2
          _ = (supp.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (d : ℝ) := by exact_mod_cast hcard
      have hdiv_le : (1 / (d : ℝ)) * ∑ j, a j ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hd_pos]
        exact hsum_a
      have he1 : 0 ≤ (Real.exp 1 - 1) * δ :=
        mul_nonneg (sub_nonneg.mpr (Real.one_le_exp zero_le_one)) hδ_pos.le
      exact mul_le_mul_of_nonneg_left (by linarith) he1
    _ = 2 * (Real.exp 1 - 1) * δ := by ring

private theorem bnStep_dual_bound {δ : ℝ} {a x z : Fin n → ℝ}
    (hd : 1 ≤ d) (haMin : 0 < aMin) (ha : ValidRow d aMin a)
    (hstate : BNStateInv d aMin c x z) (hsum_lt : ∑ j, a j * x j < 1)
    (hδ_le : ∀ j, 0 < a j → a j * δ / c j ≤ 1) (j : Fin n) :
    (z j + a j * δ) / c j ≤ Real.log ((d : ℝ) / aMin + 1) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  obtain ⟨_, _, hbounds, hmin⟩ := ha
  by_cases haj : 0 < a j
  · have hax_lt : a j * x j < 1 := by
      have hle : a j * x j ≤ ∑ k, a k * x k :=
        Finset.single_le_sum (f := fun k => a k * x k)
          (fun k _ => mul_nonneg (hbounds k).1 (hstate.nonneg k)) (Finset.mem_univ j)
      linarith
    have hxj_lt : x j < 1 / aMin := by
      have h1 : aMin * x j ≤ a j * x j :=
        mul_le_mul_of_nonneg_right (hmin j haj) (hstate.nonneg j)
      rw [lt_div_iff₀ haMin]
      linarith
    have hexp_lt : Real.exp (z j / c j) < (d : ℝ) / aMin + 1 := by
      have h1 : (1 / (d : ℝ)) * Real.exp (z j / c j) < 1 / aMin + 1 / (d : ℝ) := by
        rw [← hstate.exp_eq j]
        linarith
      have h2 := mul_lt_mul_of_pos_left h1 hd_pos
      have hL : (d : ℝ) * ((1 / (d : ℝ)) * Real.exp (z j / c j)) = Real.exp (z j / c j) := by
        field_simp
      have hR : (d : ℝ) * (1 / aMin + 1 / (d : ℝ)) = (d : ℝ) / aMin + 1 := by field_simp
      linarith
    have hz_lt : z j / c j < Real.log ((d : ℝ) / aMin + 1) := by real_log [hexp_lt]
    have hinc : a j * δ / c j ≤ 1 := hδ_le j haj
    have hsplit : (z j + a j * δ) / c j = z j / c j + a j * δ / c j := add_div _ _ _
    linarith
  · have ha0 : a j = 0 := le_antisymm (not_lt.mp haj) (hbounds j).1
    simpa only [ha0, zero_mul, add_zero] using hstate.dual_le j

private theorem bnStep_invariants {a x z : Fin n → ℝ}
    (hd : 1 ≤ d) (haMin : 0 < aMin) (hc : ∀ j, 0 < c j) (ha : ValidRow d aMin a)
    {j₀ : Fin n} (hj₀ : 0 < a j₀) (hbot : ∀ j, 0 < a j → c j₀ / a j₀ ≤ c j / a j)
    (hstate : BNStateInv d aMin c x z) (hsum_lt : ∑ j, a j * x j < 1) :
    BNStepSpec d aMin c a x z j₀ (bnStep d c a x) := by
  classical
  have ⟨_, _, hbounds, _⟩ := ha
  -- Identify the bottleneck step size `δ = c j₀ / a j₀`.
  set supp := univ.filter fun j : Fin n => 0 < a j
  have hj₀_mem : j₀ ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
  have hne : supp.Nonempty := ⟨j₀, hj₀_mem⟩
  set δ := supp.inf' hne fun j => c j / a j
  have hδ_eq : δ = c j₀ / a j₀ := le_antisymm
    (Finset.inf'_le (fun k => c k / a k) hj₀_mem)
    (Finset.le_inf' hne _ fun j hj => hbot j (Finset.mem_filter.mp hj).2)
  have hδ_pos : 0 < δ := by
    rw [hδ_eq]
    exact div_pos (hc j₀) hj₀
  have hδ_le : ∀ j, 0 < a j → a j * δ / c j ≤ 1 := fun j haj => by
    have hle : δ ≤ c j / a j := by
      rw [hδ_eq]
      exact hbot j haj
    rw [div_le_one (hc j)]
    exact (le_div_iff₀ haj).mp hle |> fun h => by linarith
  have hp_eq : bnStep d c a x =
      (fun j => if 0 < a j then (x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ)
        else x j, δ) := by
    unfold bnStep
    simp only [supp, hne, ↓reduceDIte, δ]
  rw [hp_eq]
  have hx'_nonneg : ∀ j, 0 ≤ (if 0 < a j then
      (x j + 1 / (d : ℝ)) * Real.exp (a j * δ / c j) - 1 / (d : ℝ) else x j) := fun j => by
    have hm := (bnStep_mono (a := a) hc hd hstate.nonneg).1 j
    rw [hp_eq] at hm
    exact le_trans (hstate.nonneg j) hm
  -- Verify the exponential state invariant, amortized cost bound, and bottleneck factor `e`.
  refine ⟨hδ_pos, ⟨hx'_nonneg, ?_, bnStep_dual_bound hd haMin ha hstate hsum_lt hδ_le⟩,
    bnStep_primalCost_diff_le hd hc ha hstate.nonneg hsum_lt hδ_pos hδ_le, ?_⟩
  · intro j
    by_cases haj : 0 < a j
    · simp only [haj, ↓reduceIte, sub_add_cancel, hstate.exp_eq j, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · have ha0 : a j = 0 := le_antisymm (not_lt.mp haj) (hbounds j).1
      dsimp only
      rw [ite_eq_right haj, ha0, zero_mul, add_zero]
      exact hstate.exp_eq j
  · have hratio : a j₀ * δ / c j₀ = 1 := by
      rw [hδ_eq]
      have ha0 : a j₀ ≠ 0 := hj₀.ne'
      have hc0 : c j₀ ≠ 0 := (hc j₀).ne'
      field_simp
    simp only [hj₀, ↓reduceIte, hratio, sub_add_cancel]

private theorem bnServeAux_invariants {a : Fin n → ℝ}
    (hd : 1 ≤ d) (haMin : 0 < aMin) (hc : ∀ j, 0 < c j) (ha : ValidRow d aMin a)
    {j₀ : Fin n} (hj₀ : 0 < a j₀) (hbot : ∀ j, 0 < a j → c j₀ / a j₀ ≤ c j / a j) :
    ∀ (fuel : ℕ) (x z : Fin n → ℝ) (yt : ℝ), BNStateInv d aMin c x z →
      BNServeAuxSpec d aMin c a j₀ fuel x z yt (bnServeAux d c a fuel x yt) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x z yt hstate
    refine ⟨le_refl _, ⟨hstate.nonneg,
      fun j => by simpa only [bnServeAux, sub_self, mul_zero, add_zero] using hstate.exp_eq j,
      fun j => by simpa only [bnServeAux, sub_self, mul_zero, add_zero] using hstate.dual_le j⟩,
      by simp only [bnServeAux, sub_self, mul_zero, le_refl],
      Or.inr (by simp only [bnServeAux, Nat.cast_zero, Real.exp_zero, mul_one, le_refl])⟩
  | succ fuel ih =>
    intro x z yt hstate
    unfold bnServeAux
    by_cases hcov : 1 ≤ ∑ j, a j * x j
    · rw [ite_eq_left hcov]
      refine ⟨le_refl _, ⟨hstate.nonneg,
        fun j => by simpa only [sub_self, mul_zero, add_zero] using hstate.exp_eq j,
        fun j => by simpa only [sub_self, mul_zero, add_zero] using hstate.dual_le j⟩,
        by simp only [sub_self, mul_zero, le_refl], Or.inl hcov⟩
    · rw [ite_eq_right hcov]
      have hstep := bnStep_invariants hd haMin hc ha hj₀ hbot hstate (not_le.mp hcov)
      set p := bnStep d c a x
      set z1 : Fin n → ℝ := fun j => z j + a j * p.2
      have hrest := ih p.1 z1 (yt + p.2) hstep.state
      have hshift : ∀ j, z1 j + a j * ((bnServeAux d c a fuel p.1 (yt + p.2)).2 - (yt + p.2)) =
          z j + a j * ((bnServeAux d c a fuel p.1 (yt + p.2)).2 - yt) := fun j => by
        simp only [z1]
        ring
      refine ⟨by linarith [hstep.δ_pos, hrest.y_ge],
        ⟨hrest.state.nonneg,
          fun j => (hshift j).symm ▸ hrest.state.exp_eq j,
          fun j => (hshift j).symm ▸ hrest.state.dual_le j⟩,
        by linarith [hstep.cost_le, hrest.cost_le], ?_⟩
      rcases hrest.covered_or_grew with hok | hgrow2
      · exact Or.inl hok
      · right
        calc
          (x j₀ + 1 / (d : ℝ)) * Real.exp ((fuel + 1 : ℕ) : ℝ)
              = (x j₀ + 1 / (d : ℝ)) * (Real.exp 1 * Real.exp (fuel : ℝ)) := by
                push_cast
                rw [add_comm (fuel : ℝ) 1, Real.exp_add]
          _ = ((x j₀ + 1 / (d : ℝ)) * Real.exp 1) * Real.exp (fuel : ℝ) := by ring
          _ = (p.1 j₀ + 1 / (d : ℝ)) * Real.exp (fuel : ℝ) := by rw [← hstep.bottleneck_grow]
          _ ≤ (bnServeAux d c a fuel p.1 (yt + p.2)).1 j₀ + 1 / (d : ℝ) := hgrow2

private theorem bnServeRow_invariants {a x z : Fin n → ℝ}
    (hd : 1 ≤ d) (haMin : 0 < aMin) (hc : ∀ j, 0 < c j) (ha : ValidRow d aMin a)
    (hstate : BNStateInv d aMin c x z) :
    BNServeRowSpec d aMin c a x z (bnServeRow d aMin c a x) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have ⟨⟨j1, hj1⟩, _, hbounds, hmin⟩ := ha
  -- Pick a bottleneck coordinate `j₀` minimizing `c j / a j` over the positive support of `a`.
  set supp := univ.filter fun j : Fin n => 0 < a j
  have hne : supp.Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩⟩
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hne fun j => c j / a j
  have hj₀ : 0 < a j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hbot : ∀ j, 0 < a j → c j₀ / a j₀ ≤ c j / a j := fun j hj => by
    rw [← hj₀_eq]
    exact Finset.inf'_le (fun k => c k / a k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  unfold bnServeRow
  set fuel := ⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ + 1
  have haux := bnServeAux_invariants hd haMin hc ha hj₀ hbot fuel x z 0 hstate
  have hstate' : BNStateInv d aMin c (bnServeAux d c a fuel x 0).1
      (fun j => z j + a j * (bnServeAux d c a fuel x 0).2) := by
    simpa only [sub_zero] using haux.state
  refine ⟨haux.y_ge, ?_, hstate', by simpa only [sub_zero] using haux.cost_le⟩
  -- Either the loop stopped early with coverage, or `j₀` alone grew past `1 / aMin`.
  rcases haux.covered_or_grew with hok | hgrow
  · exact hok
  · have hlog_le : Real.log ((d : ℝ) / aMin + 1) ≤ (fuel : ℝ) := by
      have h1 : Real.log ((d : ℝ) / aMin + 1) ≤ (⌈Real.log ((d : ℝ) / aMin + 1)⌉₊ : ℝ) :=
        Nat.le_ceil _
      simp only [fuel]
      cast_linarith
    have hexp_ge : (d : ℝ) / aMin + 1 ≤ Real.exp (fuel : ℝ) := by
      calc
        (d : ℝ) / aMin + 1 = Real.exp (Real.log ((d : ℝ) / aMin + 1)) :=
          (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (fuel : ℝ) := Real.exp_le_exp.mpr hlog_le
    have hx_ge : 1 / aMin ≤ (bnServeAux d c a fuel x 0).1 j₀ := by
      have h1 : (1 / (d : ℝ)) * ((d : ℝ) / aMin + 1) ≤
          (x j₀ + 1 / (d : ℝ)) * Real.exp (fuel : ℝ) := by
        have hxd : 1 / (d : ℝ) ≤ x j₀ + 1 / (d : ℝ) := by linarith [hstate.nonneg j₀]
        have hxd_nn : 0 ≤ x j₀ + 1 / (d : ℝ) := by
          have : (0 : ℝ) < 1 / (d : ℝ) := by positivity
          linarith [hstate.nonneg j₀]
        exact mul_le_mul hxd hexp_ge (by positivity) hxd_nn
      have hL : (1 / (d : ℝ)) * ((d : ℝ) / aMin + 1) = 1 / aMin + 1 / (d : ℝ) := by field_simp
      linarith
    have hterm : 1 ≤ a j₀ * (bnServeAux d c a fuel x 0).1 j₀ := by
      calc
        (1 : ℝ) = aMin * (1 / aMin) := by field_simp
        _ ≤ a j₀ * (bnServeAux d c a fuel x 0).1 j₀ :=
          mul_le_mul (hmin j₀ hj₀) hx_ge (by positivity) (hbounds j₀).1
    exact le_trans hterm (Finset.single_le_sum
      (f := fun k => a k * (bnServeAux d c a fuel x 0).1 k)
      (fun k _ => mul_nonneg (hbounds k).1 (hstate'.nonneg k)) (Finset.mem_univ j₀))

private theorem bnRunFrom_invariants (hd : 1 ≤ d) (haMin : 0 < aMin) (hc : ∀ j, 0 < c j) :
    ∀ (rows : List (Fin n → ℝ)) (x z : Fin n → ℝ),
      (∀ a ∈ rows, ValidRow d aMin a) →
      BNStateInv d aMin c x z →
      BNRunSpec d aMin c x z rows := by
  intro rows
  induction rows with
  | nil =>
    intro x z _ hstate
    exact ⟨⟨hstate.nonneg, fun _ h => absurd h List.not_mem_nil⟩, fun t => t.elim0,
      fun j => by simpa only [List.length_nil, Fin.sum_univ_zero, add_zero] using hstate.dual_le j,
      by simp only [bnRunFrom, List.getLastD_nil, sub_self, List.length_nil, Fin.sum_univ_zero,
        mul_zero, le_refl]⟩
  | cons a rs ih =>
    intro x z hrows hstate
    have ha : ValidRow d aMin a := hrows a List.mem_cons_self
    have ⟨_, _, hbounds, _⟩ := ha
    have hrs : ∀ b ∈ rs, ValidRow d aMin b := fun b hb => hrows b (List.mem_cons_of_mem a hb)
    have hstep := bnServeRow_invariants hd haMin hc ha hstate
    set step := bnServeRow d aMin c a x
    set z1 : Fin n → ℝ := fun j => z j + a j * step.2
    have hrest := ih step.1 z1 hrs hstep.state
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [bnRunFrom, List.getLastD_cons]
      refine ⟨hrest.primalFeasible.1, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbrs
      · have hmono := bnRunFrom_last_mono (aMin := aMin) hc hd rs step.1 hstep.state.nonneg
        exact le_trans hstep.covered (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hmono j) (hbounds j).1)
      · exact hrest.primalFeasible.2 b hbrs
    · intro t
      cases t using Fin.cases with
      | zero =>
        simpa only [bnDualAt, bnRunFrom, Fin.val_zero, List.getElem_cons_zero] using hstep.y_nonneg
      | succ t' =>
        simpa only [bnDualAt, bnRunFrom, Fin.val_succ, List.getElem_cons_succ] using
          hrest.dual_nonneg t'
    · intro j
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [bnDualAt, bnRunFrom, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, ← add_assoc]
      exact hrest.dual_le j
    · simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [bnDualAt, bnRunFrom, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, List.getLastD_cons]
      have hcost_rest := hrest.cost_le
      simp only [bnDualAt] at hcost_rest
      linarith [hstep.cost_le, hcost_rest]

/-- **Buchbinder–Naor online primal–dual covering (`[BuchbinderNaor2009]`):** primal feasibility
and scaled dual certificate establishing the competitive ratio
`2 (e - 1) (log (d / aMin + 1) + 1)`. -/
theorem bnSolve_feasible_and_dual_bound {rows : List (Fin n → ℝ)}
    (hd : 1 ≤ d) (haMin : 0 < aMin) (hc : ∀ j, 0 < c j)
    (hrows : ∀ a ∈ rows, ValidRow d aMin a) :
    IsPrimalFeasible rows (bnSolve d aMin c rows) ∧
      ∃ yScaled : Fin rows.length → ℝ, IsDualFeasible rows c yScaled ∧
        primalCost c (bnSolve d aMin c rows) ≤
          2 * (Real.exp 1 - 1) * (Real.log ((d : ℝ) / aMin + 1) + 1) * dualObj yScaled := by
  have hd_div : (0 : ℝ) < (d : ℝ) / aMin := by positivity
  have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) / aMin + 1) := Real.log_nonneg (by linarith)
  have hL_pos : 0 < Real.log ((d : ℝ) / aMin + 1) + 1 := by linarith
  have hinit : BNStateInv d aMin c (fun _ => 0) (fun _ => 0) :=
    { nonneg := fun _ => le_refl 0
      exp_eq := fun _ => by simp only [zero_div, Real.exp_zero, mul_one, zero_add]
      dual_le := fun _ => by
        simp only [zero_div]
        linarith }
  have hrun := bnRunFrom_invariants hd haMin hc rows (fun _ => 0) (fun _ => 0) hrows hinit
  have hcost : primalCost c (bnSolve d aMin c rows) ≤
      2 * (Real.exp 1 - 1) * ∑ t : Fin rows.length, bnDualAt d aMin c (fun _ => 0) rows t := by
    have hcost0 : primalCost c (fun _ => 0) = 0 := by
      simp only [primalCost, mul_zero, Finset.sum_const_zero]
    have h := hrun.cost_le
    rw [hcost0, sub_zero] at h
    exact h
  -- Scale the unscaled dual variables by `L = log (d / aMin + 1) + 1` to obtain dual feasibility.
  set L := Real.log ((d : ℝ) / aMin + 1) + 1
  let yScaled : Fin rows.length → ℝ := fun t => bnDualAt d aMin c (fun _ => 0) rows t / L
  refine ⟨hrun.primalFeasible, yScaled,
    ⟨fun t => div_nonneg (hrun.dual_nonneg t) hL_pos.le, fun j => ?_⟩, ?_⟩
  · have hzj := hrun.dual_le j
    simp only [zero_add] at hzj
    have hmul : (∑ t : Fin rows.length,
        rows[t.val] j * bnDualAt d aMin c (fun _ => 0) rows t) ≤ c j * L :=
      (div_le_iff₀ (hc j)).mp hzj |> fun h => by linarith
    have hfactor : (∑ t : Fin rows.length, rows[t.val] j * yScaled t) =
        (∑ t : Fin rows.length,
          rows[t.val] j * bnDualAt d aMin c (fun _ => 0) rows t) / L := by
      simp only [yScaled, mul_div_assoc, Finset.sum_div]
    rw [hfactor, div_le_iff₀ hL_pos]
    exact hmul
  · have hdual : dualObj yScaled =
        (∑ t : Fin rows.length, bnDualAt d aMin c (fun _ => 0) rows t) / L := by
      simp only [dualObj, yScaled, Finset.sum_div]
    rw [hdual]
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hcancel : 2 * (Real.exp 1 - 1) * L *
        ((∑ t : Fin rows.length, bnDualAt d aMin c (fun _ => 0) rows t) / L) =
        2 * (Real.exp 1 - 1) *
          ∑ t : Fin rows.length, bnDualAt d aMin c (fun _ => 0) rows t := by
      field_simp
    rw [hcancel]
    exact hcost

/-- **Buchbinder–Naor competitive ratio against every feasible fractional solution**. -/
theorem bnSolve_primalCost_le {xStar : Fin n → ℝ} {rows : List (Fin n → ℝ)}
    (hd : 1 ≤ d) (haMin : 0 < aMin) (hc : ∀ j, 0 < c j)
    (hrows : ∀ a ∈ rows, ValidRow d aMin a) (hfeas : IsPrimalFeasible rows xStar) :
    primalCost c (bnSolve d aMin c rows) ≤
      2 * (Real.exp 1 - 1) * (Real.log ((d : ℝ) / aMin + 1) + 1) * primalCost c xStar := by
  obtain ⟨_, yScaled, hdual, hbound⟩ := bnSolve_feasible_and_dual_bound hd haMin hc hrows
  have hd_div : (0 : ℝ) < (d : ℝ) / aMin := by positivity
  have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) / aMin + 1) := Real.log_nonneg (by linarith)
  have hcoef : 0 ≤ 2 * (Real.exp 1 - 1) * (Real.log ((d : ℝ) / aMin + 1) + 1) := by
    have he1 : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
    nlinarith
  exact le_trans hbound (mul_le_mul_of_nonneg_left (dualObj_le_primalCost hfeas hdual) hcoef)

end BNAnalysis

/-! ### 3. `aMin`-Free Truncated Covering Compiler -/

open scoped Classical in
/-- Zero out row entries strictly below threshold `τ`. -/
private noncomputable def truncRow {n : ℕ} (τ : ℝ) (a : Fin n → ℝ) (j : Fin n) : ℝ :=
  if τ ≤ a j then a j else 0

/-- **`aMin`-free truncated online fractional covering compiler:** truncates small row entries
below `1 / (2 d)` and runs unconstrained (`x ≥ 0`, not box-clamped to `x ≤ 1`) `bnSolve`,
giving an `aMin`-free feasible cover benchmarked against `[0, 1]`-bounded optima `xStar ≤ 1`. -/
noncomputable def bnSolveTruncated {n : ℕ} (d : ℕ) (c : Fin n → ℝ)
    (rows : List (Fin n → ℝ)) : Fin n → ℝ :=
  bnSolve d (1 / (2 * (d : ℝ))) c (rows.map (truncRow (1 / (2 * (d : ℝ)))))

section Truncated

variable {n d : ℕ} {a xStar : Fin n → ℝ}

open scoped Classical in
private theorem truncated_row_half_cover (hd : 1 ≤ d)
    (hcard : #{j : Fin n | 0 < a j} ≤ d) (hbounds : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hcov : 1 ≤ ∑ j, a j * xStar j) (hbox : ∀ j, xStar j ≤ 1) :
    (1 / 2 : ℝ) ≤ ∑ j, truncRow (1 / (2 * (d : ℝ))) a j * xStar j := by
  set τ : ℝ := 1 / (2 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hτ_pos : 0 < τ := by positivity
  have hsmall : ∑ j, (a j - truncRow τ a j) * xStar j ≤ 1 / 2 := by
    set supp := univ.filter fun j : Fin n => 0 < a j
    have hsub : ∑ j, (a j - truncRow τ a j) * xStar j =
        ∑ j ∈ supp, (a j - truncRow τ a j) * xStar j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
      have ha0 : a j = 0 := le_antisymm (not_lt.mp fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hbounds j).1
      simp only [truncRow, ha0, not_le.mpr hτ_pos, ↓reduceIte, sub_self, zero_mul]
    rw [hsub]
    calc
      ∑ j ∈ supp, (a j - truncRow τ a j) * xStar j ≤ ∑ _ ∈ supp, τ := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hge : τ ≤ a j
        · simp only [truncRow, hge, ↓reduceIte, sub_self, zero_mul, hτ_pos.le]
        · simp only [truncRow, hge, ↓reduceIte, sub_zero]
          exact le_trans (mul_le_of_le_one_right (hbounds j).1 (hbox j))
            (le_of_lt (not_le.mp hge))
      _ = (supp.card : ℝ) * τ := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hτ_pos.le
      _ = 1 / 2 := by
        simp only [τ]
        field_simp
  have hsplit : ∑ j, a j * xStar j =
      (∑ j, truncRow τ a j * xStar j) + ∑ j, (a j - truncRow τ a j) * xStar j := by
    sum_ring
  linarith

open scoped Classical in
private theorem truncated_row_valid {τ : ℝ}
    (hcard : #{j : Fin n | 0 < a j} ≤ d) (hbounds : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hhalf : (1 / 2 : ℝ) ≤ ∑ j, truncRow τ a j * xStar j) :
    ValidRow d τ (truncRow τ a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hzero : ∑ j, truncRow τ a j * xStar j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hge0 : 0 ≤ truncRow τ a j := by
        simp only [truncRow]
        split_ifs
        · exact (hbounds j).1
        · exact le_refl 0
      rw [le_antisymm (hno j) hge0, zero_mul]
    linarith
  · refine le_trans (Finset.card_le_card fun j hj => ?_) hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simp only [truncRow] at hj
    split_ifs at hj
    · exact hj
    · exact absurd hj (lt_irrefl _)
  · intro j
    simp only [truncRow]
    split_ifs
    · exact hbounds j
    · exact ⟨le_refl 0, zero_le_one⟩
  · intro j hj
    simp only [truncRow] at hj ⊢
    split_ifs at hj with hge
    · simp only [hge, ↓reduceIte]
    · exact absurd hj (lt_irrefl _)

end Truncated

open scoped Classical in
/-- Feasibility (unconstrained `x ≥ 0`) and competitive guarantee of `bnSolveTruncated` against
any `[0, 1]`-bounded feasible optimum `xStar ≤ 1`. -/
theorem bnSolveTruncated_primalCost_le {n d : ℕ} {c xStar : Fin n → ℝ} {rows : List (Fin n → ℝ)}
    (hd : 1 ≤ d) (hc : ∀ j, 0 < c j)
    (hrows : ∀ a ∈ rows, #{j : Fin n | 0 < a j} ≤ d ∧ ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hfeas : IsPrimalFeasible rows xStar) (hbox : ∀ j, xStar j ≤ 1) :
    IsPrimalFeasible rows (bnSolveTruncated d c rows) ∧
      primalCost c (bnSolveTruncated d c rows) ≤
        4 * (Real.exp 1 - 1) * (Real.log (2 * (d : ℝ) ^ 2 + 1) + 1) *
          primalCost c xStar := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set τ : ℝ := 1 / (2 * (d : ℝ))
  have hτ_pos : 0 < τ := by positivity
  set rows' := rows.map (truncRow τ)
  -- Truncation preserves at least half of each row's coverage, so `2 * xStar` is feasible.
  have hhalf : ∀ a ∈ rows, (1 / 2 : ℝ) ≤ ∑ j, truncRow τ a j * xStar j := fun a ha =>
    truncated_row_half_cover hd (hrows a ha).1 (hrows a ha).2 (hfeas.2 a ha) hbox
  have hrows' : ∀ a' ∈ rows', ValidRow d τ a' := by
    intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    exact truncated_row_valid (hrows a ha).1 (hrows a ha).2 (hhalf a ha)
  have hfeas' : IsPrimalFeasible rows' (fun j => 2 * xStar j) := by
    refine ⟨fun j => by linarith [hfeas.1 j], fun a' ha' => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    have hmul : ∑ j, truncRow τ a j * (2 * xStar j) = 2 * ∑ j, truncRow τ a j * xStar j := by
      sum_ring
    linarith [hhalf a ha]
  obtain ⟨⟨hx_nonneg, hcov'⟩, _⟩ := bnSolve_feasible_and_dual_bound hd hτ_pos hc hrows'
  have hbound := bnSolve_primalCost_le hd hτ_pos hc hrows' hfeas'
  -- Lift feasibility back to original rows and simplify the competitive ratio constant.
  refine ⟨⟨hx_nonneg, fun a ha => ?_⟩, ?_⟩
  · refine le_trans (hcov' (truncRow τ a) (List.mem_map_of_mem ha))
      (Finset.sum_le_sum fun j _ => ?_)
    have hle : truncRow τ a j ≤ a j := by
      simp only [truncRow]
      split_ifs
      · exact le_refl _
      · exact ((hrows a ha).2 j).1
    exact mul_le_mul_of_nonneg_right hle (hx_nonneg j)
  · have harg : (d : ℝ) / τ + 1 = 2 * (d : ℝ) ^ 2 + 1 := by
      simp only [τ]
      field_simp
    have hcost2 : primalCost c (fun j => 2 * xStar j) = 2 * primalCost c xStar := by
      sum_ring [primalCost]
    rw [harg, hcost2] at hbound
    change primalCost c (bnSolve d τ c rows') ≤ _
    linarith

end Cslib.Algorithms.Online.PrimalDualCovering
