/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Foundations.Quantum.Measurement.ReadoutOverlap

/-!
# Weighted quantum adversary method

A weighted adversary scheme (`Cslib.Quantum.WeightScheme`) on inputs `ι → α` attaches nonnegative
pair weights `w(x, y)` to a relation `R` of input pairs and nonnegative coordinate weights
`u(x, y, i)` and `v(x, y, i)` satisfying `w(x, y)² ≤ u(x, y, i) · v(x, y, i)` whenever `xᵢ ≠ yᵢ`
[Ambainis2006], Section 3.3, Definitions 1–3; [Zhang2005], Definition 1.

From the endpoint weights `wtFst x = ∑_{(x, y) ∈ R} w(x, y)` and
`wtSnd y = ∑_{(x, y) ∈ R} w(x, y)` and coordinate loads `loadFst x i` and `loadSnd y i`,
specializing the balanced value-query adversary inequality
`Cslib.Quantum.one_sub_mul_sum_le_two_mul_sqrt_of_sq_le_value` yields both arbitrary unitary
value-oracle bounds (`runValue`) and their `phaseStep` bit-query specializations (`run`):

* **Weighted adversary bound** [Ambainis2006], Section 4.1, Lemma 1: if `loadFst x i ≤ vA · wtFst x`
  and `loadSnd y i ≤ vB · wtSnd y` for all endpoints and coordinates, then
  `(1 - δ) ∑_{(x, y) ∈ R} w(x, y) ≤ 2 T √(vA · vB) ∑_{(x, y) ∈ R} w(x, y)`
  (`Cslib.Quantum.WeightScheme.one_sub_mul_sum_le_value` and
  `Cslib.Quantum.WeightScheme.one_sub_mul_sum_le`).
* **Ratio form** [Zhang2005], Theorem 3 (`Alb₃`): if `0 < ∑_{(x, y) ∈ R} w(x, y)`,
  `mA · loadFst x i ≤ wtFst x`, and `mB · loadSnd y i ≤ wtSnd y`, then
  `(1 - δ) √(mA · mB) ≤ 2 T` (`Cslib.Quantum.WeightScheme.one_sub_mul_sqrt_le_of_load_le_value`
  and `Cslib.Quantum.WeightScheme.one_sub_mul_sqrt_le_of_load_le`).
* **Subsumption of unweighted bounds** [Zhang2005], Theorem 5 (`Alb₂ ≤ Alb₃`): every unweighted
  counting instance `(R, m, m', L)` embeds via `Cslib.Quantum.WeightScheme.ofUnweighted`.

## Main definitions

* `Cslib.Quantum.WeightScheme`: a weighted adversary scheme on `ι → α`.
* `Cslib.Quantum.WeightScheme.weightSum`, `Cslib.Quantum.WeightScheme.wtFst`,
  `Cslib.Quantum.WeightScheme.wtSnd`: pair-weight sums.
* `Cslib.Quantum.WeightScheme.loadFst`, `Cslib.Quantum.WeightScheme.loadSnd`: coordinate loads.
* `Cslib.Quantum.WeightScheme.ofUnweighted`: weight scheme induced by unweighted counts.

## Main results

* `Cslib.Quantum.WeightScheme.one_sub_mul_sum_le_value`,
  `Cslib.Quantum.WeightScheme.one_sub_mul_sum_le`, and
  `Cslib.Quantum.WeightScheme.one_sub_two_mul_sqrt_mul_sum_le`: Ambainis's weighted adversary bound.
* `Cslib.Quantum.WeightScheme.one_sub_mul_sqrt_le_of_load_le_value`,
  `Cslib.Quantum.WeightScheme.one_sub_two_mul_sqrt_mul_sqrt_le_of_load_le_value`,
  `Cslib.Quantum.WeightScheme.one_sub_mul_sqrt_le_of_load_le`, and
  `Cslib.Quantum.WeightScheme.one_sub_two_mul_sqrt_mul_sqrt_le_of_load_le`: Zhang's ratio form.
* `Cslib.Quantum.WeightScheme.ofUnweighted`, `Cslib.Quantum.WeightScheme.ofUnweighted_wtFst`,
  `Cslib.Quantum.WeightScheme.ofUnweighted_wtSnd`,
  `Cslib.Quantum.WeightScheme.ofUnweighted_loadFst_le`,
  `Cslib.Quantum.WeightScheme.ofUnweighted_loadSnd_le`: unweighted-to-weighted embedding
  (`Alb₂ ≤ Alb₃`).

## References

* [A. Ambainis, *Polynomial degree vs. quantum query complexity*][Ambainis2006]
* [S. Zhang, *On the power of Ambainis lower bounds*][Zhang2005]
-/

public section

namespace Cslib.Quantum

open Finset

/-- A weighted adversary scheme on inputs `ι → α` ([Ambainis2006], Section 3.3, Definition 1;
[Zhang2005], Definition 1): nonnegative pair weights `w` on `R` and coordinate weights `u, v`
satisfying `w(x, y)² ≤ u(x, y, i) · v(x, y, i)` whenever `(x, y) ∈ R` and `xᵢ ≠ yᵢ`. -/
@[ext] structure WeightScheme (ι α : Type*) where
  /-- The relation of input pairs. -/
  R : Finset ((ι → α) × (ι → α))
  /-- Nonnegative pair weights on `R`. -/
  w : (ι → α) × (ι → α) → ℝ
  /-- First-endpoint coordinate weights. -/
  u : (ι → α) × (ι → α) → ι → ℝ
  /-- Second-endpoint coordinate weights. -/
  v : (ι → α) × (ι → α) → ι → ℝ
  /-- Pair weights are nonnegative on `R`. -/
  w_nonneg : ∀ p ∈ R, 0 ≤ w p
  /-- First-endpoint coordinate weights are nonnegative on differing pairs. -/
  u_nonneg : ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i → 0 ≤ u p i
  /-- Second-endpoint coordinate weights are nonnegative on differing pairs. -/
  v_nonneg : ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i → 0 ≤ v p i
  /-- Splitting inequality `w(p)² ≤ u(p, i) · v(p, i)` on differing pairs. -/
  sq_le : ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i → w p ^ 2 ≤ u p i * v p i

namespace WeightScheme

variable {ι α V W : Type*}

/-- Total pair weight of a weight scheme. -/
@[expose] def weightSum (S : WeightScheme ι α) : ℝ := ∑ p ∈ S.R, S.w p

/-- Total weight `wt(x)` of pairs in `R` with first endpoint `x`. -/
@[expose] noncomputable def wtFst [DecidableEq (ι → α)] (S : WeightScheme ι α) (x : ι → α) : ℝ :=
  ∑ p ∈ S.R with p.1 = x, S.w p

/-- Total weight `wt(y)` of pairs in `R` with second endpoint `y`. -/
@[expose] noncomputable def wtSnd [DecidableEq (ι → α)] (S : WeightScheme ι α) (y : ι → α) : ℝ :=
  ∑ p ∈ S.R with p.2 = y, S.w p

/-- Coordinate load `v(x, i)` of coordinate `i` at first endpoint `x`. -/
@[expose] noncomputable def loadFst [DecidableEq α] [DecidableEq (ι → α)]
    (S : WeightScheme ι α) (x : ι → α) (i : ι) : ℝ :=
  ∑ p ∈ S.R with p.1 i ≠ p.2 i ∧ p.1 = x, S.u p i

/-- Coordinate load `v(y, i)` of coordinate `i` at second endpoint `y`. -/
@[expose] noncomputable def loadSnd [DecidableEq α] [DecidableEq (ι → α)]
    (S : WeightScheme ι α) (y : ι → α) (i : ι) : ℝ :=
  ∑ p ∈ S.R with p.1 i ≠ p.2 i ∧ p.2 = y, S.v p i

theorem weightSum_nonneg (S : WeightScheme ι α) : 0 ≤ S.weightSum :=
  sum_nonneg S.w_nonneg

theorem wtFst_nonneg [DecidableEq (ι → α)] (S : WeightScheme ι α) (x : ι → α) : 0 ≤ S.wtFst x :=
  sum_nonneg fun p hp => S.w_nonneg p (mem_filter.1 hp).1

theorem wtSnd_nonneg [DecidableEq (ι → α)] (S : WeightScheme ι α) (y : ι → α) : 0 ≤ S.wtSnd y :=
  sum_nonneg fun p hp => S.w_nonneg p (mem_filter.1 hp).1

theorem loadFst_nonneg [DecidableEq α] [DecidableEq (ι → α)]
    (S : WeightScheme ι α) (x : ι → α) (i : ι) : 0 ≤ S.loadFst x i :=
  sum_nonneg fun p hp => S.u_nonneg p (mem_filter.1 hp).1 i (mem_filter.1 hp).2.1

theorem loadSnd_nonneg [DecidableEq α] [DecidableEq (ι → α)]
    (S : WeightScheme ι α) (y : ι → α) (i : ι) : 0 ≤ S.loadSnd y i :=
  sum_nonneg fun p hp => S.v_nonneg p (mem_filter.1 hp).1 i (mem_filter.1 hp).2.1

theorem sum_wtFst_eq_weightSum [DecidableEq (ι → α)] (S : WeightScheme ι α) :
    ∑ x ∈ S.R.image Prod.fst, S.wtFst x = S.weightSum :=
  Finset.sum_fiberwise_of_maps_to (s := S.R) (g := Prod.fst)
    (t := S.R.image Prod.fst) (f := S.w) (fun _ h => mem_image_of_mem _ h)

theorem sum_wtSnd_eq_weightSum [DecidableEq (ι → α)] (S : WeightScheme ι α) :
    ∑ y ∈ S.R.image Prod.snd, S.wtSnd y = S.weightSum :=
  Finset.sum_fiberwise_of_maps_to (s := S.R) (g := Prod.snd)
    (t := S.R.image Prod.snd) (f := S.w) (fun _ h => mem_image_of_mem _ h)

/-- **Weighted quantum adversary bound for value-query algorithms** ([Ambainis2006], Section 4.1,
Lemma 1, lifted to arbitrary unitary value oracles `step`): if `T` value queries leave every
related pair with state overlap at most `δ`, and the coordinate loads satisfy
`loadFst x i ≤ vA · wtFst x` and `loadSnd y i ≤ vB · wtSnd y`, then
`(1 - δ) ∑_{(x, y) ∈ R} w(x, y) ≤ 2 T √(vA · vB) ∑_{(x, y) ∈ R} w(x, y)`. -/
theorem one_sub_mul_sum_le_value [Fintype ι] [Fintype V] [Fintype W] [DecidableEq α]
    (S : WeightScheme ι α)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) {δ : ℝ}
    (hδ : ∀ p ∈ S.R, ‖inner ℂ (runValue step U ψ₀ p.1 T) (runValue step U ψ₀ p.2 T)‖ ≤ δ)
    {vA vB : ℝ} (hvA : 0 ≤ vA) (hvB : 0 ≤ vB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, S.loadFst x i ≤ vA * S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, S.loadSnd y i ≤ vB * S.wtSnd y) :
    (1 - δ) * S.weightSum ≤ 2 * T * √(vA * vB) * S.weightSum := by
  have hbal := one_sub_mul_sum_le_two_mul_sqrt_of_sq_le_value step U hψ₀ T S.R S.w hδ
    S.u S.v (fun x => vA * S.wtFst x) (fun y => vB * S.wtSnd y)
    S.w_nonneg S.u_nonneg S.v_nonneg S.sq_le hA hB
  rw [← mul_sum, ← mul_sum, S.sum_wtFst_eq_weightSum, S.sum_wtSnd_eq_weightSum] at hbal
  calc (1 - δ) * S.weightSum
      ≤ 2 * T * √(vA * S.weightSum * (vB * S.weightSum)) := hbal
    _ = 2 * T * √(vA * vB) * S.weightSum := by
        rw [show vA * S.weightSum * (vB * S.weightSum) =
              (vA * vB) * (S.weightSum * S.weightSum) by ring,
          Real.sqrt_mul (mul_nonneg hvA hvB), Real.sqrt_mul_self S.weightSum_nonneg]
        ring

/-- **Weighted quantum adversary bound** ([Ambainis2006], Section 4.1, Lemma 1):
if `T` queries leave every related pair with state overlap at most `δ`, and the coordinate loads
satisfy `loadFst x i ≤ vA · wtFst x` and `loadSnd y i ≤ vB · wtSnd y`, then
`(1 - δ) ∑_{(x, y) ∈ R} w(x, y) ≤ 2 T √(vA · vB) ∑_{(x, y) ∈ R} w(x, y)`. -/
theorem one_sub_mul_sum_le {N : ℕ} [Fintype W] (S : WeightScheme (Fin N) Bool)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) {δ : ℝ}
    (hδ : ∀ p ∈ S.R, ‖inner ℂ (run U ψ₀ p.1 T) (run U ψ₀ p.2 T)‖ ≤ δ)
    {vA vB : ℝ} (hvA : 0 ≤ vA) (hvB : 0 ≤ vB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, S.loadFst x i ≤ vA * S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, S.loadSnd y i ≤ vB * S.wtSnd y) :
    (1 - δ) * S.weightSum ≤ 2 * T * √(vA * vB) * S.weightSum :=
  S.one_sub_mul_sum_le_value phaseStep U hψ₀ T
    (by simpa only [runValue_phaseStep] using hδ) hvA hvB hA hB

/-- **Weighted quantum adversary bound for Boolean outputs** ([Ambainis2006], Section 4.1, Lemma 1):
if a `T`-query algorithm accepts the first input of every pair in `R` with probability at least
`1 - ε` and the second with probability at most `ε ≤ 1/2`, then
`(1 - 2√(ε(1-ε))) ∑ w ≤ 2 T √(vA · vB) ∑ w`. -/
theorem one_sub_two_mul_sqrt_mul_sum_le {N : ℕ} [Fintype W] (S : WeightScheme (Fin N) Bool)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin N × Bool × W)) {ε : ℝ}
    (h₁ : ∀ p ∈ S.R, 1 - ε ≤ measureProb (run U ψ₀ p.1 T) S_acc)
    (h₂ : ∀ p ∈ S.R, measureProb (run U ψ₀ p.2 T) S_acc ≤ ε) (hε : 2 * ε ≤ 1)
    {vA vB : ℝ} (hvA : 0 ≤ vA) (hvB : 0 ≤ vB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, S.loadFst x i ≤ vA * S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, S.loadSnd y i ≤ vB * S.wtSnd y) :
    (1 - 2 * √(ε * (1 - ε))) * S.weightSum ≤ 2 * T * √(vA * vB) * S.weightSum :=
  S.one_sub_mul_sum_le U hψ₀ T
    (fun p hp => norm_inner_le_two_mul_sqrt_of_measureProb (by rw [norm_run, hψ₀])
      (by rw [norm_run, hψ₀]) (h₁ p hp) (h₂ p hp) hε)
    hvA hvB hA hB

/-- **Weighted quantum adversary bound for value-query algorithms, ratio form** ([Zhang2005],
Theorem 3, `Alb₃`, lifted to arbitrary unitary value oracles `step`): if `0 < ∑ p ∈ R, w p`,
`mA · loadFst x i ≤ wtFst x`, and `mB · loadSnd y i ≤ wtSnd y`, then
`(1 - δ) √(mA · mB) ≤ 2 T`. -/
theorem one_sub_mul_sqrt_le_of_load_le_value [Fintype ι] [Fintype V] [Fintype W] [DecidableEq α]
    (S : WeightScheme ι α)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) (hW : 0 < S.weightSum) {δ : ℝ}
    (hδ : ∀ p ∈ S.R, ‖inner ℂ (runValue step U ψ₀ p.1 T) (runValue step U ψ₀ p.2 T)‖ ≤ δ)
    {mA mB : ℝ} (hmA : 0 ≤ mA) (hmB : 0 ≤ mB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, mA * S.loadFst x i ≤ S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, mB * S.loadSnd y i ≤ S.wtSnd y) :
    (1 - δ) * √(mA * mB) ≤ 2 * T := by
  rcases hmA.eq_or_lt with rfl | hmA_pos
  · simp only [zero_mul, Real.sqrt_zero, mul_zero]; positivity
  rcases hmB.eq_or_lt with rfl | hmB_pos
  · simp only [mul_zero, Real.sqrt_zero, mul_zero]; positivity
  have hbal := S.one_sub_mul_sum_le_value step U hψ₀ T hδ (vA := mA⁻¹) (vB := mB⁻¹)
    (inv_nonneg.2 hmA_pos.le) (inv_nonneg.2 hmB_pos.le)
    (fun x hx i => by simpa only [inv_mul_eq_div, le_div_iff₀' hmA_pos] using hA x hx i)
    (fun y hy i => by simpa only [inv_mul_eq_div, le_div_iff₀' hmB_pos] using hB y hy i)
  have hcancel : 1 - δ ≤ 2 * (T : ℝ) * √(mA⁻¹ * mB⁻¹) := by
    simpa [mul_assoc, hW.ne'] using mul_le_mul_of_nonneg_right hbal (inv_nonneg.2 hW.le)
  calc (1 - δ) * √(mA * mB)
      ≤ 2 * (T : ℝ) * √(mA⁻¹ * mB⁻¹) * √(mA * mB) :=
        mul_le_mul_of_nonneg_right hcancel (Real.sqrt_nonneg _)
    _ = 2 * (T : ℝ) := by
        have hid : mA⁻¹ * mB⁻¹ * (mA * mB) = 1 := by
          field_simp [hmA_pos.ne', hmB_pos.ne']
        rw [mul_assoc, ← Real.sqrt_mul (by positivity), hid, Real.sqrt_one, mul_one]

/-- **Weighted quantum adversary bound for value-query algorithms and multi-outcome readouts,
ratio form**: `(1 - 2√(ε(1-ε))) √(mA · mB) ≤ 2 T`. -/
theorem one_sub_two_mul_sqrt_mul_sqrt_le_of_load_le_value [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq α] {β : Type*} [DecidableEq β] (S : WeightScheme ι α)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) (hW : 0 < S.weightSum)
    (out : ι × V × W → β) (f : (ι → α) → β) (hne : ∀ p ∈ S.R, f p.1 ≠ f p.2) {ε : ℝ}
    (h₁ : ∀ p ∈ S.R, 1 - ε ≤ measureProb (runValue step U ψ₀ p.1 T) {q | out q = f p.1})
    (h₂ : ∀ p ∈ S.R, 1 - ε ≤ measureProb (runValue step U ψ₀ p.2 T) {q | out q = f p.2})
    (hε : 2 * ε ≤ 1) {mA mB : ℝ} (hmA : 0 ≤ mA) (hmB : 0 ≤ mB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, mA * S.loadFst x i ≤ S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, mB * S.loadSnd y i ≤ S.wtSnd y) :
    (1 - 2 * √(ε * (1 - ε))) * √(mA * mB) ≤ 2 * T :=
  S.one_sub_mul_sqrt_le_of_load_le_value step U hψ₀ T hW
    (fun p hp => norm_inner_le_two_mul_sqrt_of_readout_ne
      (by rw [norm_runValue, hψ₀]) (by rw [norm_runValue, hψ₀])
      out (hne p hp) (h₁ p hp) (h₂ p hp) hε)
    hmA hmB hA hB

/-- **Weighted quantum adversary bound, ratio form** ([Zhang2005], Theorem 3, `Alb₃`):
if `0 < ∑ p ∈ R, w p`, `mA · loadFst x i ≤ wtFst x`, and `mB · loadSnd y i ≤ wtSnd y`, then
`(1 - δ) √(mA · mB) ≤ 2 T`. -/
theorem one_sub_mul_sqrt_le_of_load_le {N : ℕ} [Fintype W] (S : WeightScheme (Fin N) Bool)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hW : 0 < S.weightSum) {δ : ℝ}
    (hδ : ∀ p ∈ S.R, ‖inner ℂ (run U ψ₀ p.1 T) (run U ψ₀ p.2 T)‖ ≤ δ)
    {mA mB : ℝ} (hmA : 0 ≤ mA) (hmB : 0 ≤ mB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, mA * S.loadFst x i ≤ S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, mB * S.loadSnd y i ≤ S.wtSnd y) :
    (1 - δ) * √(mA * mB) ≤ 2 * T :=
  S.one_sub_mul_sqrt_le_of_load_le_value phaseStep U hψ₀ T hW
    (by simpa only [runValue_phaseStep] using hδ) hmA hmB hA hB

/-- **Weighted quantum adversary bound for Boolean outputs, ratio form** ([Zhang2005],
Theorem 3): `(1 - 2√(ε(1-ε))) √(mA · mB) ≤ 2 T`. -/
theorem one_sub_two_mul_sqrt_mul_sqrt_le_of_load_le {N : ℕ} [Fintype W]
    (S : WeightScheme (Fin N) Bool)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hW : 0 < S.weightSum) (S_acc : Finset (Fin N × Bool × W)) {ε : ℝ}
    (h₁ : ∀ p ∈ S.R, 1 - ε ≤ measureProb (run U ψ₀ p.1 T) S_acc)
    (h₂ : ∀ p ∈ S.R, measureProb (run U ψ₀ p.2 T) S_acc ≤ ε) (hε : 2 * ε ≤ 1)
    {mA mB : ℝ} (hmA : 0 ≤ mA) (hmB : 0 ≤ mB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, mA * S.loadFst x i ≤ S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, mB * S.loadSnd y i ≤ S.wtSnd y) :
    (1 - 2 * √(ε * (1 - ε))) * √(mA * mB) ≤ 2 * T :=
  S.one_sub_mul_sqrt_le_of_load_le U hψ₀ T hW
    (fun p hp => norm_inner_le_two_mul_sqrt_of_measureProb (by rw [norm_run, hψ₀])
      (by rw [norm_run, hψ₀]) (h₁ p hp) (h₂ p hp) hε)
    hmA hmB hA hB

/-- Weight scheme induced by an unweighted adversary relation `(R, L)` with
`l_{x,i} · l_{y,i} ≤ L` ([Zhang2005], Theorem 5): `w(p) = 1`, `u(p, i) = √L / l_{x,i}`, and
`v(p, i) = √L / l_{y,i}`. -/
@[expose] noncomputable def ofUnweighted [DecidableEq α] [DecidableEq (ι → α)]
    (R : Finset ((ι → α) × (ι → α))) (L : ℕ)
    (hL : ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i →
      #{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = p.1} * #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = p.2} ≤ L) :
    WeightScheme ι α where
  R := R
  w := fun _ => 1
  u := fun p i => √L / #{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = p.1}
  v := fun p i => √L / #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = p.2}
  w_nonneg := fun _ _ => zero_le_one
  u_nonneg := fun _ _ _ _ => by positivity
  v_nonneg := fun _ _ _ _ => by positivity
  sq_le := fun p hp i hi => by
    have hl₁ : (0 : ℝ) < #{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = p.1} :=
      Nat.cast_pos.2 (card_pos.2 ⟨p, mem_filter.2 ⟨hp, hi, rfl⟩⟩)
    have hl₂ : (0 : ℝ) < #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = p.2} :=
      Nat.cast_pos.2 (card_pos.2 ⟨p, mem_filter.2 ⟨hp, hi, rfl⟩⟩)
    have hprod : (#{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = p.1} : ℝ) *
        #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = p.2} ≤ √L * √L := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg L)]
      exact_mod_cast hL p hp i hi
    rw [one_pow, div_mul_div_comm, le_div_iff₀ (mul_pos hl₁ hl₂)]
    simpa [one_mul] using hprod

theorem ofUnweighted_wtFst [DecidableEq α] [DecidableEq (ι → α)]
    {R : Finset ((ι → α) × (ι → α))} {L : ℕ}
    (hL : ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i →
      #{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = p.1} * #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = p.2} ≤ L)
    (x : ι → α) :
    (ofUnweighted R L hL).wtFst x = (#{q ∈ R | q.1 = x} : ℝ) := by
  simp [wtFst, ofUnweighted]

theorem ofUnweighted_wtSnd [DecidableEq α] [DecidableEq (ι → α)]
    {R : Finset ((ι → α) × (ι → α))} {L : ℕ}
    (hL : ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i →
      #{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = p.1} * #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = p.2} ≤ L)
    (y : ι → α) :
    (ofUnweighted R L hL).wtSnd y = (#{q ∈ R | q.2 = y} : ℝ) := by
  simp [wtSnd, ofUnweighted]

theorem ofUnweighted_loadFst_le [DecidableEq α] [DecidableEq (ι → α)]
    {R : Finset ((ι → α) × (ι → α))} {L : ℕ}
    (hL : ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i →
      #{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = p.1} * #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = p.2} ≤ L)
    (x : ι → α) (i : ι) :
    (ofUnweighted R L hL).loadFst x i ≤ √L :=
  sum_le_of_eq_div_card (Real.sqrt_nonneg L) fun _ hp => by
    simp only [ofUnweighted, (mem_filter.1 hp).2.2]

theorem ofUnweighted_loadSnd_le [DecidableEq α] [DecidableEq (ι → α)]
    {R : Finset ((ι → α) × (ι → α))} {L : ℕ}
    (hL : ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i →
      #{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = p.1} * #{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = p.2} ≤ L)
    (y : ι → α) (i : ι) :
    (ofUnweighted R L hL).loadSnd y i ≤ √L :=
  sum_le_of_eq_div_card (Real.sqrt_nonneg L) fun _ hp => by
    simp only [ofUnweighted, (mem_filter.1 hp).2.2]

end WeightScheme

end Cslib.Quantum
