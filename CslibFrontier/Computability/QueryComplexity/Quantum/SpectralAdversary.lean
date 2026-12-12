/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.WeightedAdversary
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
-- Re-exported for callers proving overlap bounds (`norm_inner_le_two_mul_sqrt_*`).
public import CslibFrontier.Foundations.Quantum.Measurement.Overlap -- shake: keep
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.Quantum.Measurement.ReadoutOverlap
import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing

/-!
# Spectral and negative-weight quantum adversary bounds

This module develops the spectral adversary (`Cslib.Quantum.spectralAdversary` /
`Cslib.Quantum.spectralAdversaryRel`, denoted `ADV`) and general negative-weight adversary
(`Cslib.Quantum.generalAdversary` / `Cslib.Quantum.generalAdversaryRel`, denoted `ADV±`) bounds on
quantum query complexity over an arbitrary finite index type `ι`, arbitrary finite input alphabet
`α`, arbitrary unitary value-oracle family `step : α → (ℂ^V ≃ₗᵢ[ℂ] ℂ^V)` (`Cslib.Quantum.runValue`),
and arbitrary total, promise, or relational problems `R : (ι → α) → β → Prop`, together with their
`phaseStep` bit-query specializations (`Cslib.Quantum.run`) and bridges to sensitivity and weighted
adversary schemes:

* **Negative-weight adversary bound** (extending [HoyerLeeSpalek2007], Section 1.1, Theorem 2 to
  arbitrary finite alphabets, unitary value oracles, and relations): for any real symmetric matrix
  `Γ` supported on distinguishing input pairs, a `T`-query value-oracle algorithm with error at
  most `ε ≤ 1/2` satisfies
  `(1 - 2√(ε(1-ε))) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ` for Boolean functions
  (`Cslib.Quantum.one_sub_mul_opNorm_le_general_boolean_value` and
  `Cslib.Quantum.one_sub_mul_generalAdversary_le_boolean_value`), and
  `(1 - 2√(ε(1-ε)) - ε) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ` for arbitrary output alphabets and relational
  problems (`Cslib.Quantum.one_sub_mul_opNorm_le_general_value`,
  `Cslib.Quantum.one_sub_mul_generalAdversaryRel_le_value`,
  `Cslib.Quantum.one_sub_mul_generalAdversary_le_value`). Specializing `step := phaseStep` via
  `Cslib.Quantum.runValue_phaseStep` yields the bit-query bounds
  `Cslib.Quantum.one_sub_mul_generalAdversary_le_boolean`,
  `Cslib.Quantum.one_sub_mul_generalAdversary_le`, and
  `Cslib.Quantum.one_sub_mul_generalAdversary_le_hls` with the same constant `2`.
* **Nonnegative spectral adversary bound** [BarnumSaksSzegedy2003] (as reviewed in
  [HoyerLeeSpalek2007], Section 1.1, Theorem 1, lifted to arbitrary value oracles): when `0 ≤ Γ`,
  a uniform final-state overlap bound `δ` gives `(1 - δ) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ`
  (`Cslib.Quantum.one_sub_mul_opNorm_le_spectral_value`,
  `Cslib.Quantum.one_sub_mul_spectralAdversaryRel_le_value`,
  `Cslib.Quantum.one_sub_mul_spectralAdversary_le_value`, and their bit-query specializations).
* **Hierarchies and nonnegative barriers**:
  `Cslib.Quantum.spectralSensitivity_le_spectralAdversary` (`λ(f) ≤ ADV(f)`),
  `Cslib.Quantum.WeightScheme.le_spectralAdversaryRel` /
  `Cslib.Quantum.WeightScheme.le_spectralAdversary` (`Alb₃ ≤ ADV`, original proof for general
  finite alphabets), `Cslib.Quantum.spectralAdversaryRel_le_generalAdversaryRel` /
  `Cslib.Quantum.spectralAdversary_le_generalAdversary` (`ADV ≤ ADV±`), and the Hamming-distance
  barrier `k · ‖Γ‖ ≤ |ι| · maxDiffNorm Γ` for `0 ≤ Γ`
  (`Cslib.Quantum.spectralAdversary_le_div_of_hammingDist_ge`).

## Main definitions

* `Cslib.Quantum.diffMatrix`: the coordinate-disagreement matrix `Dᵢ[x, y] = 1` iff `xᵢ ≠ yᵢ`.
* `Cslib.Quantum.maxDiffNorm`: `max_{i : ι} ‖Γ ∘ Dᵢ‖` (`0` when `ι` is empty).
* `Cslib.Quantum.IsRelAdversaryMatrix`: support predicate for a relational problem `(P, R)`.
* `Cslib.Quantum.IsAdversaryMatrix`: support predicate `Γ[x, y] ≠ 0 → P x ∧ P y ∧ f x ≠ f y`.
* `Cslib.Quantum.spectralAdversaryRel`, `Cslib.Quantum.spectralAdversary`: nonnegative spectral
  adversary bound `ADV`.
* `Cslib.Quantum.generalAdversaryRel`, `Cslib.Quantum.generalAdversary`: negative-weight adversary
  bound `ADV±`.

## Main results

* `Cslib.Quantum.spectralAdversaryRel_le_iff`, `Cslib.Quantum.generalAdversaryRel_le_iff`,
  `Cslib.Quantum.spectralAdversary_le_iff`, and `Cslib.Quantum.generalAdversary_le_iff`:
  strict-`module` upper-bound characterizations of `ADV` and `ADV±`.
* `Cslib.Quantum.one_sub_mul_generalAdversaryRel_le_value`,
  `Cslib.Quantum.one_sub_mul_generalAdversary_le_boolean_value`,
  `Cslib.Quantum.one_sub_mul_generalAdversary_le_value`: negative-weight lower bounds for
  arbitrary unitary value oracles.
* `Cslib.Quantum.one_sub_mul_generalAdversary_le_boolean`,
  `Cslib.Quantum.one_sub_mul_generalAdversary_le`, and
  `Cslib.Quantum.one_sub_mul_generalAdversary_le_hls`: bit-query negative-weight lower bounds.
* `Cslib.Quantum.one_sub_mul_spectralAdversaryRel_le_value`,
  `Cslib.Quantum.one_sub_mul_spectralAdversary_le_value`, and
  `Cslib.Quantum.one_sub_mul_spectralAdversary_le`: nonnegative spectral adversary lower bounds.
* `Cslib.Quantum.spectralSensitivity_le_spectralAdversary`,
  `Cslib.Quantum.WeightScheme.le_spectralAdversary`, and
  `Cslib.Quantum.spectralAdversary_le_generalAdversary`: method hierarchy.
* `Cslib.Quantum.spectralAdversary_le_div_of_hammingDist_ge`: Hamming-distance barrier on `ADV`.

## References

* [H. Barnum, M. Saks, M. Szegedy, *Quantum query complexity and semidefinite programming*]
  [BarnumSaksSzegedy2003] (definition and theorem reviewed in [HoyerLeeSpalek2007], Section 1.1)
* [P. Høyer, T. Lee, R. Špalek, *Negative weights make adversaries stronger*][HoyerLeeSpalek2007]
* [S. Zhang, *On the power of Ambainis lower bounds*][Zhang2005]
-/

public section

namespace Cslib.Quantum

open Finset Function Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

section Helpers

private theorem sum_sq_mul_coord_eq {κ ι : Type*} [Fintype κ] [Fintype ι]
    (u : EuclideanSpace ℝ κ) (φ : κ → EuclideanSpace ℂ ι) :
    ∑ p : ι × Bool, ∑ x,
        (u.ofLp x * if p.2 then ((φ x).ofLp p.1).im else ((φ x).ofLp p.1).re) ^ 2 =
      ∑ x, (u.ofLp x * ‖φ x‖) ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, mul_pow, EuclideanSpace.norm_sq_eq, mul_sum]
  exact sum_congr rfl fun k _ => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte]
    ring

/-- Vector-matrix-inner-product Cauchy–Schwarz bound:
`|∑ x y, M[x, y] u_x v_y Re⟨φ_x, ψ_y⟩| ≤ ‖M‖ √(∑ x u_x² ‖φ_x‖²) √(∑ y v_y² ‖ψ_y‖²)`. -/
private theorem abs_sum_mul_re_inner_le {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (M : Matrix κ κ ℝ) (u v : EuclideanSpace ℝ κ) (φ ψ : κ → EuclideanSpace ℂ ι) :
    |∑ x, ∑ y, M x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (φ x) (ψ y))| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ *
        √(∑ x, (u.ofLp x * ‖φ x‖) ^ 2) * √(∑ y, (v.ofLp y * ‖ψ y‖) ^ 2) := by
  let coord (χ : κ → EuclideanSpace ℂ ι) (x : κ) (p : ι × Bool) : ℝ :=
    if p.2 then ((χ x).ofLp p.1).im else ((χ x).ofLp p.1).re
  have hre (x y : κ) : RCLike.re (inner ℂ (φ x) (ψ y)) =
      ∑ p : ι × Bool, coord φ x p * coord ψ y p := by
    rw [PiLp.inner_apply, map_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun k _ => by
      simp only [RCLike.inner_apply', RCLike.re_to_complex, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, coord]
      ring
  have hrewrite :
      (∑ x, ∑ y, M x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (φ x) (ψ y))) =
      ∑ p : ι × Bool, ∑ x, ∑ y,
        (u.ofLp x * coord φ x p) * M x y * (v.ofLp y * coord ψ y p) := by
    sum_ring [hre]
  rw [hrewrite, Matrix.l2_opNorm_toEuclideanCLM]
  calc |∑ p : ι × Bool, ∑ x, ∑ y,
        (u.ofLp x * coord φ x p) * M x y * (v.ofLp y * coord ψ y p)|
      ≤ ∑ p : ι × Bool, ‖M‖ * √(∑ x, (u.ofLp x * coord φ x p) ^ 2) *
          √(∑ y, (v.ofLp y * coord ψ y p) ^ 2) :=
          (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun p _ => Matrix.abs_sum_mul_le_l2_opNorm M _ _)
    _ = ‖M‖ * ∑ p : ι × Bool,
          √(∑ x, (u.ofLp x * coord φ x p) ^ 2) * √(∑ y, (v.ofLp y * coord ψ y p) ^ 2) := by
          simp only [mul_assoc, ← mul_sum]
    _ ≤ ‖M‖ * (√(∑ p : ι × Bool, ∑ x, (u.ofLp x * coord φ x p) ^ 2) *
          √(∑ p : ι × Bool, ∑ y, (v.ofLp y * coord ψ y p) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le univ
            (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
            (fun _ => sum_nonneg fun _ _ => sq_nonneg _)) (norm_nonneg _)
    _ = ‖M‖ * √(∑ x, (u.ofLp x * ‖φ x‖) ^ 2) * √(∑ y, (v.ofLp y * ‖ψ y‖) ^ 2) := by
          rw [sum_sq_mul_coord_eq u φ, sum_sq_mul_coord_eq v ψ, mul_assoc]

/-- Algebraic bound maximizing `√((1 - p) q) + √(p (1 - q))` for `0 ≤ p, q ≤ ε ≤ 1/2`. -/
private theorem mul_add_mul_le_two_mul_sqrt {a b p q ε : ℝ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpε : p ≤ ε) (hqε : q ≤ ε) (hε : 2 * ε ≤ 1)
    (hap : a ^ 2 + p ≤ 1) (hbq : b ^ 2 + q ≤ 1) :
    a * √q + √p * b ≤ 2 * √(ε * (1 - ε)) := by
  have h1p : 0 ≤ 1 - p := by linarith
  have h1q : 0 ≤ 1 - q := by linarith
  have hε1 : 0 ≤ 1 - ε := by linarith
  have hε0 : 0 ≤ ε := hp0.trans hpε
  have hsum : a * √q + √p * b ≤ √((1 - p) * q) + √(p * (1 - q)) := by
    rw [Real.sqrt_mul h1p, Real.sqrt_mul hp0]
    gcongr <;> exact Real.le_sqrt_of_sq_le (by linarith)
  have hquad {x : ℝ} (hx0 : 0 ≤ x) (hxε : x ≤ ε) : x * (1 - x) ≤ ε * (1 - ε) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxε) (by linarith : 0 ≤ 1 - ε - x)]
  have hprod : √((1 - p) * q) * √(p * (1 - q)) ≤ ε * (1 - ε) := by
    rw [← Real.sqrt_mul (mul_nonneg h1p hq0)]
    exact (Real.sqrt_le_sqrt <|
      (mul_le_mul (hquad hp0 hpε) (hquad hq0 hqε) (mul_nonneg hq0 h1q)
        (mul_nonneg hε0 hε1)).trans_eq' (by ring)).trans_eq
      (Real.sqrt_mul_self (mul_nonneg hε0 hε1))
  have hlin : (1 - p) * q + p * (1 - q) ≤ 2 * (ε * (1 - ε)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hpε) (by linarith : 0 ≤ 1 - 2 * q),
      mul_nonneg (sub_nonneg.2 hqε) (by linarith : 0 ≤ 1 - 2 * ε)]
  have hsq : (√((1 - p) * q) + √(p * (1 - q))) ^ 2 ≤ (2 * √(ε * (1 - ε))) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (mul_nonneg h1p hq0), Real.sq_sqrt (mul_nonneg hp0 h1q),
      mul_pow, Real.sq_sqrt (mul_nonneg hε0 hε1)]
    linarith
  exact hsum.trans ((sq_le_sq₀ (by positivity) (by positivity)).1 hsq)

end Helpers

section Definitions

/-- Coordinate-disagreement matrix `Dᵢ` on `ι → α`: entry `(x, y)` is `1` if `x i ≠ y i` and `0`
otherwise. -/
@[expose] def diffMatrix {ι α : Type*} [DecidableEq α] (i : ι) : Matrix (ι → α) (ι → α) ℝ :=
  Matrix.of fun x y => if x i ≠ y i then 1 else 0

@[simp] theorem diffMatrix_apply {ι α : Type*} [DecidableEq α] (i : ι) (x y : ι → α) :
    diffMatrix i x y = if x i ≠ y i then 1 else 0 :=
  rfl

theorem diffMatrix_transpose {ι α : Type*} [DecidableEq α] (i : ι) :
    (diffMatrix (α := α) i)ᵀ = diffMatrix i :=
  Matrix.ext fun _ _ => by simp [ne_comm]

/-- Support condition for an adversary matrix of a relational problem `(P, R)` on `ι → α`: every
nonzero entry `(x, y)` connects distinct valid inputs sharing no valid output. -/
@[expose] def IsRelAdversaryMatrix {ι α β : Type*} (P : (ι → α) → Prop)
    (R : (ι → α) → β → Prop) (Γ : Matrix (ι → α) (ι → α) ℝ) : Prop :=
  ∀ x y, Γ x y ≠ 0 → P x ∧ P y ∧ x ≠ y ∧ ∀ b, ¬(R x b ∧ R y b)

/-- Support condition for an adversary matrix of a partial function `(P, f)` on `ι → α`: every
nonzero entry `(x, y)` connects valid inputs with distinct outputs. -/
@[expose] def IsAdversaryMatrix {ι α β : Type*} (P : (ι → α) → Prop) (f : (ι → α) → β)
    (Γ : Matrix (ι → α) (ι → α) ℝ) : Prop :=
  ∀ x y, Γ x y ≠ 0 → P x ∧ P y ∧ f x ≠ f y

theorem isAdversaryMatrix_iff_isRelAdversaryMatrix {ι α β : Type*} {P : (ι → α) → Prop}
    {f : (ι → α) → β} {Γ : Matrix (ι → α) (ι → α) ℝ} :
    IsAdversaryMatrix P f Γ ↔ IsRelAdversaryMatrix P (fun x b => f x = b) Γ := by
  refine ⟨fun hΓ x y hne => ?_, fun hΓ x y hne => ?_⟩
  · obtain ⟨hx, hy, hf⟩ := hΓ x y hne
    exact ⟨hx, hy, fun h => hf (congrArg f h), fun b ⟨h1, h2⟩ => hf (h1.trans h2.symm)⟩
  · obtain ⟨hx, hy, _, hrel⟩ := hΓ x y hne
    exact ⟨hx, hy, fun hf => hrel (f x) ⟨rfl, hf.symm⟩⟩

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Maximum coordinate-masked operator norm `max_{i : ι} ‖Γ ∘ Dᵢ‖` (`0` when `ι` is empty). -/
noncomputable def maxDiffNorm (Γ : Matrix (ι → α) (ι → α) ℝ) : ℝ :=
  (((univ : Finset ι).sup fun i =>
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (diffMatrix i))‖₊ : NNReal) : ℝ)

theorem maxDiffNorm_nonneg (Γ : Matrix (ι → α) (ι → α) ℝ) : 0 ≤ maxDiffNorm Γ :=
  NNReal.coe_nonneg _

theorem norm_toEuclideanCLM_hadamard_le_maxDiffNorm
    (Γ : Matrix (ι → α) (ι → α) ℝ) (i : ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (diffMatrix i))‖ ≤ maxDiffNorm Γ :=
  NNReal.coe_le_coe.2 (Finset.le_sup (f := fun j =>
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (diffMatrix j))‖₊) (mem_univ i))

theorem maxDiffNorm_le_iff {Γ : Matrix (ι → α) (ι → α) ℝ} {K : ℝ} (hK : 0 ≤ K) :
    maxDiffNorm Γ ≤ K ↔ ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (diffMatrix i))‖ ≤ K := by
  refine ⟨fun h i => (norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γ i).trans h, fun h => ?_⟩
  rw [maxDiffNorm, ← Real.coe_toNNReal K hK, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact fun i _ => (Real.le_toNNReal_iff_coe_le hK).2 (h i)

private theorem abs_le_maxDiffNorm_rel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsRelAdversaryMatrix P R Γ) (x y : ι → α) :
    |Γ x y| ≤ maxDiffNorm Γ := by
  by_cases hxy0 : Γ x y = 0
  · simp only [hxy0, abs_zero, maxDiffNorm_nonneg Γ]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hΓ x y hxy0).2.2.1
  simpa only [Matrix.hadamard_apply, diffMatrix_apply, hi, ne_eq, not_false_eq_true, ↓reduceIte,
    mul_one] using (Matrix.abs_entry_le_norm_toEuclideanCLM (Γ.hadamard (diffMatrix i)) x y).trans
    (norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γ i)

theorem eq_zero_of_maxDiffNorm_eq_zero_rel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsRelAdversaryMatrix P R Γ)
    (h0 : maxDiffNorm Γ = 0) : Γ = 0 :=
  Matrix.ext fun x y => abs_nonpos_iff.1 ((abs_le_maxDiffNorm_rel hΓ x y).trans_eq h0)

theorem eq_zero_of_maxDiffNorm_eq_zero {P : (ι → α) → Prop} {f : (ι → α) → β}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsAdversaryMatrix P f Γ)
    (h0 : maxDiffNorm Γ = 0) : Γ = 0 :=
  eq_zero_of_maxDiffNorm_eq_zero_rel (isAdversaryMatrix_iff_isRelAdversaryMatrix.1 hΓ) h0

/-- **Nonnegative spectral adversary bound `ADV(P, R)`** for relational problems on `ι → α`:
supremum of `‖Γ‖ / maxDiffNorm Γ` over real symmetric nonnegative matrices satisfying
`IsRelAdversaryMatrix P R Γ`. -/
noncomputable def spectralAdversaryRel (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) : ℝ :=
  sSup {r : ℝ | ∃ Γ : Matrix (ι → α) (ι → α) ℝ,
    Γ.IsSymm ∧ (∀ x y, 0 ≤ Γ x y) ∧ IsRelAdversaryMatrix P R Γ ∧
      r = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ}

/-- **Negative-weight adversary bound `ADV±(P, R)`** for relational problems on `ι → α`:
supremum of `‖Γ‖ / maxDiffNorm Γ` over all real symmetric matrices satisfying
`IsRelAdversaryMatrix P R Γ`. -/
noncomputable def generalAdversaryRel (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) : ℝ :=
  sSup {r : ℝ | ∃ Γ : Matrix (ι → α) (ι → α) ℝ,
    Γ.IsSymm ∧ IsRelAdversaryMatrix P R Γ ∧
      r = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ}

/-- **Nonnegative spectral adversary bound `ADV(f)`** ([BarnumSaksSzegedy2003], as reviewed in
[HoyerLeeSpalek2007], Section 1.1, Definition 1): the supremum of `‖Γ‖ / maxDiffNorm Γ` over real
symmetric nonnegative matrices supported on pairs `(x, y)` with `P x`, `P y`, and `f x ≠ f y`. -/
noncomputable def spectralAdversary (P : (ι → α) → Prop) (f : (ι → α) → β) : ℝ :=
  spectralAdversaryRel P (fun x b => f x = b)

/-- **Negative-weight adversary bound `ADV±(f)`** ([HoyerLeeSpalek2007], Definition 2):
the supremum of `‖Γ‖ / maxDiffNorm Γ` over all real symmetric matrices supported on pairs
`(x, y)` with `P x`, `P y`, and `f x ≠ f y`. -/
noncomputable def generalAdversary (P : (ι → α) → Prop) (f : (ι → α) → β) : ℝ :=
  generalAdversaryRel P (fun x b => f x = b)

private theorem norm_div_maxDiffNorm_le_card_rel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsRelAdversaryMatrix P R Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ (Fintype.card (ι → α) : ℝ) := by
  rcases (maxDiffNorm_nonneg Γ).eq_or_lt with h0 | hpos
  · simp only [← h0, div_zero, Nat.cast_nonneg]
  have hsum (g : (ι → α) → ℝ) (hg : ∀ z, g z ≤ maxDiffNorm Γ) :
      ∑ z, g z ≤ (Fintype.card (ι → α) : ℝ) * maxDiffNorm Γ :=
    (sum_le_sum fun z _ => hg z).trans_eq (by simp only [sum_const, card_univ, nsmul_eq_mul])
  refine (div_le_iff₀ hpos).2 ((Matrix.opNorm_toEuclideanCLM_le_sqrt Γ (by positivity)
    (by positivity) (fun x => hsum _ (abs_le_maxDiffNorm_rel hΓ x))
    fun y => hsum _ (abs_le_maxDiffNorm_rel hΓ · y)).trans_eq (Real.sqrt_mul_self (by positivity)))

private theorem bddAbove_generalAdversaryRel (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) :
    BddAbove {r : ℝ | ∃ Γ : Matrix (ι → α) (ι → α) ℝ,
      Γ.IsSymm ∧ IsRelAdversaryMatrix P R Γ ∧
        r = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ} :=
  ⟨Fintype.card (ι → α), fun _ ⟨_, _, hΓ, h⟩ => h ▸ norm_div_maxDiffNorm_le_card_rel hΓ⟩

private theorem bddAbove_spectralAdversaryRel (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) :
    BddAbove {r : ℝ | ∃ Γ : Matrix (ι → α) (ι → α) ℝ,
      Γ.IsSymm ∧ (∀ x y, 0 ≤ Γ x y) ∧ IsRelAdversaryMatrix P R Γ ∧
        r = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ} :=
  ⟨Fintype.card (ι → α), fun _ ⟨_, _, _, hΓ, h⟩ => h ▸ norm_div_maxDiffNorm_le_card_rel hΓ⟩

theorem spectralAdversaryRel_nonneg (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) :
    0 ≤ spectralAdversaryRel P R :=
  Real.sSup_nonneg fun _ ⟨Γ, _, _, _, h⟩ => h ▸ div_nonneg (norm_nonneg _) (maxDiffNorm_nonneg Γ)

theorem generalAdversaryRel_nonneg (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) :
    0 ≤ generalAdversaryRel P R :=
  Real.sSup_nonneg fun _ ⟨Γ, _, _, h⟩ => h ▸ div_nonneg (norm_nonneg _) (maxDiffNorm_nonneg Γ)

theorem spectralAdversary_nonneg (P : (ι → α) → Prop) (f : (ι → α) → β) :
    0 ≤ spectralAdversary P f :=
  spectralAdversaryRel_nonneg P _

theorem generalAdversary_nonneg (P : (ι → α) → Prop) (f : (ι → α) → β) :
    0 ≤ generalAdversary P f :=
  generalAdversaryRel_nonneg P _

theorem le_spectralAdversaryRel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hsym : Γ.IsSymm) (hnonneg : ∀ x y, 0 ≤ Γ x y)
    (hΓ : IsRelAdversaryMatrix P R Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ spectralAdversaryRel P R :=
  le_csSup (bddAbove_spectralAdversaryRel P R) ⟨Γ, hsym, hnonneg, hΓ, rfl⟩

theorem le_generalAdversaryRel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hsym : Γ.IsSymm) (hΓ : IsRelAdversaryMatrix P R Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ generalAdversaryRel P R :=
  le_csSup (bddAbove_generalAdversaryRel P R) ⟨Γ, hsym, hΓ, rfl⟩

theorem le_spectralAdversary {P : (ι → α) → Prop} {f : (ι → α) → β}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hsym : Γ.IsSymm) (hnonneg : ∀ x y, 0 ≤ Γ x y)
    (hΓ : IsAdversaryMatrix P f Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ spectralAdversary P f :=
  le_spectralAdversaryRel hsym hnonneg (isAdversaryMatrix_iff_isRelAdversaryMatrix.1 hΓ)

theorem le_generalAdversary {P : (ι → α) → Prop} {f : (ι → α) → β}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hsym : Γ.IsSymm) (hΓ : IsAdversaryMatrix P f Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ generalAdversary P f :=
  le_generalAdversaryRel hsym (isAdversaryMatrix_iff_isRelAdversaryMatrix.1 hΓ)

private theorem div_maxDiffNorm_le_of_mul {Γ : Matrix (ι → α) (ι → α) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * maxDiffNorm Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ K := by
  rcases (maxDiffNorm_nonneg Γ).eq_or_lt with h0 | hm
  · simp only [← h0, div_zero, hK]
  · exact (div_le_iff₀ hm).2 h

private theorem mul_maxDiffNorm_of_div_le_rel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsRelAdversaryMatrix P R Γ) {K : ℝ}
    (h : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ K) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * maxDiffNorm Γ := by
  rcases (maxDiffNorm_nonneg Γ).eq_or_lt with h0 | hm
  · rw [← h0, mul_zero, eq_zero_of_maxDiffNorm_eq_zero_rel hΓ h0.symm, map_zero, norm_zero]
  · exact (div_le_iff₀ hm).1 h

/-- Upper-bound characterization of `spectralAdversaryRel` (`ADV(P, R) ≤ K` for `K ≥ 0`). -/
theorem spectralAdversaryRel_le_iff {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {K : ℝ} (hK : 0 ≤ K) :
    spectralAdversaryRel P R ≤ K ↔
      ∀ Γ : Matrix (ι → α) (ι → α) ℝ, Γ.IsSymm → (∀ x y, 0 ≤ Γ x y) →
        IsRelAdversaryMatrix P R Γ → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * maxDiffNorm Γ :=
  ⟨fun hle _ hsym hnonneg hΓ =>
    mul_maxDiffNorm_of_div_le_rel hΓ ((le_spectralAdversaryRel hsym hnonneg hΓ).trans hle),
    fun h => Real.sSup_le (fun _ ⟨Γ, hsym, hnonneg, hΓ, hr⟩ =>
      hr ▸ div_maxDiffNorm_le_of_mul hK (h Γ hsym hnonneg hΓ)) hK⟩

/-- Upper-bound characterization of `generalAdversaryRel` (`ADV±(P, R) ≤ K` for `K ≥ 0`). -/
theorem generalAdversaryRel_le_iff {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {K : ℝ} (hK : 0 ≤ K) :
    generalAdversaryRel P R ≤ K ↔
      ∀ Γ : Matrix (ι → α) (ι → α) ℝ, Γ.IsSymm →
        IsRelAdversaryMatrix P R Γ → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * maxDiffNorm Γ :=
  ⟨fun hle _ hsym hΓ =>
      mul_maxDiffNorm_of_div_le_rel hΓ ((le_generalAdversaryRel hsym hΓ).trans hle),
    fun h => Real.sSup_le (fun _ ⟨Γ, hsym, hΓ, hr⟩ =>
      hr ▸ div_maxDiffNorm_le_of_mul hK (h Γ hsym hΓ)) hK⟩

/-- Upper-bound characterization of `spectralAdversary` (`ADV(f) ≤ K` for `K ≥ 0`). -/
theorem spectralAdversary_le_iff {P : (ι → α) → Prop} {f : (ι → α) → β} {K : ℝ} (hK : 0 ≤ K) :
    spectralAdversary P f ≤ K ↔
      ∀ Γ : Matrix (ι → α) (ι → α) ℝ, Γ.IsSymm → (∀ x y, 0 ≤ Γ x y) →
        IsAdversaryMatrix P f Γ → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * maxDiffNorm Γ := by
  simpa only [spectralAdversary, isAdversaryMatrix_iff_isRelAdversaryMatrix] using
    spectralAdversaryRel_le_iff (P := P) (R := fun x b => f x = b) hK

/-- Upper-bound characterization of `generalAdversary` (`ADV±(f) ≤ K` for `K ≥ 0`). -/
theorem generalAdversary_le_iff {P : (ι → α) → Prop} {f : (ι → α) → β} {K : ℝ} (hK : 0 ≤ K) :
    generalAdversary P f ≤ K ↔
      ∀ Γ : Matrix (ι → α) (ι → α) ℝ, Γ.IsSymm →
        IsAdversaryMatrix P f Γ → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * maxDiffNorm Γ := by
  simpa only [generalAdversary, isAdversaryMatrix_iff_isRelAdversaryMatrix] using
    generalAdversaryRel_le_iff (P := P) (R := fun x b => f x = b) hK

/-- `ADV(P, R) ≤ ADV±(P, R)`: the negative-weight adversary bound is at least the nonnegative
spectral adversary bound. -/
theorem spectralAdversaryRel_le_generalAdversaryRel (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) :
    spectralAdversaryRel P R ≤ generalAdversaryRel P R :=
  Real.sSup_le (fun _ ⟨_, hsym, _, hΓ, h⟩ => h ▸ le_generalAdversaryRel hsym hΓ)
    (generalAdversaryRel_nonneg P R)

/-- `ADV(f) ≤ ADV±(f)`: the negative-weight adversary bound is at least the nonnegative spectral
adversary bound. -/
theorem spectralAdversary_le_generalAdversary (P : (ι → α) → Prop) (f : (ι → α) → β) :
    spectralAdversary P f ≤ generalAdversary P f :=
  spectralAdversaryRel_le_generalAdversaryRel P _

end Definitions

section ProgressCore

variable {ι α β V W : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
variable [Fintype V] [Fintype W]

/-- Bilinear adversary progress measure `W(φ) = ∑_{x,y} Γ[x, y] u_x v_y Re⟨φ_x, φ_y⟩`. -/
private noncomputable def advForm {κ Ω : Type*} [Fintype κ] [Fintype Ω]
    (Γ : Matrix κ κ ℝ) (u v : EuclideanSpace ℝ κ) (φ : κ → EuclideanSpace ℂ Ω) : ℝ :=
  ∑ x, ∑ y, Γ x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (φ x) (φ y))

private theorem abs_sum_advForm_hadamard_le {Ω : Type*} [Fintype Ω]
    (Γ : Matrix (ι → α) (ι → α) ℝ)
    (u v : EuclideanSpace ℝ (ι → α)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (χ : ι → (ι → α) → EuclideanSpace ℂ Ω)
    (hχ : ∀ x, ∑ i : ι, ‖χ i x‖ ^ 2 ≤ 1) :
    |∑ i : ι, advForm (Γ.hadamard (diffMatrix i)) u v (χ i)| ≤ maxDiffNorm Γ := by
  have hwt (w : EuclideanSpace ℝ (ι → α)) (hw : ‖w‖ ≤ 1) :
      ∑ i : ι, ∑ x, (w.ofLp x * ‖χ i x‖) ^ 2 ≤ 1 := by
    rw [sum_comm]
    calc ∑ x, ∑ i : ι, (w.ofLp x * ‖χ i x‖) ^ 2
        = ∑ x, w.ofLp x ^ 2 * ∑ i : ι, ‖χ i x‖ ^ 2 :=
            sum_congr rfl fun x _ => by simp only [mul_pow, ← mul_sum]
      _ ≤ ∑ x, w.ofLp x ^ 2 :=
            sum_le_sum fun x _ => mul_le_of_le_one_right (sq_nonneg _) (hχ x)
      _ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one w).1 hw
  calc |∑ i : ι, advForm (Γ.hadamard (diffMatrix i)) u v (χ i)|
      ≤ ∑ i : ι, maxDiffNorm Γ *
          (√(∑ x, (u.ofLp x * ‖χ i x‖) ^ 2) * √(∑ y, (v.ofLp y * ‖χ i y‖) ^ 2)) :=
          (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ => by
            have hb := abs_sum_mul_re_inner_le (Γ.hadamard (diffMatrix i)) u v (χ i) (χ i)
            rw [mul_assoc] at hb
            exact hb.trans (mul_le_mul_of_nonneg_right
              (norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γ i) (by positivity))
    _ = maxDiffNorm Γ * ∑ i : ι,
          √(∑ x, (u.ofLp x * ‖χ i x‖) ^ 2) * √(∑ y, (v.ofLp y * ‖χ i y‖) ^ 2) :=
        (mul_sum _ _ _).symm
    _ ≤ maxDiffNorm Γ *
          (√(∑ i : ι, ∑ x, (u.ofLp x * ‖χ i x‖) ^ 2) *
           √(∑ i : ι, ∑ y, (v.ofLp y * ‖χ i y‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le univ
            (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
            (fun _ => sum_nonneg fun _ _ => sq_nonneg _)) (maxDiffNorm_nonneg Γ)
    _ ≤ maxDiffNorm Γ * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_one.2 (hwt u hu)) (Real.sqrt_le_one.2 (hwt v hv))
            (Real.sqrt_nonneg _) zero_le_one)
          (maxDiffNorm_nonneg Γ)
    _ = maxDiffNorm Γ := by rw [mul_one, mul_one]

private theorem advForm_step_eq_value (Γ : Matrix (ι → α) (ι → α) ℝ)
    (u v : EuclideanSpace ℝ (ι → α))
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (ψ₀ : ValueState ι V W) (t : ℕ) :
    advForm Γ u v (fun x => runValue step U ψ₀ x t) -
        advForm Γ u v (fun x => runValue step U ψ₀ x (t + 1)) =
      (∑ i : ι, advForm (Γ.hadamard (diffMatrix i)) u v
        (fun x => querySlice i (runValue step U ψ₀ x t))) -
      (∑ i : ι, advForm (Γ.hadamard (diffMatrix i)) u v
        (fun x => querySlice i (valueOracle step x (runValue step U ψ₀ x t)))) := by
  have hdiff (x y : ι → α) :
      RCLike.re (inner ℂ (runValue step U ψ₀ x t) (runValue step U ψ₀ y t)) -
        RCLike.re (inner ℂ (runValue step U ψ₀ x (t + 1)) (runValue step U ψ₀ y (t + 1))) =
      ∑ i : ι, diffMatrix i x y *
        (RCLike.re (inner ℂ (querySlice i (runValue step U ψ₀ x t))
            (querySlice i (runValue step U ψ₀ y t))) -
          RCLike.re (inner ℂ (querySlice i (valueOracle step x (runValue step U ψ₀ x t)))
            (querySlice i (valueOracle step y (runValue step U ψ₀ y t))))) := by
    dsimp only [runValue]
    rw [(U (t + 1)).inner_map_map, inner_eq_sum_inner_querySlice (runValue step U ψ₀ x t),
      inner_eq_sum_inner_querySlice (valueOracle step x _), map_sum, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hxy : x i = y i
    · rw [inner_querySlice_valueOracle_of_eq step hxy, sub_self, diffMatrix_apply,
        ite_eq_right (not_not.2 hxy), zero_mul]
    · simp only [diffMatrix_apply, hxy, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]
  simp only [advForm, ← sum_sub_distrib, ← mul_sub, hdiff]
  sum_ring [Matrix.hadamard_apply]

private theorem advForm_step_sub_le_value (Γ : Matrix (ι → α) (ι → α) ℝ)
    (u v : EuclideanSpace ℝ (ι → α)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (t : ℕ) :
    |advForm Γ u v (fun x => runValue step U ψ₀ x t) -
      advForm Γ u v (fun x => runValue step U ψ₀ x (t + 1))| ≤
      2 * maxDiffNorm Γ := by
  rw [advForm_step_eq_value]
  have h1 := abs_sum_advForm_hadamard_le Γ u v hu hv
    (fun i x => querySlice i (runValue step U ψ₀ x t)) fun x => by
      rw [sum_sq_norm_querySlice, norm_runValue, hψ₀, one_pow]
  have h2 := abs_sum_advForm_hadamard_le Γ u v hu hv
    (fun i x => querySlice i (valueOracle step x (runValue step U ψ₀ x t))) fun x => by
      rw [sum_sq_norm_querySlice, LinearIsometryEquiv.norm_map, norm_runValue, hψ₀, one_pow]
  have htri := abs_sub_le
    (∑ i : ι, advForm (Γ.hadamard (diffMatrix i)) u v
      (fun x => querySlice i (runValue step U ψ₀ x t)))
    0
    (∑ i : ι, advForm (Γ.hadamard (diffMatrix i)) u v
      (fun x => querySlice i (valueOracle step x (runValue step U ψ₀ x t))))
  rw [sub_zero, zero_sub, abs_neg] at htri
  linarith

private theorem abs_inner_toEuclideanCLM_sub_advForm_le_value
    (Γ : Matrix (ι → α) (ι → α) ℝ)
    (u v : EuclideanSpace ℝ (ι → α)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) :
    |inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v) -
      advForm Γ u v (fun x => runValue step U ψ₀ x T)| ≤
      2 * T * maxDiffNorm Γ := by
  have h0 : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v) =
      advForm Γ u v (fun x => runValue step U ψ₀ x 0) := by
    have hinner : inner ℂ (U 0 ψ₀) (U 0 ψ₀) = (1 : ℂ) := by
      rw [LinearIsometry.inner_map_map, inner_self_eq_norm_sq_to_K, hψ₀]; norm_num
    sum_ring [Matrix.inner_toEuclideanCLM, advForm, runValue, hinner, dotProduct, Matrix.mulVec,
      RCLike.one_re]
  rw [h0, (sum_range_sub' (fun t => advForm Γ u v (fun x => runValue step U ψ₀ x t)) T).symm]
  calc |∑ t ∈ range T,
        (advForm Γ u v (fun x => runValue step U ψ₀ x t) -
          advForm Γ u v (fun x => runValue step U ψ₀ x (t + 1)))|
      ≤ ∑ _t ∈ range T, 2 * maxDiffNorm Γ := (abs_sum_le_sum_abs _ _).trans <|
          sum_le_sum fun t _ => advForm_step_sub_le_value Γ u v hu hv step U hψ₀ t
    _ = 2 * T * maxDiffNorm Γ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

private theorem advForm_proj_terms_le {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω]
    (Γ : Matrix κ κ ℝ) (u v : EuclideanSpace ℝ κ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (αs βs : κ → EuclideanSpace ℂ Ω) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (hnorm : ∀ x, ‖αs x‖ ^ 2 + ‖βs x‖ ^ 2 ≤ 1 ∧ ‖βs x‖ ^ 2 ≤ ε) :
    |∑ x, ∑ y, Γ x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (αs x) (βs y)) +
        ∑ x, ∑ y, Γ x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (βs x) (αs y))| ≤
      2 * √(ε * (1 - ε)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ∧
      |advForm Γ u v βs| ≤ ε * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ := by
  have hvec (w : EuclideanSpace ℝ κ) (hw : ‖w‖ ≤ 1) :
      (√(∑ x, (w.ofLp x * ‖αs x‖) ^ 2)) ^ 2 + ∑ x, (w.ofLp x * ‖βs x‖) ^ 2 ≤ 1 ∧
      ∑ x, (w.ofLp x * ‖βs x‖) ^ 2 ≤ ε := by
    have hw1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one w).1 hw
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← sum_add_distrib]
    refine ⟨(sum_le_sum fun x _ => ?_).trans hw1,
      (sum_le_sum fun x _ => ?_).trans <| by
        rw [← sum_mul]; exact (mul_le_mul_of_nonneg_right hw1 hε0).trans_eq (one_mul ε)⟩
    · calc (w.ofLp x * ‖αs x‖) ^ 2 + (w.ofLp x * ‖βs x‖) ^ 2
          = w.ofLp x ^ 2 * (‖αs x‖ ^ 2 + ‖βs x‖ ^ 2) := by ring
        _ ≤ w.ofLp x ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (hnorm x).1
    · rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hnorm x).2 (sq_nonneg _)
  have hAB := mul_add_mul_le_two_mul_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (hvec u hu).2 (hvec v hv).2 hε
    (hvec u hu).1 (hvec v hv).1
  have hBB : √(∑ x, (u.ofLp x * ‖βs x‖) ^ 2) * √(∑ y, (v.ofLp y * ‖βs y‖) ^ 2) ≤ ε :=
    (mul_le_mul (Real.sqrt_le_sqrt (hvec u hu).2) (Real.sqrt_le_sqrt (hvec v hv).2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hε0)
  refine ⟨(abs_add_le _ _).trans <| (add_le_add (abs_sum_mul_re_inner_le Γ u v αs βs)
      (abs_sum_mul_re_inner_le Γ u v βs αs)).trans <| ?_, ?_⟩
  · calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ * _ * _ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ * _ * _
        = (_ * _ + _ * _) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ := by ring
      _ ≤ 2 * √(ε * (1 - ε)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ :=
          mul_le_mul_of_nonneg_right hAB (norm_nonneg _)
  · exact (abs_sum_mul_re_inner_le Γ u v βs βs).trans <| by
      rw [mul_assoc, mul_comm ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖]
      exact mul_le_mul_of_nonneg_right hBB (norm_nonneg _)

private theorem abs_advForm_final_le_of_proj {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω]
    {P : κ → Prop} {Γ : Matrix κ κ ℝ}
    (hsupp : ∀ x y, Γ x y ≠ 0 → P x ∧ P y)
    (u v : EuclideanSpace ℝ κ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (φ : κ → EuclideanSpace ℂ Ω) (hφ : ∀ x, ‖φ x‖ = 1)
    (S_acc : κ → Finset Ω)
    (hdisj : ∀ x y, Γ x y ≠ 0 → Disjoint (S_acc x) (S_acc y))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (φ x) (S_acc x)) :
    |advForm Γ u v φ| ≤
      (2 * √(ε * (1 - ε)) + ε) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ∧
      (∀ _h : (∀ x y, Γ x y ≠ 0 → ∀ k, k ∉ S_acc x → k ∈ S_acc y),
        |advForm Γ u v φ| ≤
          2 * √(ε * (1 - ε)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖) := by
  classical
  let αs : κ → EuclideanSpace ℂ Ω := fun x =>
    if P x then projOutcomes (· ∈ S_acc x) (φ x) else 0
  let βs : κ → EuclideanSpace ℂ Ω := fun x =>
    if P x then projOutcomes (fun k => ¬(k ∈ S_acc x)) (φ x) else 0
  have hnorm_sq (x : κ) : ‖αs x‖ ^ 2 + ‖βs x‖ ^ 2 ≤ 1 ∧ ‖βs x‖ ^ 2 ≤ ε := by
    by_cases hx : P x
    · have hcomp : univ.filter (fun k => ¬(k ∈ S_acc x)) = (S_acc x)ᶜ :=
        ext fun _ => by simp only [mem_filter, mem_univ, true_and, mem_compl]
      simp only [αs, βs, hx, ↓reduceIte]
      rw [norm_projOutcomes_sq_mem, norm_projOutcomes_sq, hcomp, measureProb_compl, hφ x, one_pow]
      exact ⟨by linarith, by linarith [herr x hx]⟩
    · simp only [αs, βs, hx, ↓reduceIte, norm_zero, zero_pow two_ne_zero, add_zero, zero_le_one,
        hε0, and_self]
  have ⟨hcross, hββ⟩ := advForm_proj_terms_le Γ u v hu hv αs βs hε0 hε hnorm_sq
  have hsum_all : advForm Γ u v φ =
      (∑ x, ∑ y, Γ x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (αs x) (βs y)) +
        ∑ x, ∑ y, Γ x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (βs x) (αs y))) +
      advForm Γ u v βs := by
    simp only [advForm, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy0 : Γ x y = 0
    · simp only [hxy0, zero_mul, add_zero]
    · obtain ⟨hx, hy⟩ := hsupp x y hxy0
      have haa : inner ℂ (αs x) (αs y) = 0 := by
        simpa only [αs, hx, hy, ↓reduceIte] using inner_projOutcomes_eq_zero _ _
          (fun _ ⟨h1, h2⟩ => Finset.disjoint_left.1 (hdisj x y hxy0) h1 h2) _ _
      have hsplit {z : κ} (hz : P z) : φ z = αs z + βs z := by
        simpa only [αs, βs, hz, ↓reduceIte] using (projOutcomes_add_projOutcomes_not _ _).symm
      rw [hsplit hx, hsplit hy, inner_add_left, inner_add_right, inner_add_right, haa, zero_add,
        map_add, map_add]
      ring
  refine ⟨hsum_all ▸ (abs_add_le _ _).trans ((add_le_add hcross hββ).trans_eq (by ring)), ?_⟩
  intro hβ
  have hβzero : advForm Γ u v βs = 0 := sum_eq_zero fun x _ => sum_eq_zero fun y _ => by
    by_cases hxy0 : Γ x y = 0
    · simp only [hxy0, zero_mul]
    · obtain ⟨hx, hy⟩ := hsupp x y hxy0
      simp only [βs, hx, hy, ↓reduceIte, inner_projOutcomes_eq_zero
        (fun k => ¬(k ∈ S_acc x)) (fun k => ¬(k ∈ S_acc y))
        (fun k ⟨h1, h2⟩ => h2 (hβ x y hxy0 k h1)), map_zero, mul_zero]
  rwa [hsum_all, hβzero, add_zero]

private theorem one_sub_mul_opNorm_le_of_advForm_value
    (Γ : Matrix (ι → α) (ι → α) ℝ)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    {c : ℝ} (hc : 0 ≤ c)
    (hfin : ∀ u v : EuclideanSpace ℝ (ι → α), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |advForm Γ u v (fun x => runValue step U ψ₀ x T)| ≤
        c * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖) :
    (1 - c) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ 2 * T * maxDiffNorm Γ := by
  have hbound := Matrix.opNorm_toEuclideanCLM_le_of_inner Γ
    (C := c * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ + 2 * T * maxDiffNorm Γ)
    (add_nonneg (mul_nonneg hc (norm_nonneg _)) (mul_nonneg (by positivity) (maxDiffNorm_nonneg _)))
    fun u v hu hv => by
      linarith [(abs_le.1 (abs_inner_toEuclideanCLM_sub_advForm_le_value Γ u v hu hv
          step U hψ₀ T)).2,
        (abs_le.1 (hfin u v hu hv)).2]
  rw [sub_mul, one_mul]; linarith

private theorem c_mul_generalAdversaryRel_le {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {c : ℝ} {T : ℕ}
    (hc_mat : ∀ Γ : Matrix (ι → α) (ι → α) ℝ, Γ.IsSymm → IsRelAdversaryMatrix P R Γ →
      c * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ 2 * T * maxDiffNorm Γ) :
    c * generalAdversaryRel P R ≤ 2 * T := by
  rcases le_or_gt c 0 with hc0 | hcpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (generalAdversaryRel_nonneg P R)).trans
      (by positivity)
  · rw [← le_div_iff₀' hcpos]
    refine (generalAdversaryRel_le_iff (by positivity)).2 fun Γ hsym hΓ => ?_
    simpa only [div_mul_eq_mul_div, le_div_iff₀' hcpos] using hc_mat Γ hsym hΓ

private theorem c_mul_spectralAdversaryRel_le {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {c : ℝ} {T : ℕ}
    (hc_mat : ∀ Γ : Matrix (ι → α) (ι → α) ℝ, Γ.IsSymm → (∀ x y, 0 ≤ Γ x y) →
      IsRelAdversaryMatrix P R Γ →
      c * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ 2 * T * maxDiffNorm Γ) :
    c * spectralAdversaryRel P R ≤ 2 * T := by
  rcases le_or_gt c 0 with hc0 | hcpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (spectralAdversaryRel_nonneg P R)).trans
      (by positivity)
  · rw [← le_div_iff₀' hcpos]
    refine (spectralAdversaryRel_le_iff (by positivity)).2 fun Γ hsym hnonneg hΓ => ?_
    simpa only [div_mul_eq_mul_div, le_div_iff₀' hcpos] using hc_mat Γ hsym hnonneg hΓ

/-- **Negative-weight adversary matrix bound for arbitrary unitary value oracles**
(extending [HoyerLeeSpalek2007], Section 1.1, Theorem 2): for any real matrix `Γ` supported on
pairs `(x, y)` of inputs in `P` whose acceptance sets `S_acc x` and `S_acc y` are disjoint, if a
`T`-query value-query algorithm `(step, U, ψ₀)` accepts every `x ∈ P` in `S_acc x` with probability
at least `1 - ε` (`0 ≤ ε ≤ 1/2`), then
`(1 - 2√(ε(1-ε)) - ε) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ`. -/
theorem one_sub_mul_opNorm_le_general_value {P : (ι → α) → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hsupp : ∀ x y, Γ x y ≠ 0 → P x ∧ P y)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : (ι → α) → Finset (ι × V × W))
    (hdisj : ∀ x y, Γ x y ≠ 0 → Disjoint (S_acc x) (S_acc y))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) (S_acc x)) :
    (1 - 2 * √(ε * (1 - ε)) - ε) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤
      2 * T * maxDiffNorm Γ := by
  rw [sub_sub]
  exact one_sub_mul_opNorm_le_of_advForm_value Γ step U hψ₀ T
    (add_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hε0) fun u v hu hv =>
    (abs_advForm_final_le_of_proj hsupp u v hu hv _
      (fun x => by rw [norm_runValue, hψ₀]) S_acc hdisj hε0 hε herr).1

/-- **Negative-weight adversary lower bound `ADV±(P, R)` for relational problems on value oracles**:
`(1 - 2√(ε(1-ε)) - ε) ADV±(P, R) ≤ 2 T`. -/
theorem one_sub_mul_generalAdversaryRel_le_value {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : ι × V × W → β) (S_acc : (ι → α) → Finset (ι × V × W))
    (hvalid : ∀ x, P x → ∀ q ∈ S_acc x, R x (out q))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) (S_acc x)) :
    (1 - 2 * √(ε * (1 - ε)) - ε) * generalAdversaryRel P R ≤ 2 * T :=
  c_mul_generalAdversaryRel_le fun _ _ hΓ =>
    one_sub_mul_opNorm_le_general_value (fun x y hxy => ⟨(hΓ x y hxy).1, (hΓ x y hxy).2.1⟩)
      step U hψ₀ T S_acc
      (fun x y hxy => Finset.disjoint_left.2 fun q hqx hqy =>
        (hΓ x y hxy).2.2.2 (out q) ⟨hvalid x (hΓ x y hxy).1 q hqx,
          hvalid y (hΓ x y hxy).2.1 q hqy⟩)
      hε0 hε herr

/-- **Negative-weight adversary bound for Boolean functions on arbitrary unitary value oracles**
(extending [HoyerLeeSpalek2007], Section 1.1, Theorem 2):
`(1 - 2√(ε(1-ε))) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ`. -/
theorem one_sub_mul_opNorm_le_general_boolean_value {P : (ι → α) → Prop}
    {f : (ι → α) → Bool} {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsAdversaryMatrix P f Γ)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (ι × V × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (h₁ : ∀ x, P x → f x = true → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) S_acc)
    (h₀ : ∀ x, P x → f x = false → measureProb (runValue step U ψ₀ x T) S_acc ≤ ε) :
    (1 - 2 * √(ε * (1 - ε))) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤
      2 * T * maxDiffNorm Γ := by
  classical
  let S_x : (ι → α) → Finset (ι × V × W) := fun x => if f x then S_acc else S_accᶜ
  have herr : ∀ x, P x → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) (S_x x) := fun x hx => by
    cases hfx : f x
    · simp only [S_x, hfx, Bool.false_eq_true, ↓reduceIte, measureProb_compl, norm_runValue, hψ₀,
        one_pow]
      linarith [h₀ x hx hfx]
    · simpa only [S_x, hfx, ↓reduceIte] using h₁ x hx hfx
  exact one_sub_mul_opNorm_le_of_advForm_value Γ step U hψ₀ T
    (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) fun u v hu hv =>
    (abs_advForm_final_le_of_proj (fun x y hxy => ⟨(hΓ x y hxy).1, (hΓ x y hxy).2.1⟩)
      u v hu hv _ (fun x => by rw [norm_runValue, hψ₀]) S_x
      (fun x y hxy => by
        have hf := (hΓ x y hxy).2.2
        cases hfx : f x <;> cases hfy : f y <;>
          simp [S_x, hfx, hfy, disjoint_compl_left, disjoint_compl_right] at hf ⊢)
      hε0 hε herr).2
      fun x y hxy k hk => by
        have hf := (hΓ x y hxy).2.2
        cases hfx : f x <;> cases hfy : f y <;> simp_all [S_x]

/-- **Negative-weight adversary lower bound `ADV±(f)` for Boolean functions on value oracles**:
`(1 - 2√(ε(1-ε))) ADV±(f) ≤ 2 T`. -/
theorem one_sub_mul_generalAdversary_le_boolean_value {P : (ι → α) → Prop}
    {f : (ι → α) → Bool}
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (ι × V × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (h₁ : ∀ x, P x → f x = true → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) S_acc)
    (h₀ : ∀ x, P x → f x = false → measureProb (runValue step U ψ₀ x T) S_acc ≤ ε) :
    (1 - 2 * √(ε * (1 - ε))) * generalAdversary P f ≤ 2 * T :=
  c_mul_generalAdversaryRel_le fun _ _ hΓ =>
    one_sub_mul_opNorm_le_general_boolean_value
      (isAdversaryMatrix_iff_isRelAdversaryMatrix.2 hΓ) step U hψ₀ T S_acc hε0 hε h₁ h₀

/-- **Negative-weight adversary bound `ADV±(f)` for arbitrary output alphabets on value oracles**:
`(1 - 2√(ε(1-ε)) - ε) ADV±(f) ≤ 2 T`. -/
theorem one_sub_mul_generalAdversary_le_value {P : (ι → α) → Prop} {f : (ι → α) → β}
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_out : β → Finset (ι × V × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε)) - ε) * generalAdversary P f ≤ 2 * T :=
  c_mul_generalAdversaryRel_le fun _ _ hΓ =>
    let hΓ' := isAdversaryMatrix_iff_isRelAdversaryMatrix.2 hΓ
    one_sub_mul_opNorm_le_general_value (fun x y hxy => ⟨(hΓ' x y hxy).1, (hΓ' x y hxy).2.1⟩)
      step U hψ₀ T (fun x => S_out (f x)) (fun x y hxy => hdisj (hΓ' x y hxy).2.2) hε0 hε herr

/-- **Nonnegative spectral adversary matrix bound for arbitrary unitary value oracles**
([BarnumSaksSzegedy2003], as reviewed in [HoyerLeeSpalek2007], Section 1.1, Theorem 1): when
`0 ≤ Γ` and every pair in the support of `Γ` has final-state overlap at most `δ`,
`(1 - δ) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ`. -/
theorem one_sub_mul_opNorm_le_spectral_value {Γ : Matrix (ι → α) (ι → α) ℝ}
    (hnonneg : ∀ x y, 0 ≤ Γ x y)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) {δ : ℝ}
    (hδ : ∀ x y, Γ x y ≠ 0 → ‖inner ℂ (runValue step U ψ₀ x T) (runValue step U ψ₀ y T)‖ ≤ δ) :
    (1 - δ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ 2 * T * maxDiffNorm Γ := by
  by_cases hzero : Γ = 0
  · simpa [hzero] using mul_nonneg (by positivity) (maxDiffNorm_nonneg (0 : Matrix (ι → α) _ ℝ))
  have hδ0 : 0 ≤ δ := Classical.byContradiction fun hneg => hzero <| Matrix.ext fun x y =>
    Classical.byContradiction fun hxy => hneg ((norm_nonneg _).trans (hδ x y hxy))
  refine one_sub_mul_opNorm_le_of_advForm_value Γ step U hψ₀ T hδ0 fun u v hu hv => ?_
  calc |advForm Γ u v (fun x => runValue step U ψ₀ x T)|
      ≤ ∑ x, ∑ y, Γ x y * |u.ofLp x| * |v.ofLp y| * δ :=
        (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun x _ =>
          (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun y _ => by
            by_cases hxy : Γ x y = 0
            · simp only [hxy, zero_mul, abs_zero, le_refl]
            simp only [abs_mul, abs_of_nonneg (hnonneg x y)]
            exact mul_le_mul_of_nonneg_left ((RCLike.abs_re_le_norm _).trans (hδ x y hxy))
              (mul_nonneg (mul_nonneg (hnonneg x y) (abs_nonneg _)) (abs_nonneg _))
    _ = δ * inner ℝ (Matrix.absVec u) (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ (Matrix.absVec v)) := by
          sum_ring [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, Matrix.absVec_apply]
    _ ≤ δ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (Matrix.abs_inner_toEuclideanCLM_le_opNorm Γ
            (Matrix.norm_absVec_le hu) (Matrix.norm_absVec_le hv))) hδ0

/-- **Nonnegative spectral adversary lower bound `ADV(P, R)` on value oracles** from an overlap
bound `δ`: `(1 - δ) ADV(P, R) ≤ 2 T`. -/
theorem one_sub_mul_spectralAdversaryRel_le_of_inner_value {P : (ι → α) → Prop}
    {R : (ι → α) → β → Prop}
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) {δ : ℝ}
    (hδ : ∀ x y, P x → P y → x ≠ y → (∀ b, ¬(R x b ∧ R y b)) →
      ‖inner ℂ (runValue step U ψ₀ x T) (runValue step U ψ₀ y T)‖ ≤ δ) :
    (1 - δ) * spectralAdversaryRel P R ≤ 2 * T :=
  c_mul_spectralAdversaryRel_le fun _ _ hnonneg hΓ =>
    one_sub_mul_opNorm_le_spectral_value hnonneg step U hψ₀ T fun x y hxy =>
      let ⟨hx, hy, hne, hrel⟩ := hΓ x y hxy
      hδ x y hx hy hne hrel

/-- **Nonnegative spectral adversary lower bound `ADV(P, R)` on value oracles** for relational
problems with error at most `ε ≤ 1/2`: `(1 - 2√(ε(1-ε))) ADV(P, R) ≤ 2 T`. -/
theorem one_sub_mul_spectralAdversaryRel_le_value {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : ι × V × W → β) (S_acc : (ι → α) → Finset (ι × V × W))
    (hvalid : ∀ x, P x → ∀ q ∈ S_acc x, R x (out q))
    {ε : ℝ} (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) (S_acc x)) :
    (1 - 2 * √(ε * (1 - ε))) * spectralAdversaryRel P R ≤ 2 * T :=
  one_sub_mul_spectralAdversaryRel_le_of_inner_value step U hψ₀ T fun x y hx hy _ hrel =>
    norm_inner_le_two_mul_sqrt_of_disjoint (by rw [norm_runValue, hψ₀]) (by rw [norm_runValue, hψ₀])
      (Finset.disjoint_left.2 fun q hqx hqy => hrel (out q) ⟨hvalid x hx q hqx, hvalid y hy q hqy⟩)
      (herr x hx) (herr y hy) hε

/-- **Nonnegative spectral adversary lower bound `ADV(f)` on value oracles** for arbitrary output
alphabets with error probability at most `ε ≤ 1/2`: `(1 - 2√(ε(1-ε))) ADV(f) ≤ 2 T`. -/
theorem one_sub_mul_spectralAdversary_le_value {P : (ι → α) → Prop} {f : (ι → α) → β}
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_out : β → Finset (ι × V × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε))) * spectralAdversary P f ≤ 2 * T :=
  one_sub_mul_spectralAdversaryRel_le_of_inner_value step U hψ₀ T fun x y hx hy _ hrel =>
    norm_inner_le_two_mul_sqrt_of_disjoint (by rw [norm_runValue, hψ₀]) (by rw [norm_runValue, hψ₀])
      (hdisj fun hf => hrel (f x) ⟨rfl, hf.symm⟩) (herr x hx) (herr y hy) hε

end ProgressCore

section PhaseOracleSpecializations

variable {N : ℕ} {W : Type*} [Fintype W]

/-- **Negative-weight adversary bound for Boolean outputs** ([HoyerLeeSpalek2007], Theorem 2):
for any real matrix `Γ` supported on `{(x, y) | P x ∧ P y ∧ f x ≠ f y}` and any `T`-query
algorithm accepting `x ∈ P` with `f x = true` with probability at least `1 - ε` and accepting
`x ∈ P` with `f x = false` with probability at most `ε ≤ 1/2`,
`(1 - 2√(ε(1-ε))) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ`. -/
theorem one_sub_mul_opNorm_le_general_boolean {P : BitString N → Prop}
    {f : BitString N → Bool} {Γ : Matrix (BitString N) (BitString N) ℝ}
    (hΓ : IsAdversaryMatrix P f Γ)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin N × Bool × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (h₁ : ∀ x, P x → f x = true → 1 - ε ≤ measureProb (run U ψ₀ x T) S_acc)
    (h₀ : ∀ x, P x → f x = false → measureProb (run U ψ₀ x T) S_acc ≤ ε) :
    (1 - 2 * √(ε * (1 - ε))) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤
      2 * T * maxDiffNorm Γ :=
  one_sub_mul_opNorm_le_general_boolean_value hΓ phaseStep U hψ₀ T S_acc hε0 hε
    (by simpa only [runValue_phaseStep] using h₁) (by simpa only [runValue_phaseStep] using h₀)

/-- **Negative-weight adversary lower bound `ADV±(f)` for Boolean functions**
([HoyerLeeSpalek2007], Theorem 2): `(1 - 2√(ε(1-ε))) ADV±(f) ≤ 2 T`. -/
theorem one_sub_mul_generalAdversary_le_boolean {P : BitString N → Prop}
    {f : BitString N → Bool} (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin N × Bool × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (h₁ : ∀ x, P x → f x = true → 1 - ε ≤ measureProb (run U ψ₀ x T) S_acc)
    (h₀ : ∀ x, P x → f x = false → measureProb (run U ψ₀ x T) S_acc ≤ ε) :
    (1 - 2 * √(ε * (1 - ε))) * generalAdversary P f ≤ 2 * T :=
  one_sub_mul_generalAdversary_le_boolean_value phaseStep U hψ₀ T S_acc hε0 hε
    (by simpa only [runValue_phaseStep] using h₁) (by simpa only [runValue_phaseStep] using h₀)

/-- **Negative-weight adversary bound for arbitrary finite output alphabets**: if a `T`-query
algorithm outputs `f x` with probability at least `1 - ε` (`ε ≤ 1/2`) via pairwise disjoint
outcome regions `S_out a`, then `(1 - 2√(ε(1-ε)) - ε) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ`. -/
theorem one_sub_mul_opNorm_le_general {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} {Γ : Matrix (BitString N) (BitString N) ℝ}
    (hΓ : IsAdversaryMatrix P f Γ)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_out : α → Finset (Fin N × Bool × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (run U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε)) - ε) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤
      2 * T * maxDiffNorm Γ :=
  one_sub_mul_opNorm_le_general_value (fun x y hxy => ⟨(hΓ x y hxy).1, (hΓ x y hxy).2.1⟩)
    phaseStep U hψ₀ T (fun x => S_out (f x)) (fun x y hxy => hdisj (hΓ x y hxy).2.2) hε0 hε
    (by simpa only [runValue_phaseStep] using herr)

/-- Weakened form matching [HoyerLeeSpalek2007], Theorem 2:
`(1 - 2√(ε(1-ε)) - 2ε) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ`. -/
theorem one_sub_mul_opNorm_le_general_hls {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} {Γ : Matrix (BitString N) (BitString N) ℝ}
    (hΓ : IsAdversaryMatrix P f Γ)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_out : α → Finset (Fin N × Bool × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (run U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε)) - 2 * ε) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤
      2 * T * maxDiffNorm Γ := by
  have hb := one_sub_mul_opNorm_le_general hΓ U hψ₀ T S_out hdisj hε0 hε herr
  linarith [mul_le_mul_of_nonneg_right hε0 (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ))]

/-- **Negative-weight adversary bound `ADV±(f)` for finite outputs**:
`(1 - 2√(ε(1-ε)) - ε) ADV±(f) ≤ 2 T`. -/
theorem one_sub_mul_generalAdversary_le {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_out : α → Finset (Fin N × Bool × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (run U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε)) - ε) * generalAdversary P f ≤ 2 * T :=
  one_sub_mul_generalAdversary_le_value phaseStep U hψ₀ T S_out hdisj hε0 hε
    (by simpa only [runValue_phaseStep] using herr)

/-- Weakened form matching [HoyerLeeSpalek2007], Theorem 2:
`(1 - 2√(ε(1-ε)) - 2ε) ADV±(f) ≤ 2 T`. -/
theorem one_sub_mul_generalAdversary_le_hls {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_out : α → Finset (Fin N × Bool × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (run U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε)) - 2 * ε) * generalAdversary P f ≤ 2 * T := by
  have hb := one_sub_mul_generalAdversary_le U hψ₀ T S_out hdisj hε0 hε herr
  linarith [mul_le_mul_of_nonneg_right hε0 (generalAdversary_nonneg P f)]

/-- **Nonnegative spectral adversary matrix bound** ([BarnumSaksSzegedy2003], as reviewed in
[HoyerLeeSpalek2007], Section 1.1, Theorem 1): when `0 ≤ Γ` and `Γ` is supported on
`{(x, y) | P x ∧ P y ∧ f x ≠ f y}`, a final-state overlap bound `δ` yields
`(1 - δ) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ` for any output type `α`. -/
theorem one_sub_mul_opNorm_le_spectral {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} {Γ : Matrix (BitString N) (BitString N) ℝ}
    (hnonneg : ∀ x y, 0 ≤ Γ x y) (hΓ : IsAdversaryMatrix P f Γ)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    {δ : ℝ} (hδ : ∀ x y, P x → P y → f x ≠ f y →
      ‖inner ℂ (run U ψ₀ x T) (run U ψ₀ y T)‖ ≤ δ) :
    (1 - δ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ 2 * T * maxDiffNorm Γ :=
  one_sub_mul_opNorm_le_spectral_value hnonneg phaseStep U hψ₀ T fun x y hxy =>
    let ⟨hx, hy, hf⟩ := hΓ x y hxy
    by simpa only [runValue_phaseStep] using hδ x y hx hy hf

/-- **Nonnegative spectral adversary lower bound `ADV(f)`** ([BarnumSaksSzegedy2003],
Section 1.1 of [HoyerLeeSpalek2007]):
`(1 - δ) ADV(f) ≤ 2 T` from any final-state overlap bound `δ`. -/
theorem one_sub_mul_spectralAdversary_le_of_inner {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) {δ : ℝ}
    (hδ : ∀ x y, P x → P y → f x ≠ f y → ‖inner ℂ (run U ψ₀ x T) (run U ψ₀ y T)‖ ≤ δ) :
    (1 - δ) * spectralAdversary P f ≤ 2 * T :=
  one_sub_mul_spectralAdversaryRel_le_of_inner_value phaseStep U hψ₀ T fun x y hx hy _ hrel => by
    simpa only [runValue_phaseStep] using hδ x y hx hy fun hf => hrel (f x) ⟨rfl, hf.symm⟩

/-- **Nonnegative spectral adversary lower bound `ADV(f)`** for finite-output algorithms with
error probability at most `ε ≤ 1/2`: `(1 - 2√(ε(1-ε))) ADV(f) ≤ 2 T`. -/
theorem one_sub_mul_spectralAdversary_le {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_out : α → Finset (Fin N × Bool × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (run U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε))) * spectralAdversary P f ≤ 2 * T :=
  one_sub_mul_spectralAdversary_le_value phaseStep U hψ₀ T S_out hdisj hε
    (by simpa only [runValue_phaseStep] using herr)

end PhaseOracleSpecializations

section HierarchyAndBarriers

/-- **Spectral sensitivity is at most the nonnegative spectral adversary**
([AaronsonBenDavidKothariRaoTal2021], via the sensitivity-graph adjacency matrix):
`λ(f) ≤ ADV(f)`. -/
theorem spectralSensitivity_le_spectralAdversary {N : ℕ} (f : BooleanFunction N) :
    BitString.spectralSensitivity f ≤ spectralAdversary (fun _ => True) f := by
  let Γ := (BitString.sensitivityGraph f).adjMatrix ℝ
  have hsym : Γ.IsSymm := SimpleGraph.isSymm_adjMatrix _
  have hnonneg : ∀ x y, 0 ≤ Γ x y := fun x y => by
    simp only [Γ, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hΓ : IsAdversaryMatrix (fun _ => True) f Γ := fun x y hne => by
    obtain ⟨_, hi, rfl⟩ := BitString.sensitivityGraph_adj.1 (by simpa [Γ] using hne)
    exact ⟨trivial, trivial, hi.symm⟩
  have hmax : maxDiffNorm Γ ≤ 1 := (maxDiffNorm_le_iff zero_le_one).2 fun i => by
    have hrow (x : BitString N) : ∑ y, |(Γ.hadamard (diffMatrix i)) x y| ≤ 1 := by
      rw [Finset.sum_eq_single (Function.update x i (!x i))]
      · simp only [Matrix.hadamard_apply, Γ, SimpleGraph.adjMatrix_apply, diffMatrix_apply]
        split_ifs <;> norm_num
      · intro y _ hyne
        by_cases hadj : (BitString.sensitivityGraph f).Adj x y
        · obtain ⟨j, _, rfl⟩ := BitString.sensitivityGraph_adj.1 hadj
          simp [Function.update_of_ne (Ne.symm fun h : j = i => hyne (h ▸ rfl))]
        · simp [Γ, hadj]
      · exact fun hmem => absurd (mem_univ _) hmem
    refine (Matrix.opNorm_toEuclideanCLM_le_sqrt _ zero_le_one zero_le_one hrow fun y => ?_).trans
      (by norm_num)
    exact (sum_congr rfl fun x _ => by
      rw [Matrix.hadamard_apply, Matrix.hadamard_apply, ← Matrix.transpose_apply Γ x y, hsym.eq,
        ← Matrix.transpose_apply (diffMatrix i) x y, diffMatrix_transpose]).trans_le (hrow y)
  have hspec_le : BitString.spectralSensitivity f ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ :=
    BitString.spectralSensitivity_le_of_forall_sum_le (norm_nonneg _) fun u w _ _ hu1 hw1 => by
      rw [← BitString.inner_toEuclideanCLM_adjMatrix_sensitivityGraph]
      exact (le_abs_self _).trans <| Matrix.abs_inner_toEuclideanCLM_le_opNorm Γ
        ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one _).2 hu1.le)
        ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one _).2 hw1.le)
  rcases (maxDiffNorm_nonneg Γ).eq_or_lt with h0 | hm
  · exact (by simpa [eq_zero_of_maxDiffNorm_eq_zero hΓ h0.symm] using hspec_le :
      BitString.spectralSensitivity f ≤ 0).trans (spectralAdversary_nonneg _ _)
  · exact (hspec_le.trans_eq (div_one _).symm).trans <|
      (div_le_div_of_nonneg_left (norm_nonneg _) hm hmax).trans
        (le_spectralAdversary hsym hnonneg hΓ)

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Weight matrix `A[x, y] = ∑_{p ∈ S.R, p = (x, y)} S.w p` associated with a weight scheme. -/
private noncomputable def wsRaw (S : WeightScheme ι α) : Matrix (ι → α) (ι → α) ℝ :=
  Matrix.of fun x y => ∑ p ∈ S.R with p = (x, y), S.w p

/-- Normalized nonnegative symmetric matrix associated with a weight scheme `S`:
`Γ[x, y] = (A[x, y] + A[y, x]) / (z(x) z(y))` with `z(x) = √(wtFst x + wtSnd x)`. -/
private noncomputable def wsMatrix (S : WeightScheme ι α) : Matrix (ι → α) (ι → α) ℝ :=
  Matrix.of fun x y =>
    (wsRaw S x y + wsRaw S y x) / (√(S.wtFst x + S.wtSnd x) * √(S.wtFst y + S.wtSnd y))

omit [DecidableEq ι] [Fintype α] in
private theorem wsMatrix_isSymm (S : WeightScheme ι α) : (wsMatrix S).IsSymm :=
  Matrix.ext fun _ _ => by simp only [Matrix.transpose_apply, wsMatrix, Matrix.of_apply]; ring

omit [DecidableEq ι] [Fintype α] in
private theorem wsMatrix_nonneg (S : WeightScheme ι α) (x y : ι → α) : 0 ≤ wsMatrix S x y := by
  refine div_nonneg (add_nonneg ?_ ?_) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) <;>
    exact sum_nonneg fun p hp => S.w_nonneg p (mem_filter.1 hp).1

private theorem sum_wsRaw_mul (S : WeightScheme ι α) (g : (ι → α) → (ι → α) → ℝ) :
    ∑ x, ∑ y, wsRaw S x y * g x y = ∑ p ∈ S.R, S.w p * g p.1 p.2 := by
  calc ∑ x, ∑ y, wsRaw S x y * g x y
      = ∑ p ∈ S.R, ∑ x, ∑ y, if p = (x, y) then S.w p * g x y else 0 := by
          sum_ring [wsRaw, Matrix.of_apply, sum_filter, ite_mul, zero_mul]
    _ = ∑ p ∈ S.R, S.w p * g p.1 p.2 :=
          sum_congr rfl fun p _ => by
            rw [← Fintype.sum_prod_type (f := fun xy : (ι → α) × (ι → α) =>
              if p = xy then S.w p * g xy.1 xy.2 else 0), Fintype.sum_ite_eq]

omit [DecidableEq ι] [Fintype α] in
private theorem wsMatrix_isRelAdversary {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    (S : WeightScheme ι α)
    (hS : ∀ p ∈ S.R, P p.1 ∧ P p.2 ∧ p.1 ≠ p.2 ∧ ∀ b, ¬(R p.1 b ∧ R p.2 b)) :
    IsRelAdversaryMatrix P R (wsMatrix S) := by
  intro x y hne
  by_contra hbad
  refine hne ?_
  have hw0 {a b : ι → α} (hab : ¬(P a ∧ P b ∧ a ≠ b ∧ ∀ c, ¬(R a c ∧ R b c))) :
      wsRaw S a b = 0 :=
    sum_eq_zero fun p hp => by
      obtain ⟨hpR, rfl⟩ := mem_filter.1 hp
      exact absurd (hS _ hpR) hab
  simp only [wsMatrix, Matrix.of_apply, hw0 hbad,
    hw0 fun ⟨h1, h2, h3, h4⟩ => hbad ⟨h2, h1, h3.symm, fun c ⟨hc1, hc2⟩ => h4 c ⟨hc2, hc1⟩⟩,
    add_zero, zero_div]

omit [DecidableEq ι] [Fintype α] in
private theorem wsMatrix_mul_sqrt (S : WeightScheme ι α) (x y : ι → α) :
    wsMatrix S x y * (√(S.wtFst x + S.wtSnd x) * √(S.wtFst y + S.wtSnd y)) =
      wsRaw S x y + wsRaw S y x := by
  by_cases hz : √(S.wtFst x + S.wtSnd x) * √(S.wtFst y + S.wtSnd y) = 0
  · have hzero (u v : ι → α) (hzu : √(S.wtFst u + S.wtSnd u) = 0) :
        wsRaw S u v = 0 ∧ wsRaw S v u = 0 := by
      have hsum0 := Real.sqrt_eq_zero'.1 hzu
      have hf0 := (sum_eq_zero_iff_of_nonneg fun q hq => S.w_nonneg q (mem_filter.1 hq).1).1
        (by linarith [S.wtFst_nonneg u, S.wtSnd_nonneg u] : S.wtFst u = 0)
      have hs0 := (sum_eq_zero_iff_of_nonneg fun q hq => S.w_nonneg q (mem_filter.1 hq).1).1
        (by linarith [S.wtFst_nonneg u, S.wtSnd_nonneg u] : S.wtSnd u = 0)
      exact ⟨sum_eq_zero fun p hp => hf0 p
          (mem_filter.2 ⟨(mem_filter.1 hp).1, congrArg Prod.fst (mem_filter.1 hp).2⟩),
        sum_eq_zero fun p hp => hs0 p
          (mem_filter.2 ⟨(mem_filter.1 hp).1, congrArg Prod.snd (mem_filter.1 hp).2⟩)⟩
    obtain ⟨h1, h2⟩ := (mul_eq_zero.1 hz).elim (hzero x y) fun h => (hzero y x h).symm
    simp only [wsMatrix, Matrix.of_apply, h1, h2, add_zero, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ hz

private theorem wsMatrix_opNorm_ge_one (S : WeightScheme ι α) (hW : 0 < S.weightSum) :
    1 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (wsMatrix S)‖ := by
  let z : (ι → α) → ℝ := fun x => √(S.wtFst x + S.wtSnd x)
  let w₀ : EuclideanSpace ℝ (ι → α) := WithLp.toLp 2 fun x => z x / √(2 * S.weightSum)
  have hfst : ∑ x, S.wtFst x = S.weightSum :=
    sum_fiberwise_of_maps_to (s := S.R) (g := Prod.fst) (t := univ) (f := S.w)
      fun _ _ => mem_univ _
  have hsnd : ∑ y, S.wtSnd y = S.weightSum :=
    sum_fiberwise_of_maps_to (s := S.R) (g := Prod.snd) (t := univ) (f := S.w)
      fun _ _ => mem_univ _
  have hW2 : 0 ≤ 2 * S.weightSum := by positivity
  have hw₀ : ‖w₀‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg w₀) two_ne_zero).1 <| by
    simp only [EuclideanSpace.real_norm_sq_eq, w₀, z, div_pow,
      Real.sq_sqrt (add_nonneg (S.wtFst_nonneg _) (S.wtSnd_nonneg _)), Real.sq_sqrt hW2,
      ← sum_div, sum_add_distrib, hfst, hsnd, ← two_mul]
    exact div_self (by positivity)
  have hA_sum : ∑ x, ∑ y, wsRaw S x y = S.weightSum := by
    simpa only [mul_one, WeightScheme.weightSum] using sum_wsRaw_mul S fun _ _ => 1
  have hray : inner ℝ w₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) (wsMatrix S) w₀) = 1 := by
    rw [Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec, w₀, mul_sum]
    calc ∑ x, ∑ y, (z x / √(2 * S.weightSum)) * (wsMatrix S x y * (z y / √(2 * S.weightSum)))
        = (∑ x, ∑ y, (wsRaw S x y + wsRaw S y x)) / (2 * S.weightSum) := by
            simp_rw [sum_div]
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
            rw [← mul_div_assoc, div_mul_div_comm, mul_left_comm (z x), wsMatrix_mul_sqrt,
              Real.mul_self_sqrt hW2]
      _ = 1 := by
            simp_rw [Finset.sum_add_distrib]
            rw [hA_sum, sum_comm (f := fun x y => wsRaw S y x), hA_sum, ← two_mul]
            exact div_self (by positivity)
  exact hray.symm.trans_le
    ((le_abs_self _).trans (Matrix.abs_inner_toEuclideanCLM_le_opNorm (wsMatrix S) hw₀.le hw₀.le))

private theorem wsMatrix_hadamard_bilin_eq (S : WeightScheme ι α) (i : ι)
    (a b : EuclideanSpace ℝ (ι → α)) :
    ∑ x, ∑ y, wsMatrix S x y * diffMatrix i x y * (|a.ofLp x| * |b.ofLp y|) =
      ∑ p ∈ S.R with p.1 i ≠ p.2 i,
        (S.w p / (√(S.wtFst p.1 + S.wtSnd p.1) * √(S.wtFst p.2 + S.wtSnd p.2))) *
          (|a.ofLp p.1| * |b.ofLp p.2| + |a.ofLp p.2| * |b.ofLp p.1|) := by
  let z : (ι → α) → ℝ := fun x => √(S.wtFst x + S.wtSnd x)
  let g (x y : ι → α) : ℝ := diffMatrix i x y * (|a.ofLp x| * |b.ofLp y|) / (z x * z y)
  calc ∑ x, ∑ y, wsMatrix S x y * diffMatrix i x y * (|a.ofLp x| * |b.ofLp y|)
      = (∑ x, ∑ y, wsRaw S x y * g x y) + (∑ x, ∑ y, wsRaw S y x * g x y) := by
          sum_ring [wsMatrix, Matrix.of_apply, z, g]
    _ = (∑ x, ∑ y, wsRaw S x y * g x y) + (∑ y, ∑ x, wsRaw S y x * g x y) := by
          rw [sum_comm (f := fun x y => wsRaw S y x * g x y)]
    _ = ∑ p ∈ S.R, S.w p * (g p.1 p.2 + g p.2 p.1) := by
          rw [sum_wsRaw_mul, sum_wsRaw_mul]
          sum_ring
    _ = ∑ p ∈ S.R with p.1 i ≠ p.2 i,
          (S.w p / (z p.1 * z p.2)) *
            (|a.ofLp p.1| * |b.ofLp p.2| + |a.ofLp p.2| * |b.ofLp p.1|) := by
          rw [sum_filter]
          refine sum_congr rfl fun p _ => ?_
          simp only [g, diffMatrix_apply, ne_comm]
          split_ifs with hpi
          · ring
          · simp only [zero_mul, zero_div, add_zero, mul_zero]

private theorem sum_fiber_endpoint_le (S : WeightScheme ι α) (i : ι)
    (k : (ι → α) × (ι → α) → (ι → α))
    (wt : (ι → α) → ℝ) (hwt : ∀ x, 0 ≤ wt x)
    (g : (ι → α) × (ι → α) → ℝ) (φ : (ι → α) → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ x ∈ S.R.image k, (∑ p ∈ S.R with p.1 i ≠ p.2 i ∧ k p = x, g p) ≤ K * wt x) :
    ∑ p ∈ S.R with p.1 i ≠ p.2 i, φ (k p) * g p / (S.wtFst (k p) + S.wtSnd (k p)) ≤
      K * ∑ x, φ x * (wt x / (S.wtFst x + S.wtSnd x)) := by
  rw [← sum_fiberwise_of_maps_to (s := S.R.filter fun p => p.1 i ≠ p.2 i)
    (g := k) (t := univ) (fun _ _ => mem_univ _), mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hfiber : ∑ p ∈ (S.R.filter fun p => p.1 i ≠ p.2 i) with k p = x,
      φ (k p) * g p / (S.wtFst (k p) + S.wtSnd (k p)) =
      φ x * (∑ p ∈ S.R with p.1 i ≠ p.2 i ∧ k p = x, g p) / (S.wtFst x + S.wtSnd x) := by
    rw [mul_sum, sum_div]
    refine sum_congr (by ext p; simp only [mem_filter, and_assoc]) fun p hp => ?_
    rw [(mem_filter.1 hp).2.2]
  rw [hfiber]
  have hle : ∑ p ∈ S.R with p.1 i ≠ p.2 i ∧ k p = x, g p ≤ K * wt x := by
    by_cases hxk : x ∈ S.R.image k
    · exact hbd x hxk
    · rw [sum_eq_zero fun p hp =>
        absurd (mem_image.2 ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2.2⟩) hxk]
      exact mul_nonneg hK (hwt x)
  calc φ x * (∑ p ∈ S.R with p.1 i ≠ p.2 i ∧ k p = x, g p) / (S.wtFst x + S.wtSnd x)
      ≤ φ x * (K * wt x) / (S.wtFst x + S.wtSnd x) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (hφ x))
            (add_nonneg (S.wtFst_nonneg x) (S.wtSnd_nonneg x))
    _ = K * (φ x * (wt x / (S.wtFst x + S.wtSnd x))) := by ring

omit [DecidableEq ι] [Fintype α] in
private theorem wsMatrix_pair_bound (S : WeightScheme ι α) (i : ι)
    (a b : EuclideanSpace ℝ (ι → α)) {c : ℝ} (hc : 0 < c)
    (p : (ι → α) × (ι → α)) (hp : p ∈ S.R.filter fun p => p.1 i ≠ p.2 i) :
    (S.w p / (√(S.wtFst p.1 + S.wtSnd p.1) * √(S.wtFst p.2 + S.wtSnd p.2))) *
        (|a.ofLp p.1| * |b.ofLp p.2| + |a.ofLp p.2| * |b.ofLp p.1|) ≤
      ((a.ofLp p.1 ^ 2 + b.ofLp p.1 ^ 2) * (c * S.u p i) / (S.wtFst p.1 + S.wtSnd p.1) +
        (a.ofLp p.2 ^ 2 + b.ofLp p.2 ^ 2) * (S.v p i / c) / (S.wtFst p.2 + S.wtSnd p.2)) / 2 := by
  obtain ⟨hpR, hpi⟩ := mem_filter.1 hp
  have hu0 := S.u_nonneg p hpR i hpi
  have hv0 := S.v_nonneg p hpR i hpi
  have hwt1 := add_nonneg (S.wtFst_nonneg p.1) (S.wtSnd_nonneg p.1)
  have hwt2 := add_nonneg (S.wtFst_nonneg p.2) (S.wtSnd_nonneg p.2)
  set u' := (c * S.u p i) / (S.wtFst p.1 + S.wtSnd p.1)
  set v' := (S.v p i / c) / (S.wtFst p.2 + S.wtSnd p.2)
  have hsq : (S.w p / (√(S.wtFst p.1 + S.wtSnd p.1) * √(S.wtFst p.2 + S.wtSnd p.2))) ^ 2 ≤
      u' * v' := by
    rcases (S.w_nonneg p hpR).eq_or_lt with hw0 | _
    · rw [← hw0, zero_div, zero_pow two_ne_zero]; positivity
    · rw [div_pow, mul_pow, Real.sq_sqrt hwt1, Real.sq_sqrt hwt2]
      refine (div_le_div_of_nonneg_right (S.sq_le p hpR i hpi)
        (mul_nonneg hwt1 hwt2)).trans_eq ?_
      dsimp only [u', v']
      rw [div_mul_div_comm, mul_comm c (S.u p i), mul_assoc (S.u p i), mul_comm c,
        div_mul_cancel₀ _ hc.ne']
  have h1 := two_mul_mul_le_of_sq_le_mul (abs_nonneg (a.ofLp p.1)) (abs_nonneg (b.ofLp p.2))
    (by positivity) (by positivity) hsq
  have h2 := two_mul_mul_le_of_sq_le_mul (abs_nonneg (b.ofLp p.1)) (abs_nonneg (a.ofLp p.2))
    (by positivity) (by positivity) hsq
  simp only [sq_abs, u', v'] at h1 h2
  rw [mul_div_assoc (_ + _), mul_div_assoc (_ + _), add_mul, add_mul, mul_comm (a.ofLp p.1 ^ 2),
    mul_comm (b.ofLp p.1 ^ 2), mul_comm (a.ofLp p.2 ^ 2), mul_comm (b.ofLp p.2 ^ 2)]
  linarith

private theorem wsMatrix_maxDiffNorm_le (S : WeightScheme ι α) {vA vB : ℝ}
    (hvA : 0 < vA) (hvB : 0 < vB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, S.loadFst x i ≤ vA * S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, S.loadSnd y i ≤ vB * S.wtSnd y) :
    maxDiffNorm (wsMatrix S) ≤ √(vA * vB) := by
  set c := √vB / √vA
  have hc : 0 < c := div_pos (Real.sqrt_pos.2 hvB) (Real.sqrt_pos.2 hvA)
  have hc_eq : c * vA = √(vA * vB) := by real_log [c]
  have hc_eq' : vB / c = √(vA * vB) := by real_log [c]
  refine (maxDiffNorm_le_iff (Real.sqrt_nonneg _)).2 fun i =>
    Matrix.opNorm_toEuclideanCLM_le_of_inner _ (Real.sqrt_nonneg _) fun a b ha hb => ?_
  rw [Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, mul_sum, Matrix.hadamard_apply]
  let φ : (ι → α) → ℝ := fun x => a.ofLp x ^ 2 + b.ofLp x ^ 2
  have hφ : ∀ x, 0 ≤ φ x := fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc ∑ x, ∑ y, a.ofLp x * (wsMatrix S x y * diffMatrix i x y * b.ofLp y)
      ≤ ∑ p ∈ S.R with p.1 i ≠ p.2 i,
          (S.w p / (√(S.wtFst p.1 + S.wtSnd p.1) * √(S.wtFst p.2 + S.wtSnd p.2))) *
            (|a.ofLp p.1| * |b.ofLp p.2| + |a.ofLp p.2| * |b.ofLp p.1|) := by
        rw [← wsMatrix_hadamard_bilin_eq]
        exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul _ _))
            (mul_nonneg (wsMatrix_nonneg S x y)
              (by rw [diffMatrix_apply]; split_ifs <;> norm_num))).trans_eq' (by ring)
    _ ≤ (√(vA * vB) * (∑ x, φ x * (S.wtFst x / (S.wtFst x + S.wtSnd x)) +
          ∑ y, φ y * (S.wtSnd y / (S.wtFst y + S.wtSnd y)))) / 2 := by
        refine (sum_le_sum fun p hp => wsMatrix_pair_bound S i a b hc p hp).trans ?_
        rw [← sum_div, sum_add_distrib, mul_add]
        refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) zero_le_two
        · exact sum_fiber_endpoint_le S i Prod.fst S.wtFst S.wtFst_nonneg (fun p => c * S.u p i)
            φ hφ (Real.sqrt_nonneg _) fun x hx => by
              rw [← mul_sum]; exact (mul_le_mul_of_nonneg_left (hA x hx i) hc.le).trans_eq
                (by rw [← mul_assoc, hc_eq])
        · exact sum_fiber_endpoint_le S i Prod.snd S.wtSnd S.wtSnd_nonneg (fun p => S.v p i / c)
            φ hφ (Real.sqrt_nonneg _) fun y hy => by
              rw [← sum_div]; exact (div_le_div_of_nonneg_right (hB y hy i) hc.le).trans_eq
                (by rw [mul_div_right_comm, hc_eq'])
    _ ≤ √(vA * vB) * 2 / 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by
        rw [← sum_add_distrib]
        calc ∑ x, (φ x * (S.wtFst x / (S.wtFst x + S.wtSnd x)) +
              φ x * (S.wtSnd x / (S.wtFst x + S.wtSnd x)))
            ≤ ∑ x, φ x := sum_le_sum fun x _ => by
                by_cases hs : S.wtFst x + S.wtSnd x = 0
                · simp only [hs, div_zero, mul_zero, add_zero]; positivity
                · rw [← mul_add, ← add_div, div_self hs, mul_one]
          _ ≤ 2 := by
                simp only [φ, sum_add_distrib]
                linarith [(EuclideanSpace.norm_le_one_iff_sum_sq_le_one a).1 ha,
                  (EuclideanSpace.norm_le_one_iff_sum_sq_le_one b).1 hb])
        (Real.sqrt_nonneg _)) zero_le_two
    _ = √(vA * vB) := by ring

/-- **Weighted bounds are at most the relational spectral adversary** (original proof /
[HoyerLeeSpalek2007]): any `WeightScheme ι α` supported on distinguishing pairs of `(P, R)` with
`0 < S.weightSum` and `mA · loadFst x i ≤ wtFst x`, `mB · loadSnd y i ≤ wtSnd y` satisfies
`√(mA · mB) ≤ ADV(P, R)`. -/
theorem WeightScheme.le_spectralAdversaryRel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    (S : WeightScheme ι α) (hW : 0 < S.weightSum)
    (hS : ∀ p ∈ S.R, P p.1 ∧ P p.2 ∧ p.1 ≠ p.2 ∧ ∀ b, ¬(R p.1 b ∧ R p.2 b))
    {mA mB : ℝ} (hmA : 0 ≤ mA) (hmB : 0 ≤ mB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, mA * S.loadFst x i ≤ S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, mB * S.loadSnd y i ≤ S.wtSnd y) :
    √(mA * mB) ≤ spectralAdversaryRel P R := by
  rcases hmA.eq_or_lt with rfl | hmA_pos
  · simp only [zero_mul, Real.sqrt_zero, spectralAdversaryRel_nonneg]
  rcases hmB.eq_or_lt with rfl | hmB_pos
  · simp only [mul_zero, Real.sqrt_zero, spectralAdversaryRel_nonneg]
  let Γ := wsMatrix S
  have hΓ : IsRelAdversaryMatrix P R Γ := wsMatrix_isRelAdversary S hS
  have hnorm1 : 1 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ := wsMatrix_opNorm_ge_one S hW
  have hmax : maxDiffNorm Γ ≤ (√(mA * mB))⁻¹ := by
    rw [← Real.sqrt_inv, mul_inv]
    exact wsMatrix_maxDiffNorm_le S (inv_pos.2 hmA_pos) (inv_pos.2 hmB_pos)
      (fun x hx i => by rw [inv_mul_eq_div, le_div_iff₀' hmA_pos]; exact hA x hx i)
      (fun y hy i => by rw [inv_mul_eq_div, le_div_iff₀' hmB_pos]; exact hB y hy i)
  have hm_pos : 0 < maxDiffNorm Γ := (maxDiffNorm_nonneg Γ).lt_of_ne fun h0 => by
    simp only [eq_zero_of_maxDiffNorm_eq_zero_rel hΓ h0.symm, map_zero, norm_zero] at hnorm1
    linarith
  calc √(mA * mB) ≤ 1 / maxDiffNorm Γ := by
        rw [one_div]; exact (le_inv_comm₀ hm_pos (Real.sqrt_pos.2 (mul_pos hmA_pos hmB_pos))).1 hmax
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ := by gcongr
    _ ≤ spectralAdversaryRel P R :=
        _root_.Cslib.Quantum.le_spectralAdversaryRel (wsMatrix_isSymm S) (wsMatrix_nonneg S) hΓ

/-- **Weighted bounds are at most the spectral adversary** (original proof /
[HoyerLeeSpalek2007]): any `WeightScheme ι α` supported on `{(x, y) | P x ∧ P y ∧ f x ≠ f y}`
with `0 < S.weightSum` and `mA · loadFst x i ≤ wtFst x`, `mB · loadSnd y i ≤ wtSnd y` satisfies
`√(mA · mB) ≤ ADV(f)`. -/
theorem WeightScheme.le_spectralAdversary {P : (ι → α) → Prop} {f : (ι → α) → β}
    (S : WeightScheme ι α) (hW : 0 < S.weightSum)
    (hS : ∀ p ∈ S.R, P p.1 ∧ P p.2 ∧ f p.1 ≠ f p.2)
    {mA mB : ℝ} (hmA : 0 ≤ mA) (hmB : 0 ≤ mB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, mA * S.loadFst x i ≤ S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, mB * S.loadSnd y i ≤ S.wtSnd y) :
    √(mA * mB) ≤ spectralAdversary P f :=
  S.le_spectralAdversaryRel hW (fun p hp =>
    let ⟨h1, h2, hf⟩ := hS p hp
    ⟨h1, h2, fun h => hf (congrArg f h), fun _ ⟨hb1, hb2⟩ => hf (hb1.trans hb2.symm)⟩)
    hmA hmB hA hB

/-- **Hamming-distance barrier for nonnegative adversary matrices** (property-testing / distance
barrier noted in [HoyerLeeSpalek2007], Section 7.2): if `0 ≤ Γ` and every nonzero entry
`(x, y)` has Hamming distance at least `k`, then `k · ‖Γ‖ ≤ |ι| · maxDiffNorm Γ`. -/
theorem mul_opNorm_le_mul_maxDiffNorm_of_hammingDist_ge
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hnonneg : ∀ x y, 0 ≤ Γ x y) {k : ℕ}
    (hk : ∀ x y, Γ x y ≠ 0 → k ≤ #{i : ι | x i ≠ y i}) :
    (k : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ (Fintype.card ι : ℝ) * maxDiffNorm Γ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa only [Nat.cast_zero, zero_mul] using
      mul_nonneg (Nat.cast_nonneg _) (maxDiffNorm_nonneg Γ)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos
  have hnorm_le := Matrix.opNorm_toEuclideanCLM_le_of_inner Γ
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (maxDiffNorm_nonneg _)) hk0.le)
    fun u v hu hv => (le_div_iff₀' hk0).2 <| by
      have huPos := Matrix.norm_absVec_le hu
      have hvPos := Matrix.norm_absVec_le hv
      calc (k : ℝ) * inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v)
          ≤ (k : ℝ) * inner ℝ (Matrix.absVec u)
              (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ (Matrix.absVec v)) :=
            mul_le_mul_of_nonneg_left (Matrix.inner_toEuclideanCLM_le_absVec hnonneg u v) hk0.le
        _ ≤ ∑ i : ι, inner ℝ (Matrix.absVec u) (Matrix.toEuclideanCLM (𝕜 := ℝ)
              (Γ.hadamard (diffMatrix i)) (Matrix.absVec v)) := by
            simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, mul_sum,
              Matrix.absVec_apply, Matrix.hadamard_apply]
            conv_rhs => rw [sum_comm]; enter [2, x]; rw [sum_comm]
            refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
            simp only [← sum_mul, ← mul_sum]
            by_cases hxy0 : Γ x y = 0
            · simp only [hxy0, mul_zero, zero_mul, le_refl]
            · have hdiff : (k : ℝ) ≤ ∑ i : ι, diffMatrix i x y := by
                simpa only [← Finset.sum_boole, diffMatrix_apply] using
                  (Nat.cast_le (α := ℝ)).2 (hk x y hxy0)
              convert mul_le_mul_of_nonneg_right hdiff
                (mul_nonneg (mul_nonneg (hnonneg x y) (abs_nonneg (u.ofLp x)))
                  (abs_nonneg (v.ofLp y))) using 1 <;> ring
        _ ≤ (Fintype.card ι : ℝ) * maxDiffNorm Γ := (sum_le_sum fun i _ => ((le_abs_self _).trans
              (Matrix.abs_inner_toEuclideanCLM_le_opNorm _ huPos hvPos)).trans
              (norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γ i)).trans_eq
              (by simp only [sum_const, card_univ, nsmul_eq_mul])
  exact (le_div_iff₀' hk0).1 hnorm_le

/-- **Hamming-distance barrier on `ADV(P, R)`**: if every distinguishing pair `(x, y)` of valid
inputs has Hamming distance at least `k > 0`, then `ADV(P, R) ≤ |ι| / k`. -/
theorem spectralAdversaryRel_le_div_of_hammingDist_ge {P : (ι → α) → Prop}
    {R : (ι → α) → β → Prop} {k : ℕ} (hk0 : 0 < k)
    (hk : ∀ x y, P x → P y → x ≠ y → (∀ b, ¬(R x b ∧ R y b)) → k ≤ #{i : ι | x i ≠ y i}) :
    spectralAdversaryRel P R ≤ (Fintype.card ι : ℝ) / k := by
  refine (spectralAdversaryRel_le_iff (by positivity)).2 fun Γ _ hnonneg hΓ => ?_
  simpa only [div_mul_eq_mul_div, le_div_iff₀' (Nat.cast_pos (α := ℝ).2 hk0)] using
    mul_opNorm_le_mul_maxDiffNorm_of_hammingDist_ge hnonneg fun x y hxy =>
      let ⟨hx, hy, hne, hrel⟩ := hΓ x y hxy
      hk x y hx hy hne hrel

/-- **Hamming-distance barrier on `ADV(f)`**: if every distinguishing pair `(x, y)` of valid
inputs has Hamming distance at least `k > 0`, then `ADV(f) ≤ |ι| / k`. -/
theorem spectralAdversary_le_div_of_hammingDist_ge {P : (ι → α) → Prop}
    {f : (ι → α) → β} {k : ℕ} (hk0 : 0 < k)
    (hk : ∀ x y, P x → P y → f x ≠ f y → k ≤ #{i : ι | x i ≠ y i}) :
    spectralAdversary P f ≤ (Fintype.card ι : ℝ) / k :=
  spectralAdversaryRel_le_div_of_hammingDist_ge hk0 fun x y hx hy _ hrel =>
    hk x y hx hy fun hf => hrel (f x) ⟨rfl, hf.symm⟩

end HierarchyAndBarriers

end Cslib.Quantum
