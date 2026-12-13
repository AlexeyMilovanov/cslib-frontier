/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.SpectralAdversary.Definitions
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
-- Re-exported for callers proving overlap bounds (`norm_inner_le_two_mul_sqrt_*`).
public import CslibFrontier.Foundations.Quantum.Measurement.Overlap -- shake: keep
import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
import CslibFrontier.Foundations.Quantum.Measurement.ReadoutOverlap
import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import CslibFrontier.Tactic.SumRing

/-!
# Bilinear progress bounds for spectral adversary proofs
Value-oracle spectral and negative-weight adversary bounds (`one_sub_mul_*_value`;
[BarnumSaksSzegedy2003]; [HoyerLeeSpalek2007], §1.1, Theorems 1–2).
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
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)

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
      simp [inner_self_eq_norm_sq_to_K, hψ₀]
    sum_ring [Matrix.inner_toEuclideanCLM, advForm, runValue, hinner, dotProduct, Matrix.mulVec,
      RCLike.one_re]
  rw [h0, (sum_range_sub' (fun t => advForm Γ u v (fun x => runValue step U ψ₀ x t)) T).symm]
  calc |∑ t ∈ range T,
        (advForm Γ u v (fun x => runValue step U ψ₀ x t) -
          advForm Γ u v (fun x => runValue step U ψ₀ x (t + 1)))|
      ≤ ∑ _t ∈ range T, 2 * maxDiffNorm Γ := (abs_sum_le_sum_abs _ _).trans <|
          sum_le_sum fun t _ => advForm_step_sub_le_value Γ u v hu hv step U hψ₀ t
    _ = 2 * T * maxDiffNorm Γ := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, mul_comm (T : ℝ) 2]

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
      (sum_le_sum fun x _ => (mul_pow _ _ _).trans_le
        (mul_le_mul_of_nonneg_left (hnorm x).2 (sq_nonneg _))).trans ?_⟩
    · calc (w.ofLp x * ‖αs x‖) ^ 2 + (w.ofLp x * ‖βs x‖) ^ 2
          = w.ofLp x ^ 2 * (‖αs x‖ ^ 2 + ‖βs x‖ ^ 2) := by ring
        _ ≤ w.ofLp x ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (hnorm x).1
    · rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right hw1 hε0).trans_eq (one_mul ε)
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
  linarith [hbound, sub_mul 1 c ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖]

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
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) (out : ι × V × W → β)
    (S_acc : (ι → α) → Finset (ι × V × W)) (hvalid : ∀ x, P x → ∀ q ∈ S_acc x, R x (out q))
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
  (generalAdversary_eq_rel P f).symm ▸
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
  (generalAdversary_eq_rel P f).symm ▸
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
    {R : (ι → α) → β → Prop} (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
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
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) (out : ι × V × W → β)
    (S_acc : (ι → α) → Finset (ι × V × W)) (hvalid : ∀ x, P x → ∀ q ∈ S_acc x, R x (out q))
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
  (spectralAdversary_eq_rel P f).symm ▸
    one_sub_mul_spectralAdversaryRel_le_of_inner_value step U hψ₀ T fun x y hx hy _ hrel =>
      norm_inner_le_two_mul_sqrt_of_disjoint (by rw [norm_runValue, hψ₀])
        (by rw [norm_runValue, hψ₀]) (hdisj fun hf => hrel (f x) ⟨rfl, hf.symm⟩)
        (herr x hx) (herr y hy) hε

end ProgressCore

end Cslib.Quantum
