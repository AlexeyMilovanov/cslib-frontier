/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elliptical potential and log-determinant matrix inequalities

This module proves the matrix determinant lemma and log-determinant (elliptical potential) bounds
used in Online Newton Step and linear-bandit analyses [Hazan2022, HazanAgarwalKale2007]:

* `det_sub_vecMulVec_self`: rank-one downdate determinant identity
  `(M - vecMulVec v v).det = (1 - v ⬝ᵥ (M⁻¹ *ᵥ v)) * M.det` for positive definite `M`.
* `log_det_le_card_mul_log_trace_div`: eigenvalue AM–GM inequality in logarithmic form,
  `Real.log A.det ≤ d * Real.log (A.trace / d)` for positive definite `d × d` matrices `A`.
* `regularizedGram_posDef`: positive definiteness of the regularized outer-product matrix
  `ε • 1 + ∑ s < t, vecMulVec (g s) (g s)`.
* `elliptical_potential_le`: closed-form elliptical potential lemma
  `∑ t < T, g_tᵀ A_{t+1}⁻¹ g_t ≤ d * log (1 + T * G ^ 2 / (d * ε))` for bounded vectors
  `‖g t‖ ≤ G`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.OCO.det_sub_vecMulVec_self`: rank-one matrix determinant
  lemma.
* `Cslib.MachineLearning.OnlineLearning.OCO.log_det_le_card_mul_log_trace_div`: log-determinant /
  trace AM–GM bound.
* `Cslib.MachineLearning.OnlineLearning.OCO.regularizedGram_posDef`: positive definiteness of
  regularized Gram matrices.
* `Cslib.MachineLearning.OnlineLearning.OCO.elliptical_potential_le`: elliptical potential bound.

## References

Exact section, lemma, and theorem numbers in the sources below are unverified against primary PDFs.

* [E. Hazan, *Introduction to Online Convex Optimization*, 2nd ed.][Hazan2022] (locators unverified)
* [E. Hazan, A. Agarwal, S. Kale, *Logarithmic Regret Algorithms for Online Convex
  Optimization*][HazanAgarwalKale2007] (locators unverified)
-/

public section

open Finset Matrix Real

namespace Cslib.MachineLearning.OnlineLearning.OCO

variable {d : ℕ}

/-- Rank-one downdate determinant identity (matrix determinant lemma): for positive definite `M`
and any `v : Fin d → ℝ`, `(M - vecMulVec v v).det = (1 - v ⬝ᵥ (M⁻¹ *ᵥ v)) * M.det`. -/
theorem det_sub_vecMulVec_self {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (v : Fin d → ℝ) :
    (M - vecMulVec v v).det = (1 - v ⬝ᵥ (M⁻¹ *ᵥ v)) * M.det := by
  have hMM : M * M⁻¹ = 1 := mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hMT : Mᵀ = M := hM.isHermitian.isSymm.eq
  have hU : vecMulVec (-v) (M⁻¹ *ᵥ v) * M = -vecMulVec v v := by
    rw [vecMulVec_mul, ← mulVec_transpose, hMT, mulVec_mulVec, hMM, one_mulVec, neg_vecMulVec]
  have hfac : M - vecMulVec v v = (1 + vecMulVec (-v) (M⁻¹ *ᵥ v)) * M := by
    rw [Matrix.add_mul, Matrix.one_mul, hU, sub_eq_add_neg]
  rw [hfac, Matrix.det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    dotProduct_neg, dotProduct_comm]
  ring

/-- Eigenvalue AM–GM inequality in logarithmic form: for a positive definite `d × d` matrix `A`
with `0 < d`, `Real.log A.det ≤ d * Real.log (A.trace / d)`. -/
theorem log_det_le_card_mul_log_trace_div {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (hd : 0 < d) :
    Real.log A.det ≤ (d : ℝ) * Real.log (A.trace / d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdet_eq : A.det = ∏ i : Fin d, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.det_eq_prod_eigenvalues
  have htr_eq : A.trace = ∑ i : Fin d, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.trace_eq_sum_eigenvalues
  have heig_pos := hA.eigenvalues_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set μ := A.trace / d
  have htr_pos : 0 < A.trace := hA.trace_pos
  have hμ_pos : 0 < μ := div_pos htr_pos hd_pos
  have hsum_le : ∑ i : Fin d, (Real.log (hA.isHermitian.eigenvalues i) - Real.log μ) ≤ 0 :=
    calc _ = ∑ i : Fin d, Real.log (hA.isHermitian.eigenvalues i / μ) :=
          Finset.sum_congr rfl fun i _ => (Real.log_div (heig_pos i).ne' hμ_pos.ne').symm
      _ ≤ ∑ i : Fin d, (hA.isHermitian.eigenvalues i / μ - 1) :=
          Finset.sum_le_sum fun i _ =>
            Real.log_le_sub_one_of_pos (div_pos (heig_pos i) hμ_pos)
      _ = A.trace / μ - (d : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← htr_eq, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = 0 := by
          dsimp only [μ]
          field_simp [htr_pos.ne']
          ring
  rw [hdet_eq, Real.log_prod fun i _ => (heig_pos i).ne']
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_le
  linarith

/-- The regularized outer-product Gram matrix `ε • 1 + ∑ s < t, g_s g_sᵀ` is positive definite for
every `ε > 0`. -/
theorem regularizedGram_posDef {ε : ℝ} (hε : 0 < ε) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (ε • (1 : Matrix (Fin d) (Fin d) ℝ) +
      ∑ s ∈ range t, vecMulVec (g s).ofLp (g s).ofLp).PosDef :=
  (Matrix.PosDef.one.smul hε).add_posSemidef <|
    Matrix.posSemidef_sum (range t) fun s _ => by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (g s).ofLp

/-- Exact trace of the regularized outer-product Gram matrix `ε • 1 + ∑ s < T, g_s g_sᵀ`. -/
private theorem trace_regularizedGram_eq (ε : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    (ε • (1 : Matrix (Fin d) (Fin d) ℝ) +
      ∑ s ∈ range T, vecMulVec (g s).ofLp (g s).ofLp).trace =
      (d : ℝ) * ε + ∑ s ∈ range T, ‖g s‖ ^ 2 := by
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, mul_comm ε (d : ℝ), Matrix.trace_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by
    simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]

/-- Telescoping log-determinant bound for regularized outer-product matrices: for
`A t = ε • 1 + ∑ s < t, g_s g_sᵀ` with `ε > 0`,
`∑ t < T, g_tᵀ A_{t+1}⁻¹ g_t ≤ log det(A_T) - log det(A_0)`. -/
private theorem elliptical_potential_le_log_det_sub {ε : ℝ} (hε : 0 < ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    let A : ℕ → Matrix (Fin d) (Fin d) ℝ :=
      fun t => ε • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ∑ s ∈ range t, vecMulVec (g s).ofLp (g s).ofLp
    ∑ t ∈ range T, (g t).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (g t).ofLp) ≤
      Real.log (A T).det - Real.log (A 0).det := by
  intro A
  refine (sum_le_sum fun t _ => ?_).trans_eq (sum_range_sub (fun t => Real.log (A t).det) T)
  have hdiff : A (t + 1) - vecMulVec (g t).ofLp (g t).ofLp = A t := by
    simp only [A, sum_range_succ]; abel
  have hdet := hdiff ▸ det_sub_vecMulVec_self (regularizedGram_posDef hε g (t + 1)) (g t).ofLp
  have hdet1_pos : 0 < (A (t + 1)).det := (regularizedGram_posDef hε g (t + 1)).det_pos
  have hdet0_pos : 0 < (A t).det := (regularizedGram_posDef hε g t).det_pos
  have hratio : 1 - (g t).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (g t).ofLp) =
      (A t).det / (A (t + 1)).det := (eq_div_iff hdet1_pos.ne').mpr hdet.symm
  have hlog := Real.log_le_sub_one_of_pos (hratio ▸ div_pos hdet0_pos hdet1_pos)
  rw [hratio, Real.log_div hdet0_pos.ne' hdet1_pos.ne'] at hlog
  linarith

/-- **Elliptical potential / log-determinant lemma** [Hazan2022, HazanAgarwalKale2007]: for
`A t = ε • 1 + ∑ s < t, vecMulVec (g s) (g s)` with `ε > 0`, `0 < d`, and `‖g t‖ ≤ G` for `t < T`,
`∑ t < T, g tᵀ A (t + 1)⁻¹ g t ≤ d * log (1 + T * G ^ 2 / (d * ε))`. -/
theorem elliptical_potential_le {ε G : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hG : ∀ t < T, ‖g t‖ ≤ G) :
    let A : ℕ → Matrix (Fin d) (Fin d) ℝ :=
      fun t => ε • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ∑ s ∈ range t, vecMulVec (g s).ofLp (g s).ofLp
    ∑ t ∈ range T, (g t).ofLp ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ (g t).ofLp) ≤
      (d : ℝ) * Real.log (1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε)) := by
  intro A
  have hAT_pd : (A T).PosDef := regularizedGram_posDef hε g T
  have htele := elliptical_potential_le_log_det_sub hε g T
  have hA0_det : Real.log (A 0).det = (d : ℝ) * Real.log ε := by
    simp only [A, range_zero, sum_empty, add_zero, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one, Real.log_pow]
  have htr : (A T).trace ≤ (d : ℝ) * ε + (T : ℝ) * G ^ 2 := by
    rw [trace_regularizedGram_eq]
    have hgs : ∑ s ∈ range T, ‖g s‖ ^ 2 ≤ (T : ℝ) * G ^ 2 :=
      (sum_le_sum fun s hs =>
        pow_le_pow_left₀ (norm_nonneg _) (hG s (mem_range.mp hs)) 2).trans_eq (by simp)
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have htr_pos : 0 < (A T).trace := hAT_pd.trace_pos
  have hlog_mono : Real.log ((A T).trace / (d : ℝ)) - Real.log ε ≤
      Real.log (1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε)) := by
    rw [← Real.log_div (div_pos htr_pos hd_pos).ne' hε.ne', div_div]
    refine Real.log_le_log (div_pos htr_pos (mul_pos hd_pos hε)) ?_
    rw [show 1 + (T : ℝ) * G ^ 2 / ((d : ℝ) * ε) =
        ((d : ℝ) * ε + (T : ℝ) * G ^ 2) / ((d : ℝ) * ε) by field_simp]
    exact div_le_div_of_nonneg_right htr (by positivity)
  linarith [htele, hA0_det, log_det_le_card_mul_log_trace_div hAT_pd hd,
    mul_le_mul_of_nonneg_left hlog_mono hd_pos.le]

end Cslib.MachineLearning.OnlineLearning.OCO
