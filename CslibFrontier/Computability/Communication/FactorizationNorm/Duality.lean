/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Grothendieck
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Spectral and Trace-Norm Duality for `γ₂`

This module proves weighted spectral and trace-norm duality bounds for the canonical `γ₂`
factorization norm (`HasFactorNorm`, `gamma2Norm`) from
`CslibFrontier.Computability.Communication.Grothendieck` [LinialShraibman2009]:

1. Weighted spectral duality (`HasFactorNorm.abs_sum_mul_le_weighted_l2_opNorm` and
   `abs_sum_mul_le_gamma2Norm_mul_weighted_l2_opNorm`): for any real row/column weights `a, b` and
   real matrix `M`, `|∑ x, ∑ y, F x y * (a x * b y * M x y)| ≤ γ₂(F) · ‖a‖₂ · ‖b‖₂ · ‖M‖`.
2. Weighted and unweighted trace-norm bounds (`traceNorm_weighted_le_gamma2Norm_mul`,
   `traceNorm_weighted_prob_le_gamma2Norm`, and `traceNorm_le_gamma2Norm_mul_sqrt_card`), proved by
   embedding any real matrix into a complex block matrix and extracting the real part of a polar
   unitary from `Matrix.traceNorm_eq_max_re_trace`.

## Main results

* `Cslib.Communication.HasFactorNorm.abs_sum_mul_le_weighted_l2_opNorm`,
  `Cslib.Communication.abs_sum_mul_le_gamma2Norm_mul_weighted_l2_opNorm`: weighted spectral
  duality for `γ₂`.
* `Cslib.Communication.traceNorm_weighted_le_gamma2Norm_mul`,
  `Cslib.Communication.traceNorm_weighted_prob_le_gamma2Norm`,
  `Cslib.Communication.traceNorm_le_gamma2Norm_mul_sqrt_card`: weighted and unweighted trace-norm
  lower bounds on `γ₂` [LinialShraibman2009].

## References

* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
-/

public section

namespace Cslib.Communication

open Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private theorem sum_sqrt_weighted_sq_le {Z : Type*} [Fintype Z] {d : ℕ}
    (w : Z → ℝ) (z : Z → EuclideanSpace ℝ (Fin d)) {R : ℝ} (hz : ∀ i, ‖z i‖ ≤ R) :
    ∑ k : Fin d, (Real.sqrt (∑ i : Z, (w i * (z i).ofLp k) ^ 2)) ^ 2 ≤
      R ^ 2 * ∑ i : Z, w i ^ 2 := by
  have hsq (k : Fin d) :
      (Real.sqrt (∑ i : Z, (w i * (z i).ofLp k) ^ 2)) ^ 2 =
        ∑ i : Z, w i ^ 2 * (z i).ofLp k ^ 2 := by
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact sum_congr rfl fun i _ => mul_pow _ _ 2
  simp_rw [hsq]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  have hnorm : ∑ k : Fin d, (z i).ofLp k ^ 2 ≤ R ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg (z i)) (hz i) 2
  calc w i ^ 2 * ∑ k : Fin d, (z i).ofLp k ^ 2
      ≤ w i ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = R ^ 2 * w i ^ 2 := mul_comm _ _

/-- **Weighted spectral factorization bound**: for any `HasFactorNorm B F`, real row/column
weights `a : X → ℝ`, `b : Y → ℝ`, and real matrix `M : Matrix X Y ℝ`,
`|∑ x, ∑ y, F x y * (a x * b y * M x y)| ≤ B * √(∑ x, a x ^ 2) * √(∑ y, b y ^ 2) * ‖M‖`. -/
theorem HasFactorNorm.abs_sum_mul_le_weighted_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {B : ℝ} {F M : Matrix X Y ℝ} (hF : HasFactorNorm B F)
    (a : X → ℝ) (b : Y → ℝ) :
    |∑ x : X, ∑ y : Y, F x y * (a x * b y * M x y)| ≤
      B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖M‖ := by
  rcases hF with ⟨hB, d, u, v, hu, hv, hF_eq⟩
  have hrew :
      ∑ x : X, ∑ y : Y, F x y * (a x * b y * M x y) =
      ∑ k : Fin d, ∑ x : X, ∑ y : Y,
        (a x * (u x).ofLp k) * M x y * (b y * (v y).ofLp k) := by
    sum_ring [hF_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  have htri :
      |∑ x : X, ∑ y : Y, F x y * (a x * b y * M x y)| ≤
      ∑ k : Fin d, ‖M‖ *
        Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2) *
        Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2) := by
    rw [hrew]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    exact Matrix.abs_sum_mul_le_l2_opNorm M (fun x => a x * (u x).ofLp k)
      (fun y => b y * (v y).ofLp k)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin d))
    (fun k => Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2))
    (fun k => Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2))
  have hsum_u :
      ∑ k : Fin d, (Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2)) ^ 2 ≤
        ∑ x : X, a x ^ 2 := by
    simpa only [one_pow, one_mul] using sum_sqrt_weighted_sq_le a u hu
  have hsum_v :
      ∑ k : Fin d, (Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2)) ^ 2 ≤
        B ^ 2 * ∑ y : Y, b y ^ 2 :=
    sum_sqrt_weighted_sq_le b v hv
  have hstep :
      ∑ k : Fin d,
          Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2) *
          Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2) ≤
        B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) := by
    refine hcs.trans ?_
    have h1 := Real.sqrt_le_sqrt hsum_u
    have h2 := (Real.sqrt_le_sqrt hsum_v).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB])
    calc Real.sqrt (∑ k : Fin d, (Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2)) ^ 2) *
          Real.sqrt (∑ k : Fin d, (Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2)) ^ 2)
        ≤ Real.sqrt (∑ x : X, a x ^ 2) * (B * Real.sqrt (∑ y : Y, b y ^ 2)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) := by ring
  refine htri.trans ?_
  have hfac :
      ∑ k : Fin d, ‖M‖ *
          Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2) *
          Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2) =
      ‖M‖ * ∑ k : Fin d,
          Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2) *
          Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [hfac]
  calc ‖M‖ * ∑ k : Fin d,
          Real.sqrt (∑ x : X, (a x * (u x).ofLp k) ^ 2) *
          Real.sqrt (∑ y : Y, (b y * (v y).ofLp k) ^ 2)
      ≤ ‖M‖ * (B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep (norm_nonneg M)
    _ = B * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖M‖ := by ring

/-- **Weighted spectral bound for `gamma2Norm`**:
`|∑ x, ∑ y, F x y * (a x * b y * M x y)| ≤ gamma2Norm F * ‖a‖₂ * ‖b‖₂ * ‖M‖`. -/
theorem abs_sum_mul_le_gamma2Norm_mul_weighted_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (F M : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) :
    |∑ x : X, ∑ y : Y, F x y * (a x * b y * M x y)| ≤
      gamma2Norm F * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖M‖ := by
  have h := le_gamma2Norm_mul
    (c := Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖M‖)
    F fun B hB => by
      simpa only [mul_assoc] using hB.abs_sum_mul_le_weighted_l2_opNorm (M := M) a b
  simpa only [mul_assoc] using h

/-- Every real rectangular matrix `W : Matrix X Y ℝ` admits a real dual witness `Q : Matrix X Y ℝ`
with `‖Q‖ ≤ 1` achieving `∑ x, ∑ y, W x y * Q x y = (W.map Complex.ofReal).traceNorm`. -/
private theorem exists_l2_opNorm_le_one_sum_eq_traceNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (W : Matrix X Y ℝ) :
    ∃ Q : Matrix X Y ℝ, ‖Q‖ ≤ 1 ∧
      ∑ x : X, ∑ y : Y, W x y * Q x y = (W.map Complex.ofReal).traceNorm := by
  classical
  let WC : Matrix X Y ℂ := W.map Complex.ofReal
  let B : Matrix (X ⊕ Y) (X ⊕ Y) ℂ := Matrix.fromBlocks 0 WC 0 0
  have hB_tr : B.traceNorm = WC.traceNorm := by
    have hprod : Bᴴ * B = Matrix.fromBlocks 0 0 0 (WCᴴ * WC) := by
      simp [B, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hsqrt : CFC.sqrt (Bᴴ * B) = Matrix.fromBlocks 0 0 0 (CFC.sqrt (WCᴴ * WC)) := by
      rw [hprod]
      apply CFC.sqrt_unique
      · simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
          CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self WC).nonneg]
      · exact (Matrix.fromBlocks_posSemidef_diagonal 0 (CFC.sqrt (WCᴴ * WC))
          Matrix.PosSemidef.zero
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))).nonneg
    unfold Matrix.traceNorm
    rw [hsqrt]
    simp [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks]
  obtain ⟨U, hU, hU_eq, _⟩ := B.traceNorm_eq_max_re_trace
  let Q : Matrix X Y ℝ := Matrix.of fun x y => (U (Sum.inl x) (Sum.inr y)).re
  refine ⟨Q, ?_, ?_⟩
  · -- Operator norm `‖Q‖ ≤ 1` because `Q` is the real part of a block of the unitary matrix `U`.
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    let vC : EuclideanSpace ℂ (X ⊕ Y) :=
      WithLp.toLp 2 (Sum.elim (fun _ => (0 : ℂ)) (fun y => (v.ofLp y : ℂ)))
    have hvC_norm : ‖vC‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp [vC]
    have hUv_norm : ‖U.toEuclideanLin vC‖ = ‖vC‖ :=
      ((Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU) vC
    have hQv_le :
        ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap Q) v‖ ^ 2 ≤
        ‖U.toEuclideanLin vC‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hnonneg : 0 ≤ ∑ y : Y, ‖(U.toEuclideanLin vC).ofLp (Sum.inr y)‖ ^ 2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      have hle_left :
          ∑ x : X, (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans
            LinearMap.toContinuousLinearMap Q) v).ofLp x ^ 2 ≤
          ∑ x : X, ‖(U.toEuclideanLin vC).ofLp (Sum.inl x)‖ ^ 2 := by
        refine sum_le_sum fun x _ => ?_
        have hcoord :
            (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans
              LinearMap.toContinuousLinearMap Q) v).ofLp x =
            ((U.toEuclideanLin vC).ofLp (Sum.inl x)).re := by
          change (Q *ᵥ v.ofLp) x = ((U *ᵥ vC.ofLp) (Sum.inl x)).re
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Complex.re_sum, vC, Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, zero_add]
          refine sum_congr rfl fun y _ => ?_
          simp [Q, Complex.mul_re]
        rw [hcoord]
        have hre : |((U.toEuclideanLin vC).ofLp (Sum.inl x)).re| ≤
            ‖(U.toEuclideanLin vC).ofLp (Sum.inl x)‖ := Complex.abs_re_le_norm _
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hre 2
        simpa [sq_abs] using hsq
      linarith
    rw [hUv_norm, hvC_norm] at hQv_le
    exact le_of_sq_le_sq hQv_le (norm_nonneg v)
  · -- Trace overlap `(Uᴴ * B).trace.re = ∑ x, ∑ y, W x y * Q x y`.
    rw [← hB_tr, ← hU_eq, Matrix.trace, Fintype.sum_sum_type, Complex.add_re,
      Complex.re_sum, Complex.re_sum]
    simp only [Matrix.diag_apply]
    have hzero_l : ∑ x : X, ((Uᴴ * B) (Sum.inl x) (Sum.inl x)).re = 0 := by
      refine sum_eq_zero fun x _ => ?_
      simp [B, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks]
    rw [hzero_l, zero_add, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply, B,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
      sum_const_zero, add_zero, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [WC, Matrix.map_apply, Q, Matrix.of_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re]
    ring

/-- **Weighted trace-norm duality for `γ₂`** [LinialShraibman2009]: for any real matrix
`A` and real row/column weights `a : X → ℝ`, `b : Y → ℝ`,
`‖diag(a) · A · diag(b)‖_tr ≤ γ₂(A) · ‖a‖₂ · ‖b‖₂`. -/
theorem traceNorm_weighted_le_gamma2Norm_mul
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X Y ℝ) (a : X → ℝ) (b : Y → ℝ) :
    ((Matrix.of fun x y => a x * b y * A x y).map Complex.ofReal).traceNorm ≤
      gamma2Norm A * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) := by
  let W : Matrix X Y ℝ := Matrix.of fun x y => a x * b y * A x y
  obtain ⟨Q, hQ_norm, hQ_tr⟩ := exists_l2_opNorm_le_one_sum_eq_traceNorm W
  have hspec := abs_sum_mul_le_gamma2Norm_mul_weighted_l2_opNorm A Q a b
  have hsum_eq : ∑ x : X, ∑ y : Y, W x y * Q x y = ∑ x : X, ∑ y : Y, A x y * (a x * b y * Q x y) :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [W, Matrix.of_apply]; ring
  calc (W.map Complex.ofReal).traceNorm
      = ∑ x : X, ∑ y : Y, W x y * Q x y := hQ_tr.symm
    _ ≤ |∑ x : X, ∑ y : Y, A x y * (a x * b y * Q x y)| := hsum_eq ▸ le_abs_self _
    _ ≤ gamma2Norm A * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * ‖Q‖ := hspec
    _ ≤ gamma2Norm A * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hQ_norm (mul_nonneg (mul_nonneg (gamma2Norm_nonneg A)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    _ = gamma2Norm A * Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ y : Y, b y ^ 2) := mul_one _

/-- **Probability-weighted trace-norm lower bound for `γ₂`** [LinialShraibman2009]: for any
probability weights `p : X → ℝ`, `q : Y → ℝ` (`0 ≤ p`, `0 ≤ q`, `∑ p = 1`, `∑ q = 1`),
`‖diag(√p) · A · diag(√q)‖_tr ≤ γ₂(A)`. -/
theorem traceNorm_weighted_prob_le_gamma2Norm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X Y ℝ) {p : X → ℝ} {q : Y → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ y, 0 ≤ q y)
    (hp1 : ∑ x : X, p x = 1) (hq1 : ∑ y : Y, q y = 1) :
    ((Matrix.of fun x y => Real.sqrt (p x) * Real.sqrt (q y) * A x y).map
        Complex.ofReal).traceNorm ≤
      gamma2Norm A := by
  have h := traceNorm_weighted_le_gamma2Norm_mul A
    (fun x => Real.sqrt (p x)) (fun y => Real.sqrt (q y))
  have hsp : ∑ x : X, Real.sqrt (p x) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hp0 _)]; exact hp1
  have hsq : ∑ y : Y, Real.sqrt (q y) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hq0 _)]; exact hq1
  rw [hsp, hsq, Real.sqrt_one, mul_one, mul_one] at h
  exact h

/-- **Unweighted trace-norm lower bound for `γ₂`**:
`‖A‖_tr ≤ γ₂(A) · √(|X| · |Y|)`. -/
theorem traceNorm_le_gamma2Norm_mul_sqrt_card
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X Y ℝ) :
    (A.map Complex.ofReal).traceNorm ≤
      gamma2Norm A * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  have h := traceNorm_weighted_le_gamma2Norm_mul A (fun _ => 1) (fun _ => 1)
  have hA : (Matrix.of fun x y => (1 : ℝ) * 1 * A x y) = A := by ext x y; simp
  rw [hA] at h
  have h1 : ∑ _x : X, (1 : ℝ) ^ 2 = (Fintype.card X : ℝ) := by simp
  have h2 : ∑ _y : Y, (1 : ℝ) ^ 2 = (Fintype.card Y : ℝ) := by simp
  rw [h1, h2, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)] at h
  exact h

end Cslib.Communication
