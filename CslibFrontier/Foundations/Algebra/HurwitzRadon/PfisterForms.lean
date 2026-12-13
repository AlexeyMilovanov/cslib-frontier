/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.HurwitzRadon.Basic

import CslibFrontier.Foundations.Algebra.HurwitzRadon.RadonHurwitz
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp

/-!
# Pfister Multiplicative Quadratic Forms and the `16`-Square Separation

This module formalizes A. Pfister's (1965) inductive orthogonal similitude construction for diagonal
`m`-fold Pfister forms `⟨⟨d_0, …, d_{m-1}⟩⟩` over an arbitrary field `K` in all characteristics
(including characteristic `2` and isotropic vectors), derives `2 ^ m`-square product closure and
the sharp `16`-square rational-vs-bilinear separation against `radon_hurwitz_composition_iff`, and
proves multiplicativity, nonzero-value inversion, and odd-characteristic isotropic universality for
general `m`-fold Pfister forms.

## Main definitions

* `Cslib.Algebra.HurwitzRadonPfister.pfisterWeight`: diagonal weights
  `∏_{r : testBit i r} d_r` of the `m`-fold Pfister form `⟨⟨d_0, …, d_{m-1}⟩⟩`.
* `Cslib.Algebra.HurwitzRadonPfister.pfisterEval`: evaluation
  `∑_{i < 2^m} pfisterWeight d i * x_i²` of the `m`-fold Pfister form.

## Main results

* `Cslib.Algebra.HurwitzRadonPfister.pfister_orthogonal_similitude`: all-characteristic orthogonal
  `2 ^ m × 2 ^ m` similitude for any vector `a : Fin (2 ^ m) → K`.
* `Cslib.Algebra.HurwitzRadonPfister.pfister_two_pow_sum_sq_mul`: product closure of sums of
  `2 ^ m` squares over every field `K`.
* `Cslib.Algebra.HurwitzRadonPfister.sixteen_squares_rational_not_bilinear`: sharp `16`-square
  separation over every field with `(2 : K) ≠ 0` (rational `16`-square product closure and bilinear
  `(9, 16, 16)` composition hold, while bilinear `(10, 16, 16)` and `(16, 16, 16)` fail).
* `Cslib.Algebra.HurwitzRadonPfister.pfister_form_mul_and_universal`: multiplicativity, inverse
  closure of nonzero values, and odd-characteristic isotropic universality for general `m`-fold
  Pfister forms.

## Implementation notes

* `pfister_diag_similitude` maintains both `Mᵀ W M = q • W` and its dual `M W⁻¹ Mᵀ = q • W⁻¹`
  simultaneously in the block induction step, splitting cleanly on whether the first half `α` is
  nonzero or zero so the construction holds even for isotropic vectors and in characteristic `2`.
* Degenerate Pfister forms with some `d r = 0` are reduced to `m`-fold forms via the bit-swap
  involution `swapBitsEquiv r (Fin.last m)` rather than requiring `d r ≠ 0` for multiplicativity.

## References

* A. Pfister, *Zur Darstellung von `-1` als Summe von Quadraten in einem Körper*,
  J. London Math. Soc. 40 (1965), 159–165.
* A. Pfister, *Multiplikative quadratische Formen*, Arch. Math. (Basel) 16 (1965), 363–370.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  Amer. Math. Soc., 2005 (Ch. X).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.HurwitzRadonPfister

open scoped BigOperators

universe u

/-! ### 1. Pfister diagonal weights and splitting lemmas -/

section PfisterWeights

variable {K : Type u} [CommRing K]

/-- Diagonal weight `∏_{r : testBit i r} d_r` of the `m`-fold Pfister form `⟨⟨d_0, …, d_{m-1}⟩⟩`. -/
@[expose] def pfisterWeight {m : ℕ} (d : Fin m → K) (i : Fin (2 ^ m)) : K :=
  ∏ r : Fin m, if i.val.testBit r.val then d r else 1

/-- Evaluation `∑_{i < 2^m} pfisterWeight d i * x_i²` of the `m`-fold Pfister form. -/
@[expose] def pfisterEval {m : ℕ} (d : Fin m → K) (x : Fin (2 ^ m) → K) : K :=
  ∑ i : Fin (2 ^ m), pfisterWeight d i * x i ^ 2

private def twoPowSplitEquiv (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

private theorem pfisterWeight_split_inl {m : ℕ} (d : Fin (m + 1) → K) (j : Fin (2 ^ m)) :
    pfisterWeight d (twoPowSplitEquiv m (Sum.inl j)) =
      pfisterWeight (fun r : Fin m => d r.castSucc) j := by
  unfold pfisterWeight
  rw [Fin.prod_univ_castSucc]
  have hval : (twoPowSplitEquiv m (Sum.inl j)).val = j.val := by
    simp [twoPowSplitEquiv]
  rw [hval, Fin.val_last, Nat.testBit_lt_two_pow j.isLt]
  simp

private theorem pfisterWeight_split_inr {m : ℕ} (d : Fin (m + 1) → K) (j : Fin (2 ^ m)) :
    pfisterWeight d (twoPowSplitEquiv m (Sum.inr j)) =
      d (Fin.last m) * pfisterWeight (fun r : Fin m => d r.castSucc) j := by
  unfold pfisterWeight
  rw [Fin.prod_univ_castSucc]
  have hval : (twoPowSplitEquiv m (Sum.inr j)).val = 2 ^ m + j.val := by
    simp [twoPowSplitEquiv, add_comm]
  rw [hval, Fin.val_last, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow j.isLt,
    Bool.not_false, ite_eq_left rfl, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Fin.val_castSucc, Nat.testBit_two_pow_add_gt r.isLt]

private theorem pfisterEval_split {m : ℕ} (d : Fin (m + 1) → K) (a : Fin (2 ^ (m + 1)) → K) :
    pfisterEval d a =
      pfisterEval (fun r : Fin m => d r.castSucc) (fun j => a (twoPowSplitEquiv m (Sum.inl j))) +
      d (Fin.last m) *
        pfisterEval (fun r : Fin m => d r.castSucc)
          (fun j => a (twoPowSplitEquiv m (Sum.inr j))) := by
  unfold pfisterEval
  rw [← Equiv.sum_comp (twoPowSplitEquiv m), Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [pfisterWeight_split_inl]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pfisterWeight_split_inr]
    ring

private theorem pfisterWeight_zero (d : Fin 0 → K) : pfisterWeight d 0 = 1 :=
  Fin.prod_univ_zero _

private theorem diagonal_eq_fromBlocks_submatrix {m : ℕ}
    (e : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)))
    (f : Fin (2 ^ (m + 1)) → K) (g : Fin (2 ^ m) → K) (s : K)
    (hl : ∀ j : Fin (2 ^ m), f (e (Sum.inl j)) = g j)
    (hr : ∀ j : Fin (2 ^ m), f (e (Sum.inr j)) = s * g j) :
    Matrix.diagonal f =
      (Matrix.fromBlocks (Matrix.diagonal g) 0 0 (s • Matrix.diagonal g)).submatrix
        e.symm e.symm := by
  ext i j
  obtain ⟨si, rfl⟩ := e.surjective i
  obtain ⟨sj, rfl⟩ := e.surjective j
  cases si <;> cases sj <;>
    simp [Matrix.diagonal_apply, hl, hr, mul_ite]

end PfisterWeights

/-! ### 2. All-characteristic diagonal-weight Pfister similitude induction -/

section PfisterSimilitude

variable {K : Type u} [Field K]

private theorem pfisterWeight_ne_zero {m : ℕ} {d : Fin m → K}
    (hd : ∀ r : Fin m, d r ≠ 0) (i : Fin (2 ^ m)) : pfisterWeight d i ≠ 0 := by
  unfold pfisterWeight
  rw [Finset.prod_ne_zero_iff]
  intro r _
  split_ifs
  · exact hd r
  · exact one_ne_zero

private theorem pfister_diag_similitude :
    ∀ (m : ℕ) (d : Fin m → K), (∀ r : Fin m, d r ≠ 0) →
      ∀ (a : Fin (2 ^ m) → K),
        ∃ M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K,
          M.transpose * Matrix.diagonal (pfisterWeight d) * M =
            (pfisterEval d a) • Matrix.diagonal (pfisterWeight d) ∧
          M * Matrix.diagonal (fun i => (pfisterWeight d i)⁻¹) * M.transpose =
            (pfisterEval d a) • Matrix.diagonal (fun i => (pfisterWeight d i)⁻¹) := by
  intro m
  induction m with
  | zero =>
    intro d _ a
    refine ⟨Matrix.of fun _ _ => a 0, ?_, ?_⟩ <;>
      · ext i j
        have hi : i = 0 := Fin.ext (by omega)
        have hj : j = 0 := Fin.ext (by omega)
        subst hi
        subst hj
        simp [Matrix.mul_apply, pfisterEval, pfisterWeight_zero, sq]
  | succ m ih =>
    intro d hd a
    -- Phase 1: Split `d = (d', c)` and `a = (a0, a1)` and invoke the IH on both halves
    let d' : Fin m → K := fun r => d r.castSucc
    have hd' : ∀ r : Fin m, d' r ≠ 0 := fun r => hd r.castSucc
    let c : K := d (Fin.last m)
    have hc : c ≠ 0 := hd (Fin.last m)
    let e := twoPowSplitEquiv m
    let a0 : Fin (2 ^ m) → K := fun j => a (e (Sum.inl j))
    let a1 : Fin (2 ^ m) → K := fun j => a (e (Sum.inr j))
    obtain ⟨U, hU1, hU2⟩ := ih d' hd' a0
    obtain ⟨V, hV1, hV2⟩ := ih d' hd' a1
    let α : K := pfisterEval d' a0
    let β : K := pfisterEval d' a1
    let W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K := Matrix.diagonal (pfisterWeight d')
    let Wi : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K :=
      Matrix.diagonal (fun j => (pfisterWeight d' j)⁻¹)
    have hWWi : W * Wi = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      · exact mul_inv_cancel₀ (pfisterWeight_ne_zero hd' i)
      · rfl
    have hWiW : Wi * W = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      · exact inv_mul_cancel₀ (pfisterWeight_ne_zero hd' i)
      · rfl
    have hWt : W.transpose = W := Matrix.diagonal_transpose _
    have hWit : Wi.transpose = Wi := Matrix.diagonal_transpose _
    have hWWi_r : ∀ X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K, W * (Wi * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hWWi, Matrix.one_mul]
    have hWiW_r : ∀ X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K, Wi * (W * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hWiW, Matrix.one_mul]
    have hmul_r : ∀ (A B C : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K) (s : K),
        A * B * C = s • B → ∀ X, A * (B * (C * X)) = s • (B * X) := fun A B C s h X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul]
    have hU1_r := hmul_r U.transpose W U α hU1
    have hU2_r := hmul_r U Wi U.transpose α hU2
    have hV1_r := hmul_r V.transpose W V β hV1
    have hV2_r := hmul_r V Wi V.transpose β hV2
    let Wbig := Matrix.fromBlocks W 0 0 (c • W)
    let Wibig := Matrix.fromBlocks Wi 0 0 (c⁻¹ • Wi)
    -- Phase 2: Construct the `2 × 2` block similitude `B`, branching on `α ≠ 0` vs `α = 0`
    have hblock : ∃ B : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) K,
        B.transpose * Wbig * B = (α + c * β) • Wbig ∧
        B * Wibig * B.transpose = (α + c * β) • Wibig := by
      by_cases hα : α ≠ 0
      · let Z : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K := Wi * U.transpose * W
        let Y : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K :=
          -(c * α⁻¹) • (U * Wi * V.transpose * U.transpose * W)
        have hZ_t : Z.transpose = W * U * Wi := by
          simp [Z, hWt, hWit, Matrix.mul_assoc]
        have hY_t : Y.transpose = -(c * α⁻¹) • (W * U * V * Wi * U.transpose) := by
          simp [Y, hWt, hWit, Matrix.mul_assoc]
        refine ⟨Matrix.fromBlocks U Y V Z, ?_, ?_⟩
        · have h00 : U.transpose * W * U + V.transpose * (c • W) * V = (α + c * β) • W := by
            rw [hU1, Matrix.mul_smul, Matrix.smul_mul, hV1, smul_smul, add_smul]
          have h01 : U.transpose * W * Y + V.transpose * (c • W) * Z = 0 := by
            have hscalar : -(c * α⁻¹) * α = -c := by field_simp
            have h1 : U.transpose * W * Y = -(c • (V.transpose * (U.transpose * W))) := by
              simp only [Y, Matrix.mul_smul, Matrix.mul_assoc, hU1_r, hWWi_r, smul_smul]
              rw [hscalar, neg_smul]
            have h2 : V.transpose * (c • W) * Z = c • (V.transpose * (U.transpose * W)) := by
              simp only [Z, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hWWi_r]
            rw [h1, h2, neg_add_cancel]
          have h10 : Y.transpose * W * U + Z.transpose * (c • W) * V = 0 := by
            have ht := congrArg Matrix.transpose h01
            simpa [hWt, Matrix.mul_assoc] using ht
          have h11 : Y.transpose * W * Y + Z.transpose * (c • W) * Z = (α + c * β) • (c • W) := by
            have h1 : Y.transpose * W * Y = (c * c * β) • W := by
              rw [hY_t]
              simp only [Y, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
              simp only [hU1_r, hV2_r, hU2_r, hWWi_r, Matrix.mul_smul, smul_smul]
              congr 1
              field_simp
            have h2 : Z.transpose * (c • W) * Z = (c * α) • W := by
              rw [hZ_t]
              simp only [Z, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hU2_r,
                hWWi_r, smul_smul]
            rw [h1, h2, ← add_smul, smul_smul]
            congr 1
            ring
          dsimp only [Wbig]
          rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
            Matrix.fromBlocks_smul]
          simp only [Matrix.mul_zero, add_zero, zero_add, smul_zero]
          rw [h00, h01, h10, h11]
        · have h00 : U * Wi * U.transpose + Y * (c⁻¹ • Wi) * Y.transpose = (α + c * β) • Wi := by
            have h1 : Y * (c⁻¹ • Wi) * Y.transpose = (c * β) • Wi := by
              rw [hY_t]
              simp only [Y, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
              simp only [hWWi_r, hU1_r, hV1_r, hWiW_r, Matrix.mul_smul, smul_smul]
              rw [← Matrix.mul_assoc U Wi, hU2, smul_smul]
              congr 1
              field_simp
              ring
            rw [hU2, h1, ← add_smul]
          have h01 : U * Wi * V.transpose + Y * (c⁻¹ • Wi) * Z.transpose = 0 := by
            have hscalar : c⁻¹ * (-(c * α⁻¹) * α) = -1 := by field_simp
            have h1 : Y * (c⁻¹ • Wi) * Z.transpose = -(U * Wi * V.transpose) := by
              rw [hZ_t]
              simp only [Y, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
              simp only [hWWi_r, hU1_r, hWWi, Matrix.mul_one, Matrix.mul_smul, smul_smul]
              rw [hscalar, neg_smul, one_smul]
            rw [h1, add_neg_cancel]
          have h10 : V * Wi * U.transpose + Z * (c⁻¹ • Wi) * Y.transpose = 0 := by
            have ht := congrArg Matrix.transpose h01
            simpa [hWit, Matrix.mul_assoc] using ht
          have h11 : V * Wi * V.transpose + Z * (c⁻¹ • Wi) * Z.transpose =
              (α + c * β) • (c⁻¹ • Wi) := by
            have h1 : Z * (c⁻¹ • Wi) * Z.transpose = (c⁻¹ * α) • Wi := by
              rw [hZ_t]
              simp only [Z, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hU1_r,
                hWiW_r, smul_smul]
            rw [hV2, h1, ← add_smul, smul_smul]
            congr 1
            field_simp
            ring
          dsimp only [Wibig]
          rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
            Matrix.fromBlocks_smul]
          simp only [Matrix.mul_zero, add_zero, zero_add, smul_zero]
          rw [h00, h01, h10, h11]
      · have hα0 : α = 0 := Classical.not_not.mp hα
        let Y : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K := c • (Wi * V.transpose * W)
        have hY_t : Y.transpose = c • (W * V * Wi) := by
          simp [Y, hWt, hWit, Matrix.mul_assoc]
        refine ⟨Matrix.fromBlocks 0 Y V 0, ?_, ?_⟩
        · have h00 : V.transpose * (c • W) * V = (α + c * β) • W := by
            rw [hα0, zero_add, Matrix.mul_smul, Matrix.smul_mul, hV1, smul_smul]
          have h11 : Y.transpose * W * Y = (α + c * β) • (c • W) := by
            rw [hα0, zero_add, hY_t]
            simp only [Y, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hV2_r,
              hWWi_r, smul_smul]
            congr 1
            ring
          dsimp only [Wbig]
          rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
            Matrix.fromBlocks_smul]
          simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
            smul_zero]
          rw [h00, h11]
        · have h00 : Y * (c⁻¹ • Wi) * Y.transpose = (α + c * β) • Wi := by
            rw [hα0, zero_add, hY_t]
            simp only [Y, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hV1_r,
              hWiW_r, smul_smul]
            congr 1
            field_simp
          have h11 : V * Wi * V.transpose = (α + c * β) • (c⁻¹ • Wi) := by
            rw [hα0, zero_add, hV2, smul_smul]
            congr 1
            field_simp
            rfl
          dsimp only [Wibig]
          rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
            Matrix.fromBlocks_smul]
          simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
            smul_zero]
          rw [h00, h11]
    -- Phase 3: Transport the block identities back to `Fin (2 ^ (m + 1))` along `e`
    obtain ⟨B, hB1, hB2⟩ := hblock
    have hWbig_eq : Matrix.diagonal (pfisterWeight d) = Wbig.submatrix e.symm e.symm :=
      diagonal_eq_fromBlocks_submatrix e (pfisterWeight d) (pfisterWeight d') c
        (fun j => pfisterWeight_split_inl d j) (fun j => pfisterWeight_split_inr d j)
    have hWibig_eq : Matrix.diagonal (fun i => (pfisterWeight d i)⁻¹) =
        Wibig.submatrix e.symm e.symm :=
      diagonal_eq_fromBlocks_submatrix e (fun i => (pfisterWeight d i)⁻¹)
        (fun j => (pfisterWeight d' j)⁻¹) c⁻¹
        (fun j => by rw [pfisterWeight_split_inl])
        (fun j => by rw [pfisterWeight_split_inr, mul_inv_rev, mul_comm])
    refine ⟨B.submatrix e.symm e.symm, ?_, ?_⟩
    · rw [hWbig_eq, pfisterEval_split d a]
      change (B.transpose).submatrix e.symm e.symm * Wbig.submatrix e.symm e.symm *
          B.submatrix e.symm e.symm = (α + c * β) • Wbig.submatrix e.symm e.symm
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hB1]
      rfl
    · rw [hWibig_eq, pfisterEval_split d a]
      change B.submatrix e.symm e.symm * Wibig.submatrix e.symm e.symm *
          (B.transpose).submatrix e.symm e.symm = (α + c * β) • Wibig.submatrix e.symm e.symm
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hB2]
      rfl

/-- Pfister's (1965) orthogonal `2 ^ m × 2 ^ m` similitude theorem over every field `K`
(valid in all characteristics, including `char K = 2` and isotropic vectors `a`). -/
theorem pfister_orthogonal_similitude (m : ℕ) (a : Fin (2 ^ m) → K) :
    ∃ M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K,
      M.transpose * M = (∑ i : Fin (2 ^ m), a i ^ 2) • 1 ∧
      M * M.transpose = (∑ i : Fin (2 ^ m), a i ^ 2) • 1 := by
  let d : Fin m → K := fun _ => 1
  obtain ⟨M, hM1, hM2⟩ := pfister_diag_similitude m d (fun _ => one_ne_zero) a
  have hw : ∀ i : Fin (2 ^ m), pfisterWeight d i = 1 := fun i => by
    simp [pfisterWeight, d]
  have hW : Matrix.diagonal (pfisterWeight d) = (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, hw]
  have hWi : Matrix.diagonal (fun i => (pfisterWeight d i)⁻¹) =
      (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, hw]
  have heval : pfisterEval d a = ∑ i : Fin (2 ^ m), a i ^ 2 := by
    simp [pfisterEval, hw]
  rw [hW, Matrix.mul_one, heval] at hM1
  rw [hWi, Matrix.mul_one, heval] at hM2
  exact ⟨M, hM1, hM2⟩

/-- Pfister's (1965) multiplicative `2 ^ m`-square product closure over every field `K`. -/
theorem pfister_two_pow_sum_sq_mul (m : ℕ) (a b : Fin (2 ^ m) → K) :
    ∃ c : Fin (2 ^ m) → K,
      (∑ i : Fin (2 ^ m), a i ^ 2) * (∑ j : Fin (2 ^ m), b j ^ 2) =
        ∑ k : Fin (2 ^ m), c k ^ 2 := by
  obtain ⟨M, hMtM, _⟩ := pfister_orthogonal_similitude m a
  refine ⟨M.mulVec b, ?_⟩
  have hsq : ∑ k : Fin (2 ^ m), (M.mulVec b k) ^ 2 = dotProduct b ((M.transpose * M).mulVec b) := by
    calc
      ∑ k : Fin (2 ^ m), (M.mulVec b k) ^ 2 = dotProduct (M.mulVec b) (M.mulVec b) := by
        simp [dotProduct, sq]
      _ = dotProduct b (M.transpose.mulVec (M.mulVec b)) :=
        (Matrix.dotProduct_transpose_mulVec M b (M.mulVec b)).symm
      _ = dotProduct b ((M.transpose * M).mulVec b) := by rw [Matrix.mulVec_mulVec]
  rw [hsq, hMtM, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp [dotProduct, sq]

/-- Sharp `16`-square separation over every field `K` with `(2 : K) ≠ 0`: products of `16`
squares are always sums of `16` squares (Pfister), a bilinear `(9, 16, 16)` identity holds
(Radon–Hurwitz), yet neither `(10, 16, 16)` nor `(16, 16, 16)` bilinear composition exists. -/
theorem sixteen_squares_rational_not_bilinear (h2 : (2 : K) ≠ 0) :
    (∀ a b : Fin 16 → K, ∃ c : Fin 16 → K,
      (∑ i : Fin 16, a i ^ 2) * (∑ j : Fin 16, b j ^ 2) = ∑ k : Fin 16, c k ^ 2) ∧
    HasSumSqComposition K 9 16 ∧
    ¬ HasSumSqComposition K 10 16 ∧
    ¬ HasSumSqComposition K 16 16 := by
  have hrho : radonHurwitzNum 16 = 9 := by decide
  refine ⟨fun a b => pfister_two_pow_sum_sq_mul 4 a b, ?_, ?_, ?_⟩
  · exact (radon_hurwitz_composition_iff h2 (by decide : 1 ≤ 16)).mpr (by decide)
  · intro h
    have hle := (radon_hurwitz_composition_iff h2 (by decide : 1 ≤ 16)).mp h
    omega
  · intro h
    have hle := (radon_hurwitz_composition_iff h2 (by decide : 1 ≤ 16)).mp h
    omega

end PfisterSimilitude

/-! ### 3. General `m`-fold Pfister multiplicativity, inversion, and isotropic universality -/

private def swapBitsNat (a b x : ℕ) : ℕ :=
  if x.testBit a = x.testBit b then x else (x ^^^ (1 <<< a)) ^^^ (1 <<< b)

private theorem testBit_swapBitsNat (a b x k : ℕ) :
    (swapBitsNat a b x).testBit k =
      if k = a then x.testBit b else if k = b then x.testBit a else x.testBit k := by
  unfold swapBitsNat
  by_cases hab : x.testBit a = x.testBit b
  · rw [ite_eq_left hab]
    split_ifs <;> simp_all
  · rw [ite_eq_right hab]
    simp only [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hka : k = a
    · subst hka
      have hne : b ≠ k := fun h => hab (by rw [h])
      simp only [decide_true, decide_eq_false hne, ↓reduceIte]
      cases ha : x.testBit k <;> cases hb : x.testBit b <;> simp_all
    · by_cases hkb : k = b
      · subst hkb
        have hne : a ≠ k := Ne.symm hka
        simp only [decide_eq_false hne, decide_true, ite_eq_right hka, ↓reduceIte]
        cases ha : x.testBit a <;> cases hb : x.testBit k <;> simp_all
      · have hnea : a ≠ k := Ne.symm hka
        have hneb : b ≠ k := Ne.symm hkb
        simp [hka, hkb, hnea, hneb]

private theorem swapBitsNat_lt {m a b x : ℕ} (ha : a < m) (hb : b < m) (hx : x < 2 ^ m) :
    swapBitsNat a b x < 2 ^ m := by
  unfold swapBitsNat
  split_ifs
  · exact hx
  · rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul]
    have ha2 : 2 ^ a < 2 ^ m := Nat.pow_lt_pow_right (by decide) ha
    have hb2 : 2 ^ b < 2 ^ m := Nat.pow_lt_pow_right (by decide) hb
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx ha2) hb2

private theorem swapBitsNat_invol (a b x : ℕ) : swapBitsNat a b (swapBitsNat a b x) = x := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [testBit_swapBitsNat]
  split_ifs <;> simp_all

private def swapBitsEquiv {m : ℕ} (a b : Fin m) : Fin (2 ^ m) ≃ Fin (2 ^ m) where
  toFun i := ⟨swapBitsNat a.val b.val i.val, swapBitsNat_lt a.isLt b.isLt i.isLt⟩
  invFun i := ⟨swapBitsNat a.val b.val i.val, swapBitsNat_lt a.isLt b.isLt i.isLt⟩
  left_inv i := Fin.ext (swapBitsNat_invol a.val b.val i.val)
  right_inv i := Fin.ext (swapBitsNat_invol a.val b.val i.val)

private theorem pfisterWeight_swap {K : Type u} [CommRing K] {m : ℕ}
    (d : Fin m → K) (a b : Fin m) (i : Fin (2 ^ m)) :
    pfisterWeight (d ∘ Equiv.swap a b) i = pfisterWeight d (swapBitsEquiv a b i) := by
  unfold pfisterWeight
  rw [← Equiv.prod_comp (Equiv.swap a b)
    (fun r : Fin m => if (swapBitsEquiv a b i).val.testBit r.val then d r else 1)]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [Function.comp_apply, swapBitsEquiv, Equiv.coe_fn_mk, testBit_swapBitsNat]
  by_cases hra : r = a
  · subst hra
    by_cases hab : r = b
    · subst hab
      simp
    · have hne : b.val ≠ r.val := fun h => hab (Fin.ext h.symm)
      simp [Equiv.swap_apply_left, hne]
  · by_cases hrb : r = b
    · subst hrb
      simp [Equiv.swap_apply_right]
    · have hnea : r.val ≠ a.val := fun h => hra (Fin.ext h)
      have hneb : r.val ≠ b.val := fun h => hrb (Fin.ext h)
      simp [Equiv.swap_apply_of_ne_of_ne hra hrb, hnea, hneb]

private theorem pfisterEval_swap {K : Type u} [CommRing K] {m : ℕ}
    (d : Fin m → K) (a b : Fin m) (x : Fin (2 ^ m) → K) :
    pfisterEval (d ∘ Equiv.swap a b) (x ∘ swapBitsEquiv a b) = pfisterEval d x := by
  unfold pfisterEval
  rw [← Equiv.sum_comp (swapBitsEquiv a b) (fun i => pfisterWeight d i * x i ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pfisterWeight_swap, Function.comp_apply]

private theorem pfisterEval_mul_all {K : Type u} [Field K] :
    ∀ {m : ℕ} (d : Fin m → K) (a b : Fin (2 ^ m) → K),
      ∃ c : Fin (2 ^ m) → K, pfisterEval d a * pfisterEval d b = pfisterEval d c := by
  intro m
  induction m with
  | zero =>
    intro d a b
    refine ⟨fun _ => a 0 * b 0, ?_⟩
    simp [pfisterEval, pfisterWeight_zero, mul_pow]
  | succ m ih =>
    intro d a b
    by_cases hne : ∀ r : Fin (m + 1), d r ≠ 0
    · obtain ⟨M, hM, _⟩ := pfister_diag_similitude (m + 1) d hne a
      refine ⟨M.mulVec b, ?_⟩
      have hquad : ∀ x : Fin (2 ^ (m + 1)) → K,
          pfisterEval d x =
            dotProduct x ((Matrix.diagonal (pfisterWeight d)).mulVec x) := fun x => by
        sum_ring [pfisterEval, dotProduct, Matrix.mulVec_diagonal, sq]
      rw [hquad (M.mulVec b), dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, ← hquad b]
    · have hex : ∃ r : Fin (m + 1), d r = 0 := by
        by_contra h
        exact hne fun r hr => h ⟨r, hr⟩
      obtain ⟨r0, hr0⟩ := hex
      let sw := swapBitsEquiv r0 (Fin.last m)
      let d1 : Fin (m + 1) → K := d ∘ Equiv.swap r0 (Fin.last m)
      have hlast0 : d1 (Fin.last m) = 0 := by simp [d1, hr0]
      let a1 : Fin (2 ^ (m + 1)) → K := a ∘ sw
      let b1 : Fin (2 ^ (m + 1)) → K := b ∘ sw
      let d' : Fin m → K := fun r => d1 r.castSucc
      let e := twoPowSplitEquiv m
      obtain ⟨c', hc'⟩ := ih d' (fun j => a1 (e (Sum.inl j))) (fun j => b1 (e (Sum.inl j)))
      let c1 : Fin (2 ^ (m + 1)) → K := fun i =>
        match e.symm i with
        | Sum.inl j => c' j
        | Sum.inr _ => 0
      refine ⟨c1 ∘ sw, ?_⟩
      have ha_eq : pfisterEval d a = pfisterEval d1 a1 := (pfisterEval_swap d r0 _ a).symm
      have hb_eq : pfisterEval d b = pfisterEval d1 b1 := (pfisterEval_swap d r0 _ b).symm
      have hc_eq : pfisterEval d (c1 ∘ sw) = pfisterEval d1 c1 := by
        have hinv : (c1 ∘ sw) ∘ sw = c1 := by
          ext i
          exact congrArg c1 (sw.left_inv i)
        rw [← pfisterEval_swap d r0 (Fin.last m) (c1 ∘ sw), hinv]
      rw [ha_eq, hb_eq, hc_eq, pfisterEval_split d1 a1, pfisterEval_split d1 b1,
        pfisterEval_split d1 c1]
      simp only [hlast0, zero_mul, add_zero]
      have hc1_inl : (fun j => c1 (e (Sum.inl j))) = c' := by
        ext j
        simp [c1]
      rw [hc1_inl]
      exact hc'

/-- Multiplicativity, inverse closure of nonzero values, and isotropic universality of general
`m`-fold Pfister forms `⟨⟨d_0, …, d_{m-1}⟩⟩`. -/
theorem pfister_form_mul_and_universal {K : Type u} [Field K] {m : ℕ} (d : Fin m → K) :
    (∀ a b : Fin (2 ^ m) → K, ∃ c : Fin (2 ^ m) → K,
      pfisterEval d a * pfisterEval d b = pfisterEval d c) ∧
    (∀ a : Fin (2 ^ m) → K, pfisterEval d a ≠ 0 →
      ∃ b : Fin (2 ^ m) → K, pfisterEval d b = (pfisterEval d a)⁻¹) ∧
    ((2 : K) ≠ 0 → (∀ r : Fin m, d r ≠ 0) →
      (∃ x : Fin (2 ^ m) → K, x ≠ 0 ∧ pfisterEval d x = 0) →
      ∀ y : K, ∃ z : Fin (2 ^ m) → K, pfisterEval d z = y) := by
  refine ⟨fun a b => pfisterEval_mul_all d a b, fun a ha => ?_, fun h2 hd ⟨x, hxne, hqx⟩ y => ?_⟩
  -- Inverse closure of nonzero values via scaling by `q⁻¹`
  · set q := pfisterEval d a
    refine ⟨fun i => q⁻¹ * a i, ?_⟩
    have hpull : pfisterEval d (fun i => q⁻¹ * a i) = q⁻¹ ^ 2 * q := by
      sum_ring [pfisterEval, q, mul_pow]
    rw [hpull]
    field_simp
  -- Isotropic universality: perturb an isotropic vector `x` along a nonzero coordinate `j`
  · have hexj : ∃ j : Fin (2 ^ m), x j ≠ 0 := by
      by_contra h
      exact hxne (funext fun j => Classical.not_not.mp fun hj => h ⟨j, hj⟩)
    obtain ⟨j, hxj⟩ := hexj
    set w := pfisterWeight d j
    have hw : w ≠ 0 := pfisterWeight_ne_zero hd j
    set t : K := (y - w) * (2 * w * x j)⁻¹
    let z : Fin (2 ^ m) → K := fun i => t * x i + (Pi.single j (1 : K) : Fin (2 ^ m) → K) i
    refine ⟨z, ?_⟩
    have hsplit : pfisterEval d z =
        w * z j ^ 2 + ∑ i ∈ Finset.univ.erase j, pfisterWeight d i * z i ^ 2 := by
      unfold pfisterEval
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : (∑ i ∈ Finset.univ.erase j, pfisterWeight d i * z i ^ 2) =
        t ^ 2 * ∑ i ∈ Finset.univ.erase j, pfisterWeight d i * x i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).left
      simp only [z, Pi.single_eq_of_ne hij, add_zero]
      ring
    have hsumx : ∑ i ∈ Finset.univ.erase j, pfisterWeight d i * x i ^ 2 = -(w * x j ^ 2) := by
      have h0 : w * x j ^ 2 + ∑ i ∈ Finset.univ.erase j, pfisterWeight d i * x i ^ 2 = 0 :=
        (Finset.add_sum_erase Finset.univ (fun i => pfisterWeight d i * x i ^ 2)
          (Finset.mem_univ j)).trans hqx
      exact eq_neg_of_add_eq_zero_right h0
    rw [hsplit, hrest, hsumx]
    have hzj : z j = t * x j + 1 := by simp [z]
    rw [hzj]
    have h2wx : 2 * w * x j ≠ 0 := mul_ne_zero (mul_ne_zero h2 hw) hxj
    have htw : t * (2 * w * x j) = y - w := by simp only [t, inv_mul_cancel_right₀ h2wx]
    calc
      w * (t * x j + 1) ^ 2 + t ^ 2 * -(w * x j ^ 2) = t * (2 * w * x j) + w := by ring
      _ = y := by rw [htw, sub_add_cancel]

end Cslib.Algebra.HurwitzRadonPfister
