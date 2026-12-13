/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.Quantum.Clifford
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-qubit `SU(2)` rotations, Euler decompositions, and exact commutator factorization

This module establishes the single-qubit `SU(2)` algebra needed for quantum gate synthesis
(Euler decompositions and the Dawson–Nielsen Solovay–Kitaev group-commutator step) directly on the
register gate type `Cslib.Quantum.Gate 1 = Matrix.unitaryGroup (Fin 1 → Bool) ℂ`:

1. **Single-qubit Pauli and axis-angle rotation gates (`pauliYGate`, `rotAxis`, `rotX`, `rotY`,
   `rotZ`):**
   Combining `Gate.not`, `Gate.pauliZ`, and `pauliYGate` (reindexing `Cslib.Quantum.pauliY` to
   `Fin 1 → Bool`) yields `rotAxis n hn θ = cos(θ/2) I - i sin(θ/2)(n·σ)` with `det = 1`, group
   laws (`rotAxis_zero`, `rotAxis_add`, `rotAxis_neg`, `star_rotAxis`), and explicit matrix
   entries.
2. **Exact Clifford+T rotation bridges (`phaseT_eq_globalPhase_rotZ`,
   `phaseS_eq_globalPhase_rotZ`, `hadamard_conj_rotZ`, `phaseS_conj_rotX`,
   `phaseS_conj_rotAxis`, `star_phaseS_eq`):**
   Identifies `Gate.phaseT` and `Gate.phaseS` with `rotZ` up to global phase, and proves the
   exact Clifford conjugations `H R_z(θ) H = R_x(θ)`, `S R_x(θ) S† = R_y(θ)`, and 90-degree axis
   rotation by `S`.
3. **Euler decompositions and axis conjugation (`su2_factor_globalPhase`, `su2_euler_zyz`,
   `su2_eq_rotAxis_Icc`, `su2_exists_conj_axes`, `su2_euler_orthAxes`):**
   Every `U : Gate 1` factors as a global phase times an `SU(2)` matrix (`det = 1`), admits a
   `Z–Y–Z` Euler decomposition ([Nielsen & Chuang][NielsenChuang2010], Section 4.2, Theorem 4.1)
   and an axis-angle representation with `θ ∈ [0, 2π]`, and any orthonormal pair of axes `(n, m)`
   in `ℝ³` is `SU(2)`-conjugate to `(e_z, e_y)`, giving Euler decompositions along arbitrary
   orthogonal axes.
4. **Operator norm and Dawson–Nielsen commutator factorization (`norm_rotAxis_sub_one`,
   `su2_commutator_factor`):**
   Under `Matrix.Norms.L2Operator`, `‖rotAxis n hn θ - 1‖ = 2 |sin(θ / 4)|`, and every `U ∈ SU(2)`
   factors as a balanced group commutator `U = V W V† W†` with `V, W ∈ SU(2)` and
   `‖V - 1‖, ‖W - 1‖ ≤ √‖U - 1‖` ([Dawson & Nielsen][DawsonNielsen2006], Section 4.1).

## Main definitions

* `Cslib.Quantum.Synthesis.pauliYGate`: single-qubit Pauli-`Y` register gate on `Fin 1 → Bool`.
* `Cslib.Quantum.Synthesis.rotAxis`, `Cslib.Quantum.Synthesis.rotX`,
  `Cslib.Quantum.Synthesis.rotY`, `Cslib.Quantum.Synthesis.rotZ`: axis-angle and coordinate-axis
  `SU(2)` rotations in `Gate 1`.

## Main results

* `Cslib.Quantum.Synthesis.rotAxis_add`, `Cslib.Quantum.Synthesis.det_rotAxis`: group law and unit
  determinant for axis-angle rotations.
* `Cslib.Quantum.Synthesis.phaseT_eq_globalPhase_rotZ`,
  `Cslib.Quantum.Synthesis.phaseS_eq_globalPhase_rotZ`,
  `Cslib.Quantum.Synthesis.hadamard_conj_rotZ`, `Cslib.Quantum.Synthesis.phaseS_conj_rotX`,
  `Cslib.Quantum.Synthesis.phaseS_conj_rotAxis`, `Cslib.Quantum.Synthesis.star_phaseS_eq`:
  exact Clifford+T rotation bridges.
* `Cslib.Quantum.Synthesis.su2_factor_globalPhase`,
  `Cslib.Quantum.Synthesis.su2_euler_zyz_of_det_one`, `Cslib.Quantum.Synthesis.su2_euler_zyz`,
  `Cslib.Quantum.Synthesis.su2_eq_rotAxis_Icc`, `Cslib.Quantum.Synthesis.rotZ_conj_rotAxis`,
  `Cslib.Quantum.Synthesis.su2_exists_conj_axes`, `Cslib.Quantum.Synthesis.su2_euler_orthAxes`,
  `Cslib.Quantum.Synthesis.su2_five_factor_axes`: `SU(2)` Euler decompositions and axis
  conjugation.
* `Cslib.Quantum.Synthesis.norm_rotAxis_sub_one`,
  `Cslib.Quantum.Synthesis.su2_commutator_factor`: operator-norm formula and exact `SU(2)`
  group-commutator factorization.

## References

* [C. M. Dawson, M. A. Nielsen, *The Solovay–Kitaev algorithm*][DawsonNielsen2006], Section 4.1
  ("Balanced commutators in `SU(2)`", `arXiv:quant-ph/0505030v2`).
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010],
  Section 4.2, Theorem 4.1.
-/

public section

namespace Cslib.Quantum.Synthesis

open Matrix Cslib.Quantum
open scoped Matrix.Norms.L2Operator

/-! ### `2 × 2` matrix helpers on `Fin 1 → Bool` -/

/-- Constant `Fin 1 → Bool` basis vector with bit `b`. -/
private abbrev bit1 (b : Bool) : Fin 1 → Bool := fun _ => b

private lemma bit1_eq_self (x : Fin 1 → Bool) : bit1 (x 0) = x := by
  funext i
  rw [Fin.eq_zero i]

private lemma fin1_eq_iff (y x : Fin 1 → Bool) : y = x ↔ y 0 = x 0 :=
  ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩

private lemma conj_mul_gate (S A B : Gate 1) :
    S * (A * B) * star S = (S * A * star S) * (S * B * star S) := by
  calc
    S * (A * B) * star S = S * A * (1 * B) * star S := by simp only [one_mul, mul_assoc]
    _ = S * A * (star S * S * B) * star S := by rw [Unitary.star_mul_self S]
    _ = (S * A * star S) * (S * B * star S) := by simp only [mul_assoc]

private lemma conj_star_gate (S A : Gate 1) :
    star (S * A * star S) = S * star A * star S := by
  simp only [star_mul, star_star, mul_assoc]

private lemma matrix_mul_apply_fin1 (A B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
    (y x : Fin 1 → Bool) :
    (A * B) y x = A y (bit1 true) * B (bit1 true) x + A y (bit1 false) * B (bit1 false) x := by
  rw [Matrix.mul_apply]
  have hsum :
      (∑ z : Fin 1 → Bool, A y z * B z x) =
        ∑ b : Bool, A y (bit1 b) * B (bit1 b) x :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun z => by
      simp only [Equiv.funUnique_apply, Fin.default_eq_zero, bit1_eq_self]
  rw [hsum, Fintype.sum_bool]

private lemma ext_fin1_bool {A B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ}
    (hff : A (bit1 false) (bit1 false) = B (bit1 false) (bit1 false))
    (hft : A (bit1 false) (bit1 true) = B (bit1 false) (bit1 true))
    (htf : A (bit1 true) (bit1 false) = B (bit1 true) (bit1 false))
    (htt : A (bit1 true) (bit1 true) = B (bit1 true) (bit1 true)) : A = B := by
  ext y x
  rw [← bit1_eq_self y, ← bit1_eq_self x]
  cases y 0 <;> cases x 0
  · exact hff
  · exact hft
  · exact htf
  · exact htt

private def fin2ToFin1Bool : Fin 2 ≃ (Fin 1 → Bool) where
  toFun i := bit1 (decide (i = 1))
  invFun x := if x 0 then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    funext i
    rw [Fin.eq_zero i]
    cases hx : x 0 <;> simp [bit1, hx]

private lemma det_fin1_bool (A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    A.det = A (bit1 false) (bit1 false) * A (bit1 true) (bit1 true) -
      A (bit1 false) (bit1 true) * A (bit1 true) (bit1 false) := by
  rw [← Matrix.det_submatrix_equiv_self fin2ToFin1Bool A, Matrix.det_fin_two]
  rfl

private lemma det_gate_mul (U V : Gate 1) :
    Matrix.det ((U * V : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        Matrix.det (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  rw [Submonoid.coe_mul, Matrix.det_mul]

private lemma det_gate_star (U : Gate 1) :
    Matrix.det ((star U : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      star (Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) := by
  change Matrix.det ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ) = _
  rw [Matrix.det_conjTranspose]

private lemma det_conj_gate {S : Gate 1}
    (hS : Matrix.det (S : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1) (U : Gate 1) :
    Matrix.det ((S * U * star S : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  rw [det_gate_mul, det_gate_mul, det_gate_star, hS, star_one, one_mul, mul_one]

private lemma norm_det_gate (U : Gate 1) :
    ‖Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ = 1 := by
  have hmul : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      star (Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) = 1 := by
    rw [← det_gate_star, ← det_gate_mul, Unitary.mul_star_self U]
    exact Matrix.det_one
  have hsq : ‖Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ ^ 2 = 1 := by
    have hnorm : ((‖Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      exact hmul
    exact_mod_cast hnorm
  nlinarith [norm_nonneg (Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))]

private lemma su2_entries {U : Gate 1}
    (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1) :
    let M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := U
    let a := M (bit1 false) (bit1 false)
    let b := M (bit1 false) (bit1 true)
    M (bit1 true) (bit1 true) = star a ∧
      M (bit1 true) (bit1 false) = -star b ∧
      a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 := by
  intro M a b
  let c := M (bit1 true) (bit1 false)
  let d := M (bit1 true) (bit1 true)
  let adj : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    Matrix.of fun y x =>
      if y 0 then (if x 0 then a else -c) else (if x 0 then -b else d)
  have hdet : a * d - b * c = 1 := by
    rw [← det_fin1_bool M]
    exact hU
  have hMadj : M * adj = 1 := by
    apply ext_fin1_bool
    · rw [matrix_mul_apply_fin1, Matrix.one_apply_eq]
      simp only [adj, Matrix.of_apply, bit1, ↓reduceIte, Bool.false_eq_true]
      linear_combination hdet
    · rw [matrix_mul_apply_fin1, Matrix.one_apply_ne (by decide)]
      simp only [adj, Matrix.of_apply, bit1, ↓reduceIte, Bool.false_eq_true]
      ring
    · rw [matrix_mul_apply_fin1, Matrix.one_apply_ne (by decide)]
      simp only [adj, Matrix.of_apply, bit1, ↓reduceIte, Bool.false_eq_true]
      ring
    · rw [matrix_mul_apply_fin1, Matrix.one_apply_eq]
      simp only [adj, Matrix.of_apply, bit1, ↓reduceIte, Bool.false_eq_true]
      linear_combination hdet
  have hstar : star M = adj := by
    have hunit : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    calc
      star M = star M * 1 := (Matrix.mul_one _).symm
      _ = star M * (M * adj) := by rw [hMadj]
      _ = (star M * M) * adj := by rw [Matrix.mul_assoc]
      _ = adj := by rw [hunit, Matrix.one_mul]
  have hd : d = star a := by
    have h := congrFun (congrFun hstar (bit1 false)) (bit1 false)
    simpa only [Matrix.star_apply, adj, Matrix.of_apply, bit1, Bool.false_eq_true, ↓reduceIte]
      using h.symm
  have hc : c = -star b := by
    have h := congrFun (congrFun hstar (bit1 true)) (bit1 false)
    simp only [Matrix.star_apply, adj, Matrix.of_apply, bit1, Bool.false_eq_true, ↓reduceIte] at h
    linear_combination h
  have hnorm : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 := by
    rw [hd, hc] at hdet
    have hre := congrArg Complex.re hdet
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
    linarith
  exact ⟨hd, hc, hnorm⟩

private lemma exp_I_mul_real (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma exp_neg_I_mul_real (x : ℝ) :
    Complex.exp (-(Complex.I * (x : ℂ))) = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  have h : -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) := by push_cast; ring
  rw [h, exp_I_mul_real, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma exp_I_mul_div_two (x : ℝ) :
    Complex.exp (Complex.I * ((x : ℂ) / 2)) =
      (Real.cos (x / 2) : ℂ) + Complex.I * (Real.sin (x / 2) : ℂ) := by
  simpa [Complex.ofReal_div] using exp_I_mul_real (x / 2)

private lemma exp_neg_I_mul_div_two (x : ℝ) :
    Complex.exp (-(Complex.I * ((x : ℂ) / 2))) =
      (Real.cos (x / 2) : ℂ) - Complex.I * (Real.sin (x / 2) : ℂ) := by
  simpa [Complex.ofReal_div] using exp_neg_I_mul_real (x / 2)

private lemma star_exp_I_div_two (x : ℝ) :
    star (Complex.exp (Complex.I * ((x : ℂ) / 2))) =
      Complex.exp (-(Complex.I * ((x : ℂ) / 2))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  congr 1; ring

private lemma star_exp_neg_I_div_two (x : ℝ) :
    star (Complex.exp (-(Complex.I * ((x : ℂ) / 2)))) =
      Complex.exp (Complex.I * ((x : ℂ) / 2)) := by
  rw [← star_exp_I_div_two, star_star]

private lemma exp_I_div_two_mul_self (φ : ℝ) :
    Complex.exp (Complex.I * ((φ : ℂ) / 2)) * Complex.exp (Complex.I * ((φ : ℂ) / 2)) =
      (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
  rw [← Complex.exp_add, show Complex.I * ((φ : ℂ) / 2) + Complex.I * ((φ : ℂ) / 2) =
    Complex.I * (φ : ℂ) by ring, exp_I_mul_real]

private lemma exp_neg_I_div_two_mul_self (φ : ℝ) :
    Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) * Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) =
      (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) := by
  rw [← Complex.exp_add, show -(Complex.I * ((φ : ℂ) / 2)) + -(Complex.I * ((φ : ℂ) / 2)) =
    -(Complex.I * (φ : ℂ)) by ring, exp_neg_I_mul_real]

private lemma cos_eq_cos_sq_sub_sin_sq_half (φ : ℝ) :
    Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
  have h := Real.cos_two_mul (φ / 2)
  rw [mul_div_cancel₀ φ two_ne_zero] at h
  linarith [Real.cos_sq_add_sin_sq (φ / 2)]

private lemma cos_half_eq_one_sub_two_sin_sq (θ : ℝ) :
    Real.cos (θ / 2) = 1 - 2 * Real.sin (θ / 4) ^ 2 := by
  have h := cos_eq_cos_sq_sub_sin_sq_half (θ / 2)
  rw [show θ / 2 / 2 = θ / 4 by ring] at h
  linarith [Real.cos_sq_add_sin_sq (θ / 4)]

private lemma sin_eq_two_sin_cos_half (φ : ℝ) :
    Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
  simpa [mul_div_cancel₀ φ two_ne_zero] using Real.sin_two_mul (φ / 2)

private lemma polar_coords (x y : ℝ) :
    ∃ θ : ℝ, Real.sqrt (x ^ 2 + y ^ 2) * Real.cos θ = x ∧
      Real.sqrt (x ^ 2 + y ^ 2) * Real.sin θ = y := by
  let w : ℂ := ⟨x, y⟩
  have hw : ‖w‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [w, sq]
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  refine ⟨w.arg, ?_, ?_⟩
  · have hre := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, w] at hre
    exact hre
  · have him := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, w] at him
    linarith

/-! ### 1. Single-qubit Pauli and axis-angle rotation gates -/

/-- The single-qubit Pauli-`Y` register gate on `Fin 1 → Bool`, reindexing `Cslib.Quantum.pauliY`
along `Fin 1 → Bool ≃ Bool`. -/
noncomputable def pauliYGate : Gate 1 :=
  ⟨Cslib.Quantum.pauliY.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr pauliY_mem_unitaryGroup⟩

private lemma not_apply_bit (y x : Fin 1 → Bool) :
    (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = !x 0 then 1 else 0 := by
  rw [Gate.not_eq_submatrix_pauliX, Matrix.submatrix_apply, pauliX_apply]
  rfl

@[simp] theorem pauliYGate_apply (y x : Fin 1 → Bool) :
    (pauliYGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then 0 else if y 0 then Complex.I else -Complex.I := by
  change Cslib.Quantum.pauliY (y 0) (x 0) = _
  rw [pauliY_apply]

/-- The Pauli linear combination `n · σ = n₀ X + n₁ Y + n₂ Z` on `Fin 1 → Bool`. -/
private noncomputable def pauliDot (n : Fin 3 → ℝ) :
    Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  (n 0 : ℂ) • (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
    (n 1 : ℂ) • (pauliYGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
    (n 2 : ℂ) • (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)

private lemma pauliDot_isHermitian (n : Fin 3 → ℝ) :
    (pauliDot n).IsHermitian := by
  rw [Matrix.IsHermitian]
  apply ext_fin1_bool <;>
    simp only [Matrix.conjTranspose_apply, pauliDot, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, not_apply_bit, pauliYGate_apply, Gate.pauliZ_apply, bit1, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true, mul_zero, mul_one, zero_add,
      add_zero, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      star_neg, mul_neg] <;>
    ring

private lemma pauliDot_mul_self (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    pauliDot n * pauliDot n = 1 := by
  have hnC : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  apply ext_fin1_bool
  · rw [matrix_mul_apply_fin1, Matrix.one_apply_eq]
    simp only [pauliDot, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, not_apply_bit,
      pauliYGate_apply, Gate.pauliZ_apply, bit1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Bool.not_false, Bool.not_true, mul_zero, mul_one, zero_add, add_zero, mul_neg]
    linear_combination hnC - (n 1 : ℂ) ^ 2 * Complex.I_sq
  · rw [matrix_mul_apply_fin1, Matrix.one_apply_ne (by decide)]
    simp only [pauliDot, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, not_apply_bit,
      pauliYGate_apply, Gate.pauliZ_apply, bit1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Bool.not_false, Bool.not_true, mul_zero, mul_one, zero_add, add_zero, mul_neg]
    ring
  · rw [matrix_mul_apply_fin1, Matrix.one_apply_ne (by decide)]
    simp only [pauliDot, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, not_apply_bit,
      pauliYGate_apply, Gate.pauliZ_apply, bit1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Bool.not_false, Bool.not_true, mul_zero, mul_one, zero_add, add_zero, mul_neg]
    ring
  · rw [matrix_mul_apply_fin1, Matrix.one_apply_eq]
    simp only [pauliDot, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, not_apply_bit,
      pauliYGate_apply, Gate.pauliZ_apply, bit1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Bool.not_false, Bool.not_true, mul_zero, mul_one, zero_add, add_zero, mul_neg]
    linear_combination hnC - (n 1 : ℂ) ^ 2 * Complex.I_sq

private theorem rotAxis_mem_unitaryGroup (n : Fin 3 → ℝ)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    ((Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliDot n) ∈
      Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  set c : ℂ := (Real.cos (θ / 2) : ℂ)
  set s : ℂ := (Real.sin (θ / 2) : ℂ)
  set P := pauliDot n
  have hPstar : star P = P := pauliDot_isHermitian n
  have hP2 : P * P = 1 := pauliDot_mul_self n hn
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hstar_def :
      star (c • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - (Complex.I * s) • P) =
        c • 1 + (Complex.I * s) • P := by
    dsimp only [c, s]
    simp only [star_sub, star_smul, star_one, hPstar, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, neg_mul, neg_smul, sub_neg_eq_add,
      mul_comm (Real.sin (θ / 2) : ℂ)]
  rw [hstar_def]
  calc
    (c • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - (Complex.I * s) • P) *
        (c • 1 + (Complex.I * s) • P)
        = (c ^ 2) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
            (c * (Complex.I * s)) • P - ((Complex.I * s) * c) • P -
            ((Complex.I * s) * (Complex.I * s)) • (P * P) := by
          simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one, smul_smul, sq]
          module
    _ = (c ^ 2 + s ^ 2) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
          rw [hP2]
          have hcancel : c * (Complex.I * s) = (Complex.I * s) * c := by ring
          have hI : -((Complex.I * s) * (Complex.I * s)) = s ^ 2 := by
            linear_combination -(s ^ 2) * Complex.I_sq
          rw [hcancel, add_sub_cancel_right, sub_eq_add_neg, ← neg_smul, hI, ← add_smul]
    _ = 1 := by rw [hcs, one_smul]

/-- The single-qubit rotation `R_n(θ) = cos(θ/2) I - i sin(θ/2) (n · σ)` about a unit axis
`n ∈ S² ⊂ ℝ³`. -/
noncomputable def rotAxis (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    Gate 1 :=
  ⟨(Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliDot n,
    rotAxis_mem_unitaryGroup n hn θ⟩

theorem rotAxis_coe (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    (rotAxis n hn θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) •
          ((n 0 : ℂ) • (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
            (n 1 : ℂ) • (pauliYGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
            (n 2 : ℂ) • (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) := by
  rfl

@[simp] theorem rotAxis_apply (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotAxis n hn θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        (Real.cos (θ / 2) : ℂ) -
          Complex.I * (Real.sin (θ / 2) : ℂ) * (if y 0 then -(n 2 : ℂ) else (n 2 : ℂ))
      else
        -Complex.I * (Real.sin (θ / 2) : ℂ) *
          ((n 0 : ℂ) + (if y 0 then Complex.I else -Complex.I) * (n 1 : ℂ)) := by
  rw [rotAxis_coe]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
    not_apply_bit, pauliYGate_apply, Gate.pauliZ_apply, fin1_eq_iff]
  cases y 0 <;> cases x 0 <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    Bool.not_false, Bool.not_true, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero, zero_sub,
    mul_neg] <;> ring

/-- Single-qubit rotation `R_x(θ) = exp(-i θ X / 2)` about the `X` axis. -/
noncomputable def rotX (θ : ℝ) : Gate 1 :=
  rotAxis ![1, 0, 0] (by norm_num) θ

/-- Single-qubit rotation `R_y(θ) = exp(-i θ Y / 2)` about the `Y` axis. -/
noncomputable def rotY (θ : ℝ) : Gate 1 :=
  rotAxis ![0, 1, 0] (by norm_num) θ

/-- Single-qubit rotation `R_z(θ) = exp(-i θ Z / 2)` about the `Z` axis. -/
noncomputable def rotZ (θ : ℝ) : Gate 1 :=
  rotAxis ![0, 0, 1] (by norm_num) θ

theorem rotX_eq_rotAxis (θ : ℝ) : rotX θ = rotAxis ![1, 0, 0] (by norm_num) θ := by rfl

theorem rotY_eq_rotAxis (θ : ℝ) : rotY θ = rotAxis ![0, 1, 0] (by norm_num) θ := by rfl

theorem rotZ_eq_rotAxis (θ : ℝ) : rotZ θ = rotAxis ![0, 0, 1] (by norm_num) θ := by rfl

@[simp] theorem rotX_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotX θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [rotX, rotAxis_apply]
  cases y 0 <;> cases x 0 <;> simp

@[simp] theorem rotY_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotY θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ) := by
  rw [rotY, rotAxis_apply]
  cases y 0 <;> cases x 0 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_zero, Complex.ofReal_one, mul_zero,
      mul_one, zero_add, sub_zero, neg_zero]
  · linear_combination (Real.sin (θ / 2) : ℂ) * Complex.I_sq
  · linear_combination -(Real.sin (θ / 2) : ℂ) * Complex.I_sq

@[simp] theorem rotZ_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if y 0 then Complex.exp (Complex.I * (θ / 2)) else Complex.exp (-(Complex.I * (θ / 2)))
      else 0 := by
  rw [rotZ, rotAxis_apply]
  cases y 0 <;> cases x 0 <;> simp [exp_I_mul_div_two, exp_neg_I_mul_div_two]

@[simp] theorem rotAxis_zero (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    rotAxis n hn 0 = 1 := by
  apply Subtype.ext
  change (rotAxis n hn 0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1
  rw [rotAxis_coe]
  simp

theorem rotAxis_add (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ₁ θ₂ : ℝ) :
    rotAxis n hn (θ₁ + θ₂) = rotAxis n hn θ₁ * rotAxis n hn θ₂ := by
  apply Subtype.ext
  rw [Submonoid.coe_mul]
  change (rotAxis n hn (θ₁ + θ₂) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
    (rotAxis n hn θ₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (rotAxis n hn θ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  rw [rotAxis_coe, rotAxis_coe, rotAxis_coe]
  set P := pauliDot n
  have hP2 : P * P = 1 := pauliDot_mul_self n hn
  have hcos : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.cos (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) -
        (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) := by
    rw [add_div, Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  have hsin : (Real.sin ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.sin (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) +
        (Real.cos (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) := by
    rw [add_div, Real.sin_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
  change (Real.cos ((θ₁ + θ₂) / 2) : ℂ) • (1 : Matrix _ _ ℂ) -
      (Complex.I * (Real.sin ((θ₁ + θ₂) / 2) : ℂ)) • P =
    ((Real.cos (θ₁ / 2) : ℂ) • (1 : Matrix _ _ ℂ) - (Complex.I * (Real.sin (θ₁ / 2) : ℂ)) • P) *
      ((Real.cos (θ₂ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ₂ / 2) : ℂ)) • P)
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hP2]
  have h1 : (Real.cos (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) +
      (Complex.I * (Real.sin (θ₁ / 2) : ℂ)) * (Complex.I * (Real.sin (θ₂ / 2) : ℂ)) =
      (Real.cos ((θ₁ + θ₂) / 2) : ℂ) := by
    rw [hcos]
    linear_combination ((Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ)) * Complex.I_sq
  have h2 : (Real.cos (θ₁ / 2) : ℂ) * (Complex.I * (Real.sin (θ₂ / 2) : ℂ)) +
      (Complex.I * (Real.sin (θ₁ / 2) : ℂ)) * (Real.cos (θ₂ / 2) : ℂ) =
      Complex.I * (Real.sin ((θ₁ + θ₂) / 2) : ℂ) := by
    rw [hsin]
    ring
  rw [← h1, ← h2, add_smul, add_smul]
  module

@[simp] theorem star_rotAxis (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    star (rotAxis n hn θ) = rotAxis n hn (-θ) := by
  apply Subtype.ext
  change star (rotAxis n hn θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
    (rotAxis n hn (-θ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  rw [rotAxis_coe, rotAxis_coe]
  have hPstar : star (pauliDot n) = pauliDot n := pauliDot_isHermitian n
  change star ((Real.cos (θ / 2) : ℂ) • (1 : Matrix _ _ ℂ) -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliDot n) =
    (Real.cos (-θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (-θ / 2) : ℂ)) • pauliDot n
  simp only [star_sub, star_smul, star_one, hPstar, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    mul_neg, neg_mul, neg_smul, sub_neg_eq_add, mul_comm (Real.sin (θ / 2) : ℂ)]

theorem rotAxis_neg (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    rotAxis n hn (-θ) = (rotAxis n hn θ)⁻¹ := by
  rw [← star_rotAxis n hn θ]
  exact eq_inv_of_mul_eq_one_left (Unitary.star_mul_self _)

theorem det_rotAxis (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    Matrix.det (rotAxis n hn θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
  rw [det_fin1_bool]
  simp only [rotAxis_apply, bit1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  have hnC : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  linear_combination hcs + (Real.sin (θ / 2) : ℂ) ^ 2 * hnC -
    (Real.sin (θ / 2) : ℂ) ^ 2 * ((n 2 : ℂ) ^ 2 + (n 0 : ℂ) ^ 2) * Complex.I_sq +
    (Real.sin (θ / 2) : ℂ) ^ 2 * (n 1 : ℂ) ^ 2 * (Complex.I ^ 2 - 1) * Complex.I_sq

/-! ### 2. Exact Clifford+T rotation bridges -/

/-- `Gate.phaseT` equals `R_z(π / 4)` up to the global phase `exp(i π / 8)`. -/
theorem phaseT_eq_globalPhase_rotZ :
    (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (Complex.I * (Real.pi / 8)) •
        (rotZ (Real.pi / 4) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  apply ext_fin1_bool
  · simp only [Gate.phaseT_apply, Matrix.smul_apply, smul_eq_mul, rotZ_apply, bit1,
      Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add]
    have h0 : Complex.I * ((Real.pi : ℂ) / 8) + -(Complex.I * (((Real.pi / 4 : ℝ) : ℂ) / 2)) =
        0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  · simp [bit1]
  · simp [bit1]
  · simp only [Gate.phaseT_apply, Matrix.smul_apply, smul_eq_mul, rotZ_apply, bit1, ↓reduceIte,
      ← Complex.exp_add]
    congr 1
    push_cast; ring

/-- `Gate.phaseS` equals `R_z(π / 2)` up to the global phase `exp(i π / 4)`. -/
theorem phaseS_eq_globalPhase_rotZ :
    (Gate.phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (Complex.I * (Real.pi / 4)) •
        (rotZ (Real.pi / 2) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  apply ext_fin1_bool
  · simp only [Gate.phaseS_apply, Matrix.smul_apply, smul_eq_mul, rotZ_apply, bit1,
      Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add]
    have h0 : Complex.I * ((Real.pi : ℂ) / 4) + -(Complex.I * (((Real.pi / 2 : ℝ) : ℂ) / 2)) =
        0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  · simp [Gate.phaseS_apply, bit1]
  · simp [Gate.phaseS_apply, bit1]
  · simp only [Gate.phaseS_apply, Matrix.smul_apply, smul_eq_mul, rotZ_apply, bit1,
      ↓reduceIte, ← Complex.exp_add]
    have hpi : Complex.I * ((Real.pi : ℂ) / 4) + Complex.I * (((Real.pi / 2 : ℝ) : ℂ) / 2) =
        Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hpi, exp_I_mul_real, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp

/-- `H R_z(θ) H = R_x(θ)`. -/
theorem hadamard_conj_rotZ (θ : ℝ) :
    Gate.hadamard * rotZ θ * Gate.hadamard = rotX θ := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  apply ext_fin1_bool <;>
    simp only [matrix_mul_apply_fin1, Gate.hadamard_apply, rotZ_apply, rotX_apply, bit1,
      Bool.false_eq_true, Bool.true_eq_false, Bool.and_self, Bool.and_false, Bool.false_and,
      ↓reduceIte, mul_zero, add_zero, zero_add, exp_I_mul_div_two, exp_neg_I_mul_div_two]
  · linear_combination 2 * (Real.cos (θ / 2) : ℂ) * h2
  · linear_combination -2 * Complex.I * (Real.sin (θ / 2) : ℂ) * h2
  · linear_combination -2 * Complex.I * (Real.sin (θ / 2) : ℂ) * h2
  · linear_combination 2 * (Real.cos (θ / 2) : ℂ) * h2

/-- Conjugating `R_n(θ)` by `S = diag(1, i)` rotates the axis by 90 degrees about `Z`:
`S R_(n₀, n₁, n₂)(θ) S† = R_(-n₁, n₀, n₂)(θ)`. -/
theorem phaseS_conj_rotAxis (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    Gate.phaseS * rotAxis n hn θ * star Gate.phaseS =
      rotAxis ![-(n 1), n 0, n 2] (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith) θ := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  change ((Gate.phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (rotAxis n hn θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      star (Gate.phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) = _
  apply ext_fin1_bool <;>
    simp only [matrix_mul_apply_fin1, Matrix.star_apply, Gate.phaseS_apply, rotAxis_apply,
      bit1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, star_one,
      star_zero, Complex.star_def, Complex.conj_I, Complex.ofReal_neg]
  · ring
  · linear_combination -(Complex.I * (Real.sin (θ / 2) : ℂ) * (n 1 : ℂ)) * Complex.I_sq
  · linear_combination -(Complex.I * (Real.sin (θ / 2) : ℂ) * (n 1 : ℂ)) * Complex.I_sq
  · linear_combination
      -((Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) * (n 2 : ℂ)) * Complex.I_sq

/-- `S R_x(θ) S† = R_y(θ)`. -/
theorem phaseS_conj_rotX (θ : ℝ) :
    Gate.phaseS * rotX θ * star Gate.phaseS = rotY θ := by
  rw [rotX_eq_rotAxis, phaseS_conj_rotAxis, rotY_eq_rotAxis]
  congr 1
  funext i
  fin_cases i <;> simp

/-- `S† = S Z` (so `S†` is a length-2 product in Clifford+T). -/
theorem star_phaseS_eq :
    star Gate.phaseS = Gate.phaseS * Gate.pauliZ := by
  apply Subtype.ext
  rw [Submonoid.coe_mul]
  change star (Gate.phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = _
  apply ext_fin1_bool <;>
    simp [matrix_mul_apply_fin1, Matrix.star_apply, Gate.phaseS_apply, bit1]

/-! ### 3. `SU(2)` Euler decompositions and axis-angle conjugation -/

/-- Every single-qubit gate `U : Gate 1` factors as a global phase times an `SU(2)` gate
(`det V = 1`). -/
theorem su2_factor_globalPhase (U : Gate 1) :
    ∃ φ : ℝ, ∃ V : Gate 1,
      Matrix.det (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 ∧
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
          Complex.exp (Complex.I * φ) • (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  set w : ℂ := Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  have hw_norm : ‖w‖ = 1 := norm_det_gate U
  set φ : ℝ := w.arg / 2
  have hphase_mul : Complex.exp (-(Complex.I * (φ : ℂ))) *
      star (Complex.exp (-(Complex.I * (φ : ℂ)))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have h0 : -(Complex.I * (φ : ℂ)) + (starRingEnd ℂ) (-(Complex.I * (φ : ℂ))) = 0 := by
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [h0, Complex.exp_zero]
  let V : Gate 1 :=
    ⟨Complex.exp (-(Complex.I * (φ : ℂ))) • (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hphase_mul, one_smul]
      exact Matrix.mem_unitaryGroup_iff.mp U.property⟩
  refine ⟨φ, V, ?_, ?_⟩
  · change Matrix.det (Complex.exp (-(Complex.I * (φ : ℂ))) •
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) = 1
    rw [Matrix.det_smul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one]
    have hw_eq : w = Complex.exp (Complex.I * (w.arg : ℂ)) := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rw [hw_norm, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h.symm
    change Complex.exp (-(Complex.I * (φ : ℂ))) ^ 2 * w = 1
    rw [hw_eq, sq, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : -(Complex.I * (φ : ℂ)) + -(Complex.I * (φ : ℂ)) + Complex.I * (w.arg : ℂ) = 0 := by
      simp only [φ, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [h0, Complex.exp_zero]
  · change (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (Complex.I * (φ : ℂ)) •
        (Complex.exp (-(Complex.I * (φ : ℂ))) • (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

/-- Exact `Z–Y–Z` Euler decomposition for any `U ∈ SU(2)` (`det U = 1`). -/
theorem su2_euler_zyz_of_det_one {U : Gate 1}
    (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1) :
    ∃ α β γ : ℝ, U = rotZ α * rotY β * rotZ γ := by
  set M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  set a := M (bit1 false) (bit1 false)
  set b := M (bit1 false) (bit1 true)
  obtain ⟨hd, hc, hnorm⟩ := su2_entries hU
  have hnorm_ab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    linarith
  have ha_mem : ‖a‖ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [norm_nonneg a], by nlinarith [norm_nonneg a, norm_nonneg b]⟩
  set β : ℝ := 2 * Real.arccos ‖a‖
  set α : ℝ := -(a.arg + (-b).arg)
  set γ : ℝ := -(a.arg - (-b).arg)
  have hcosβ : Real.cos (β / 2) = ‖a‖ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos ha_mem.1 ha_mem.2]
  have hsinβ : Real.sin (β / 2) = ‖b‖ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos,
      show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg b)]
  have harg (z : ℂ) : (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
    rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I z
  have harg_star (z : ℂ) : (‖z‖ : ℂ) * Complex.exp (-(Complex.I * (z.arg : ℂ))) = star z := by
    have h := congrArg (starRingEnd ℂ) (harg z)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul] at h
    simpa only [Complex.star_def] using h
  refine ⟨α, β, γ, Subtype.ext ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  apply ext_fin1_bool <;>
    simp only [matrix_mul_apply_fin1, rotZ_apply, rotY_apply, bit1, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, hcosβ, hsinβ, hc, hd]
  · rw [mul_right_comm, ← Complex.exp_add, show -(Complex.I * ((α : ℂ) / 2)) +
      -(Complex.I * ((γ : ℂ) / 2)) = Complex.I * (a.arg : ℂ) by
        simp only [α, γ, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub]; ring,
      mul_comm (Complex.exp _) (‖a‖ : ℂ)]
    exact (harg a).symm
  · rw [mul_neg, neg_mul, mul_right_comm, ← Complex.exp_add, show -(Complex.I * ((α : ℂ) / 2)) +
      Complex.I * ((γ : ℂ) / 2) = Complex.I * ((-b).arg : ℂ) by
        simp only [α, γ, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub]; ring,
      mul_comm (Complex.exp _) (‖b‖ : ℂ), ← norm_neg b, harg (-b), neg_neg]
  · rw [mul_right_comm, ← Complex.exp_add, show Complex.I * ((α : ℂ) / 2) +
      -(Complex.I * ((γ : ℂ) / 2)) = -(Complex.I * ((-b).arg : ℂ)) by
        simp only [α, γ, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub]; ring,
      mul_comm (Complex.exp _) (‖b‖ : ℂ), ← norm_neg b, harg_star (-b), star_neg]
  · rw [mul_right_comm, ← Complex.exp_add, show Complex.I * ((α : ℂ) / 2) +
      Complex.I * ((γ : ℂ) / 2) = -(Complex.I * (a.arg : ℂ)) by
        simp only [α, γ, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub]; ring,
      mul_comm (Complex.exp _) (‖a‖ : ℂ)]
    exact (harg_star a).symm

/-- **`Z–Y–Z` Euler decomposition of `U(2)`** ([Nielsen & Chuang][NielsenChuang2010],
Section 4.2, Theorem 4.1): every single-qubit gate `U : Gate 1` factors as
`e^{i φ} R_z(α) R_y(β) R_z(γ)`. -/
theorem su2_euler_zyz (U : Gate 1) :
    ∃ φ α β γ : ℝ,
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        Complex.exp (Complex.I * φ) •
          ((rotZ α * rotY β * rotZ γ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  obtain ⟨φ, V, hV, hUV⟩ := su2_factor_globalPhase U
  obtain ⟨α, β, γ, rfl⟩ := su2_euler_zyz_of_det_one hV
  exact ⟨φ, α, β, γ, hUV⟩

/-- Every `U ∈ SU(2)` is an axis-angle rotation `rotAxis n hn θ` with `θ ∈ [0, 2π]`. -/
theorem su2_eq_rotAxis_Icc {U : Gate 1}
    (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1) :
    ∃ (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ),
      0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧ U = rotAxis n hn θ := by
  set a := (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (bit1 false) (bit1 false)
  set b := (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (bit1 false) (bit1 true)
  have hff : (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (bit1 false) (bit1 false) = a := rfl
  have hft : (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (bit1 false) (bit1 true) = b := rfl
  obtain ⟨hd, hc, hnorm⟩ := su2_entries hU
  change (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (bit1 true) (bit1 true) = star a at hd
  change (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (bit1 true) (bit1 false) = -star b at hc
  change a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 at hnorm
  have hare_mem : a.re ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im]
  set θ : ℝ := 2 * Real.arccos a.re
  have hθ0 : 0 ≤ θ := by linarith [Real.arccos_nonneg a.re]
  have hθpi : θ ≤ 2 * Real.pi := by linarith [Real.arccos_le_pi a.re]
  have hcos : Real.cos (θ / 2) = a.re := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos hare_mem.1 hare_mem.2]
  have hsin_sq : Real.sin (θ / 2) ^ 2 = a.im ^ 2 + b.re ^ 2 + b.im ^ 2 := by
    have hcos_sq : Real.cos (θ / 2) ^ 2 = a.re ^ 2 := by rw [hcos]
    linarith [Real.cos_sq_add_sin_sq (θ / 2), hcos_sq, hnorm]
  by_cases hs : Real.sin (θ / 2) = 0
  · have hzero : a.im = 0 ∧ b.re = 0 ∧ b.im = 0 := by
      rw [hs, zero_pow two_ne_zero] at hsin_sq
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    refine ⟨![0, 0, 1], by norm_num, θ, hθ0, hθpi, Subtype.ext ?_⟩
    rw [rotAxis_coe, hs, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero, hcos]
    apply ext_fin1_bool <;>
      simp only [hff, hft, hc, hd, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
        mul_one, mul_zero,
        show bit1 false ≠ bit1 true by decide,
        show bit1 true ≠ bit1 false by decide] <;>
      exact Complex.ext (by simp [hzero.2.1]) (by simp [hzero.1, hzero.2.2])
  · set s := Real.sin (θ / 2)
    set n : Fin 3 → ℝ := ![-b.im / s, -b.re / s, -a.im / s]
    have hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs]
      linarith [hsin_sq]
    refine ⟨n, hn, θ, hθ0, hθpi, Subtype.ext ?_⟩
    apply ext_fin1_bool <;>
      simp only [hff, hft, hc, hd, rotAxis_apply, bit1, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, hcos, n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_zero,
        zero_mul, sub_zero, add_zero, zero_add, one_mul, neg_zero,
        show Real.sin (θ / 2) = s from rfl] <;>
      first | (field_simp [hs]; ring) | field_simp [hs]

/-! #### Conjugation action of `rotZ` and `rotY` on Pauli vectors -/

private lemma conj_rotAxis_of_conj_pauliDot {V : Gate 1} {a b : Fin 3 → ℝ}
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1)
    (hconj : (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * pauliDot a *
        star (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = pauliDot b)
    (θ : ℝ) :
    V * rotAxis a ha θ * star V = rotAxis b hb θ := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  change (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      ((Real.cos (θ / 2) : ℂ) • (1 : Matrix _ _ ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliDot a) *
      star (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
    (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliDot b
  have hV : (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      star (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp V.property
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV, hconj]

private lemma pauliDot_conj_rotZ (φ : ℝ) (v : Fin 3 → ℝ) :
    (rotZ φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * pauliDot v *
        star (rotZ φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      pauliDot ![v 0 * Real.cos φ - v 1 * Real.sin φ,
        v 0 * Real.sin φ + v 1 * Real.cos φ, v 2] := by
  have hpm : Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) *
      Complex.exp (Complex.I * ((φ : ℂ) / 2)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hmp : Complex.exp (Complex.I * ((φ : ℂ) / 2)) *
      Complex.exp (-(Complex.I * ((φ : ℂ) / 2))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  apply ext_fin1_bool <;>
    simp only [matrix_mul_apply_fin1, Matrix.star_apply, pauliDot, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, rotZ_apply, not_apply_bit, pauliYGate_apply,
      Gate.pauliZ_apply, bit1, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false,
      Bool.not_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, star_zero, star_exp_I_div_two,
      star_exp_neg_I_div_two, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  · linear_combination (v 2 : ℂ) * hpm
  · linear_combination ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) * exp_neg_I_div_two_mul_self φ +
      (v 1 : ℂ) * (Real.sin φ : ℂ) * Complex.I_sq
  · linear_combination ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) * exp_I_div_two_mul_self φ +
      (v 1 : ℂ) * (Real.sin φ : ℂ) * Complex.I_sq
  · linear_combination -(v 2 : ℂ) * hmp

/-- Conjugating `R_v(θ)` by `R_z(φ)` rotates the axis by angle `φ` about `Z`. -/
theorem rotZ_conj_rotAxis (φ : ℝ) (v : Fin 3 → ℝ)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) (θ : ℝ) :
    rotZ φ * rotAxis v hv θ * star (rotZ φ) =
      rotAxis ![v 0 * Real.cos φ - v 1 * Real.sin φ,
        v 0 * Real.sin φ + v 1 * Real.cos φ, v 2] (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq φ + hv) θ :=
  conj_rotAxis_of_conj_pauliDot hv _ (pauliDot_conj_rotZ φ v) θ

private lemma pauliDot_conj_rotY (φ : ℝ) (v : Fin 3 → ℝ) :
    (rotY φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * pauliDot v *
        star (rotY φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      pauliDot ![v 0 * Real.cos φ + v 2 * Real.sin φ,
        v 1, -v 0 * Real.sin φ + v 2 * Real.cos φ] := by
  have hcos : (Real.cos φ : ℂ) =
      (Real.cos (φ / 2) : ℂ) ^ 2 - (Real.sin (φ / 2) : ℂ) ^ 2 := by
    exact_mod_cast cos_eq_cos_sq_sub_sin_sq_half φ
  have hsin : (Real.sin φ : ℂ) = 2 * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ) := by
    exact_mod_cast sin_eq_two_sin_cos_half φ
  have hcs : (Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  apply ext_fin1_bool <;>
    simp only [matrix_mul_apply_fin1, Matrix.star_apply, pauliDot, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, rotY_apply, not_apply_bit, pauliYGate_apply,
      Gate.pauliZ_apply, bit1, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false,
      Bool.not_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, add_zero, zero_add, mul_one, star_neg, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
      hcos, hsin]
  · ring
  · linear_combination -Complex.I * (v 1 : ℂ) * hcs
  · linear_combination Complex.I * (v 1 : ℂ) * hcs
  · ring

/-- **Axis-frame conjugation in `SU(2)`:** for any orthonormal pair `(n, m)` in `ℝ³`, there exists
`V ∈ SU(2)` conjugating `R_z(θ) ↦ R_n(θ)` and `R_y(θ) ↦ R_m(θ)` simultaneously for all `θ`. -/
theorem su2_exists_conj_axes {n m : Fin 3 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1)
    (horth : n 0 * m 0 + n 1 * m 1 + n 2 * m 2 = 0) :
    ∃ V : Gate 1,
      Matrix.det (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 ∧
        (∀ θ : ℝ, V * rotZ θ * star V = rotAxis n hn θ) ∧
        (∀ θ : ℝ, V * rotY θ * star V = rotAxis m hm θ) := by
  have hn2_mem : n 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  set β : ℝ := Real.arccos (n 2)
  have hcosβ : Real.cos β = n 2 := Real.cos_arccos hn2_mem.1 hn2_mem.2
  have hsinβ : Real.sin β = Real.sqrt (n 0 ^ 2 + n 1 ^ 2) := by
    rw [Real.sin_arccos]; congr 1; linarith
  obtain ⟨α, hα_cos, hα_sin⟩ := polar_coords (n 0) (n 1)
  rw [← hsinβ] at hα_cos hα_sin
  -- Rotate `m` backward by `rotZ (-α)` and `rotY (-β)` into the XY-plane:
  set p₀ : ℝ := Real.cos α * m 0 + Real.sin α * m 1
  set p₁ : ℝ := -Real.sin α * m 0 + Real.cos α * m 1
  set p₂ : ℝ := m 2
  set u₀ : ℝ := Real.cos β * p₀ - Real.sin β * p₂
  set u₁ : ℝ := p₁
  have hu₂ : Real.sin β * p₀ + Real.cos β * p₂ = 0 := by
    calc
      Real.sin β * p₀ + Real.cos β * p₂
          = (Real.sin β * Real.cos α) * m 0 + (Real.sin β * Real.sin α) * m 1 +
              Real.cos β * m 2 := by ring
      _ = n 0 * m 0 + n 1 * m 1 + n 2 * m 2 := by rw [hα_cos, hα_sin, hcosβ]
      _ = 0 := horth
  have hu_norm : u₀ ^ 2 + u₁ ^ 2 = 1 := by
    have hp : p₀ ^ 2 + p₁ ^ 2 + p₂ ^ 2 = 1 := by
      linear_combination (m 0 ^ 2 + m 1 ^ 2) * Real.cos_sq_add_sin_sq α + hm
    have hsum : u₀ ^ 2 + u₁ ^ 2 + (Real.sin β * p₀ + Real.cos β * p₂) ^ 2 =
        p₀ ^ 2 + p₁ ^ 2 + p₂ ^ 2 := by
      linear_combination (p₀ ^ 2 + p₂ ^ 2) * Real.cos_sq_add_sin_sq β
    rw [hu₂, zero_pow two_ne_zero, add_zero, hp] at hsum
    exact hsum
  obtain ⟨γ, hγ_cos, hγ_sin⟩ := polar_coords u₁ (-u₀)
  have hu_sqrt : Real.sqrt (u₁ ^ 2 + (-u₀) ^ 2) = 1 := by
    rw [show u₁ ^ 2 + (-u₀) ^ 2 = 1 by linarith [hu_norm], Real.sqrt_one]
  rw [hu_sqrt, one_mul] at hγ_cos hγ_sin
  let V : Gate 1 := rotZ α * rotY β * rotZ γ
  have hdetV : Matrix.det (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
    dsimp only [V]
    rw [det_gate_mul, det_gate_mul, rotZ_eq_rotAxis, rotY_eq_rotAxis, rotZ_eq_rotAxis,
      det_rotAxis, det_rotAxis, det_rotAxis, mul_one, mul_one]
  have hconj_zyz : ∀ v : Fin 3 → ℝ,
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * pauliDot v *
          star (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        (rotZ α : Matrix _ _ ℂ) *
          ((rotY β : Matrix _ _ ℂ) *
            ((rotZ γ : Matrix _ _ ℂ) * pauliDot v * star (rotZ γ : Matrix _ _ ℂ)) *
            star (rotY β : Matrix _ _ ℂ)) *
          star (rotZ α : Matrix _ _ ℂ) := fun v => by
    simp only [V, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
  refine ⟨V, hdetV, fun θ => ?_, fun θ => ?_⟩
  · rw [rotZ_eq_rotAxis]
    refine conj_rotAxis_of_conj_pauliDot (by norm_num) hn ?_ θ
    rw [hconj_zyz, pauliDot_conj_rotZ, pauliDot_conj_rotY, pauliDot_conj_rotZ]
    congr 1
    funext i
    fin_cases i <;> simp [hα_cos, hα_sin, hcosβ]
  · rw [rotY_eq_rotAxis]
    refine conj_rotAxis_of_conj_pauliDot (by norm_num) hm ?_ θ
    rw [hconj_zyz, pauliDot_conj_rotZ, pauliDot_conj_rotY, pauliDot_conj_rotZ]
    have hβ := Real.cos_sq_add_sin_sq β
    have hα := Real.cos_sq_add_sin_sq α
    congr 1
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, one_mul, add_zero, zero_add, hγ_sin, hγ_cos]
    · linear_combination (m 0) * hα + Real.cos α * p₀ * hβ - Real.cos α * Real.sin β * hu₂
    · linear_combination (m 1) * hα + Real.sin α * p₀ * hβ - Real.sin α * Real.sin β * hu₂
    · linear_combination p₂ * hβ - Real.cos β * hu₂

/-- **Orthogonal-axis Euler decomposition in `SU(2)`:** for any orthonormal pair `(n, m)` in `ℝ³`
and any `U ∈ SU(2)`, there exist `α, β, γ ∈ ℝ` with `U = R_n(α) R_m(β) R_n(γ)`. -/
theorem su2_euler_orthAxes {n m : Fin 3 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1)
    (horth : n 0 * m 0 + n 1 * m 1 + n 2 * m 2 = 0)
    {U : Gate 1} (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1) :
    ∃ α β γ : ℝ, U = rotAxis n hn α * rotAxis m hm β * rotAxis n hn γ := by
  obtain ⟨V, hdetV, hVZ, hVY⟩ := su2_exists_conj_axes hn hm horth
  let U' : Gate 1 := star V * U * V
  have hdetU' : Matrix.det (U' : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
    dsimp only [U']
    rw [det_gate_mul, det_gate_mul, det_gate_star, hdetV, hU, star_one, one_mul, one_mul]
  obtain ⟨α, β, γ, hU'⟩ := su2_euler_zyz_of_det_one hdetU'
  refine ⟨α, β, γ, ?_⟩
  have hVU : V * U' * star V = U := by
    dsimp only [U']
    calc
      V * (star V * U * V) * star V
          = (V * star V) * U * (V * star V) := by simp only [mul_assoc]
      _ = U := by rw [Unitary.mul_star_self V, one_mul, mul_one]
  rw [← hVU, hU', conj_mul_gate, conj_mul_gate, hVZ α, hVY β, hVZ γ]

private lemma conj_rotAxis_lincomb {S : Gate 1} {n m u : Fin 3 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1)
    (hZ : S * rotZ Real.pi * star S = rotAxis n hn Real.pi)
    (hY : S * rotY Real.pi * star S = rotAxis m hm Real.pi)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    (hu_eq : ∀ i : Fin 3, a * n i + b * m i = u i) (θ : ℝ) :
    S * rotAxis ![0, b, a] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith) θ * star S = rotAxis u hu θ := by
  have hextract {v w : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1)
      (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1)
      (h : S * rotAxis v hv Real.pi * star S = rotAxis w hw Real.pi) :
      (S : Matrix _ _ ℂ) * pauliDot v * star (S : Matrix _ _ ℂ) = pauliDot w := by
    have hpi (x : Fin 3 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) :
        (rotAxis x hx Real.pi : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
          (-Complex.I) • pauliDot x := by
      change (Real.cos (Real.pi / 2) : ℂ) • 1 -
          (Complex.I * (Real.sin (Real.pi / 2) : ℂ)) • pauliDot x = _
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    have h1 := congrArg (Complex.I • ·) (congrArg Subtype.val h)
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star, hpi v hv, hpi w hw,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul] at h1
    simpa only [mul_neg, Complex.I_mul_I, neg_neg, one_smul] using h1
  have hSZ := hextract (v := ![0, 0, 1]) (by norm_num) hn
    (by simpa only [← rotZ_eq_rotAxis] using hZ)
  have hSY := hextract (v := ![0, 1, 0]) (by norm_num) hm
    (by simpa only [← rotY_eq_rotAxis] using hY)
  refine conj_rotAxis_of_conj_pauliDot _ hu ?_ θ
  have hdecomp : pauliDot ![0, b, a] =
      (a : ℂ) • pauliDot ![0, 0, 1] + (b : ℂ) • pauliDot ![0, 1, 0] := by
    simp only [pauliDot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, zero_add, add_zero]
    module
  rw [hdecomp, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, hSZ, hSY]
  have huC (i : Fin 3) : (a : ℂ) * (n i : ℂ) + (b : ℂ) * (m i : ℂ) = (u i : ℂ) := by
    exact_mod_cast hu_eq i
  dsimp only [pauliDot]
  rw [← huC 0, ← huC 1, ← huC 2]
  module

/-- **Five-factor axis decomposition in `SU(2)`:** for any two unit axes `n₁, n₂` in `ℝ³` with
`(n₁ · n₂)² ≤ 1 / 2` and any `U ∈ SU(2)`, there exist `t, α, β, γ ∈ ℝ` such that
`U = R_{n₁}(α) R_{n₂}(t) R_{n₁}(β) R_{n₂}(-t) R_{n₁}(γ)`. -/
theorem su2_five_factor_axes {n₁ n₂ : Fin 3 → ℝ}
    (hn₁ : n₁ 0 ^ 2 + n₁ 1 ^ 2 + n₁ 2 ^ 2 = 1)
    (hn₂ : n₂ 0 ^ 2 + n₂ 1 ^ 2 + n₂ 2 ^ 2 = 1)
    (hdot : (n₁ 0 * n₂ 0 + n₁ 1 * n₂ 1 + n₁ 2 * n₂ 2) ^ 2 ≤ 1 / 2)
    {U : Gate 1} (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1) :
    ∃ t α β γ : ℝ,
      U = rotAxis n₁ hn₁ α * rotAxis n₂ hn₂ t * rotAxis n₁ hn₁ β *
        rotAxis n₂ hn₂ (-t) * rotAxis n₁ hn₁ γ := by
  set a : ℝ := n₁ 0 * n₂ 0 + n₁ 1 * n₂ 1 + n₁ 2 * n₂ 2
  set b : ℝ := Real.sqrt (1 - a ^ 2)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab : a ^ 2 + b ^ 2 = 1 := by linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 - a ^ 2 by linarith)]
  let m₂ : Fin 3 → ℝ := fun i => (n₁ i - a * n₂ i) / b
  have hm₂_unit : m₂ 0 ^ 2 + m₂ 1 ^ 2 + m₂ 2 ^ 2 = 1 := by
    dsimp only [m₂]
    field_simp [hb_pos.ne']
    linear_combination hn₁ + a ^ 2 * hn₂ - hab
  have hm₂_orth : n₂ 0 * m₂ 0 + n₂ 1 * m₂ 1 + n₂ 2 * m₂ 2 = 0 := by
    dsimp only [m₂]
    field_simp [hb_pos.ne']
    linear_combination -a * hn₂
  have hlin : ∀ i : Fin 3, a * n₂ i + b * m₂ i = n₁ i := fun i => by
    dsimp only [m₂]
    field_simp [hb_pos.ne']
    ring
  obtain ⟨S, hdetS, hSZ, hSY⟩ := su2_exists_conj_axes hn₂ hm₂_unit hm₂_orth
  have hSu₁ : ∀ θ, S * rotAxis ![0, b, a] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith) θ * star S = rotAxis n₁ hn₁ θ :=
    conj_rotAxis_lincomb hn₂ hm₂_unit (hSZ Real.pi) (hSY Real.pi) hab hn₁ hlin
  set t : ℝ := Real.arccos (-(a ^ 2) / b ^ 2)
  have hcost : Real.cos t = -(a ^ 2) / b ^ 2 := Real.cos_arccos
    (by rw [le_div_iff₀ (sq_pos_of_pos hb_pos)]; linarith)
    (by rw [div_le_iff₀ (sq_pos_of_pos hb_pos)]; nlinarith [sq_nonneg a, sq_nonneg b])
  let u₁ : Fin 3 → ℝ := ![0, b, a]
  let u₃ : Fin 3 → ℝ := ![-(b * Real.sin t), b * Real.cos t, a]
  have hu₁ : u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2 = 1 := by
    simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have hu₃ : u₃ 0 ^ 2 + u₃ 1 ^ 2 + u₃ 2 ^ 2 = 1 := by
    simp only [u₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination b ^ 2 * Real.cos_sq_add_sin_sq t + hab
  have hu₁₃_orth : u₁ 0 * u₃ 0 + u₁ 1 * u₃ 1 + u₁ 2 * u₃ 2 = 0 := by
    simp only [u₁, u₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hcost]
    field_simp [hb_pos.ne']
    ring
  have hdetU' : Matrix.det
      ((star S * U * S : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
    rw [det_gate_mul, det_gate_mul, det_gate_star, hdetS, hU, star_one, one_mul, mul_one]
  obtain ⟨α, β, γ, hU'⟩ := su2_euler_orthAxes hu₁ hu₃ hu₁₃_orth hdetU'
  have hS_u₃ : S * rotAxis u₃ hu₃ β * star S =
      rotAxis n₂ hn₂ t * rotAxis n₁ hn₁ β * rotAxis n₂ hn₂ (-t) := by
    have hrotZ_u₁ : rotZ t * rotAxis u₁ hu₁ β * star (rotZ t) = rotAxis u₃ hu₃ β := by
      rw [rotZ_conj_rotAxis t u₁ hu₁ β]
      congr 1
      funext i
      fin_cases i <;> simp [u₁, u₃]
    rw [← hrotZ_u₁, conj_mul_gate, conj_mul_gate, hSZ t, hSu₁ β, ← star_rotAxis n₂ hn₂ t,
      ← hSZ t, conj_star_gate]
  refine ⟨t, α, β, γ, ?_⟩
  have hU_conj : U = S * (star S * U * S) * star S := by
    simp only [mul_assoc, Unitary.mul_star_self S, mul_one]
    rw [← mul_assoc, Unitary.mul_star_self S, one_mul]
  rw [hU_conj, hU', conj_mul_gate, conj_mul_gate, hSu₁ α, hS_u₃, hSu₁ γ]
  simp only [mul_assoc]

/-! ### 4. Operator norm and Dawson–Nielsen exact `SU(2)` commutator factorization -/

/-- Exact `ℓ²` operator-norm distance from `rotAxis n hn θ` to the identity:
`‖rotAxis n hn θ - 1‖ = 2 |sin(θ / 4)|`. -/
theorem norm_rotAxis_sub_one (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) :
    ‖(rotAxis n hn θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ =
      2 * |Real.sin (θ / 4)| := by
  set U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    (rotAxis n hn θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  have hU_unit : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (rotAxis n hn θ).property
  have hU_add_star : U + star U = ((2 * Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
    have hstar : star U = (rotAxis n hn (-θ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :=
      congrArg Subtype.val (star_rotAxis n hn θ)
    rw [hstar]
    dsimp only [U]
    rw [rotAxis_coe, rotAxis_coe]
    simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
      sub_neg_eq_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [sub_add_add_cancel, ← add_smul]
    congr 1
    ring
  have htrig : (2 : ℝ) - 2 * Real.cos (θ / 2) = (2 * |Real.sin (θ / 4)|) ^ 2 := by
    rw [cos_half_eq_one_sub_two_sin_sq θ, mul_pow, sq_abs]
    ring
  have hgram : star (U - 1) * (U - 1) =
      (((2 * |Real.sin (θ / 4)|) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    calc
      star (U - 1) * (U - 1)
          = star U * U - star U - U + 1 := by
              simp only [star_sub, star_one, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
              abel
      _ = (2 : ℂ) • (1 : Matrix _ _ ℂ) - (U + star U) := by
              rw [hU_unit, two_smul]
              abel
      _ = ((2 - 2 * Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
              rw [hU_add_star, Complex.ofReal_sub, Complex.ofReal_ofNat, sub_smul]
      _ = (((2 * |Real.sin (θ / 4)|) ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by rw [htrig]
  have hnorm_sq : ‖U - 1‖ ^ 2 = (2 * |Real.sin (θ / 4)|) ^ 2 := by
    rw [sq, ← CStarRing.norm_star_mul_self, hgram, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), norm_one, mul_one]
  have hnn_lhs : 0 ≤ ‖U - 1‖ := norm_nonneg _
  have hnn_rhs : 0 ≤ 2 * |Real.sin (θ / 4)| := by positivity
  nlinarith

private lemma exists_orth_unit_vec (n : Fin 3 → ℝ) :
    ∃ m : Fin 3 → ℝ,
      m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 ∧ n 0 * m 0 + n 1 * m 1 + n 2 * m 2 = 0 := by
  by_cases h01 : n 0 ^ 2 + n 1 ^ 2 = 0
  · refine ⟨![1, 0, 0], by norm_num, ?_⟩
    have hn0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    simp [hn0]
  · set r := Real.sqrt (n 0 ^ 2 + n 1 ^ 2)
    have hpos : 0 < n 0 ^ 2 + n 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h01)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hr2 : r ^ 2 = n 0 ^ 2 + n 1 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨![-(n 1) / r, n 0 / r, 0], ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hr]
      linarith [hr2]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

private lemma exists_conj_rotAxis {a b : Fin 3 → ℝ}
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1) :
    ∃ S : Gate 1,
      Matrix.det (S : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 ∧
        ∀ θ : ℝ, S * rotAxis a ha θ * star S = rotAxis b hb θ := by
  obtain ⟨a', ha', ha_orth⟩ := exists_orth_unit_vec a
  obtain ⟨b', hb', hb_orth⟩ := exists_orth_unit_vec b
  obtain ⟨S₁, hdet₁, hS₁Z, _⟩ := su2_exists_conj_axes ha ha' ha_orth
  obtain ⟨S₂, hdet₂, hS₂Z, _⟩ := su2_exists_conj_axes hb hb' hb_orth
  refine ⟨S₂ * star S₁, ?_, fun θ => ?_⟩
  · rw [det_gate_mul, det_gate_star, hdet₂, hdet₁, star_one, mul_one]
  · calc
      (S₂ * star S₁) * rotAxis a ha θ * star (S₂ * star S₁)
          = S₂ * (star S₁ * (S₁ * rotZ θ * star S₁) * S₁) * star S₂ := by
              rw [hS₁Z θ, star_mul, star_star]
              simp only [mul_assoc]
      _ = S₂ * rotZ θ * star S₂ := by
              have h1 : star S₁ * S₁ = 1 := Unitary.star_mul_self S₁
              simp only [← mul_assoc]
              rw [show S₂ * star S₁ * S₁ = S₂ * (star S₁ * S₁) by rw [mul_assoc], h1, mul_one,
                show S₂ * rotZ θ * star S₁ * S₁ = S₂ * rotZ θ * (star S₁ * S₁) by
                  simp only [mul_assoc], h1, mul_one]
      _ = rotAxis b hb θ := hS₂Z θ

private lemma star_rotX (φ : ℝ) : star (rotX φ) = rotX (-φ) :=
  star_rotAxis ![1, 0, 0] (by norm_num) φ

private lemma star_rotY (φ : ℝ) : star (rotY φ) = rotY (-φ) :=
  star_rotAxis ![0, 1, 0] (by norm_num) φ

private lemma rotX_rotY_commutator_re (φ : ℝ) :
    (((rotX φ * rotY φ * star (rotX φ) * star (rotY φ) : Gate 1) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (bit1 false) (bit1 false)).re =
      1 - 2 * Real.sin (φ / 2) ^ 4 := by
  rw [star_rotX, star_rotY]
  simp only [Submonoid.coe_mul, matrix_mul_apply_fin1, rotX_apply, rotY_apply, bit1,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, neg_div, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, mul_neg]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
  have hcs := Real.cos_sq_add_sin_sq (φ / 2)
  linear_combination (Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 + 1) * hcs

private lemma norm_conj_sub_one (S U : Gate 1) :
    ‖((S * U * star S : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ =
      ‖(U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ := by
  have hS : (S : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      star (S : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp S.property
  have hrewrite :
      ((S * U * star S : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1 =
        (S : Matrix _ _ ℂ) * ((U : Matrix _ _ ℂ) - 1) * star (S : Matrix _ _ ℂ) := by
    simp only [Submonoid.coe_mul, mul_sub, sub_mul, Matrix.mul_one, hS]
    rfl
  rw [hrewrite, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem S.property),
    CStarRing.norm_mem_unitary_mul _ S.property]

/-- **Exact `SU(2)` balanced group-commutator factorization**
([Dawson & Nielsen][DawsonNielsen2006], Section 4.1, "Balanced commutators in `SU(2)`"): every
`U ∈ SU(2)` factors as a group commutator `U = V * W * star V * star W` with `V, W ∈ SU(2)` and
global balanced bounds `‖V - 1‖ ≤ √‖U - 1‖`, `‖W - 1‖ ≤ √‖U - 1‖`. This establishes the rigorous
global constant `c_gc = 1` for all `U ∈ SU(2)`, whereas Section 4.1 gives an informal local
asymptotic `c_gc ≈ 1 / √2` near the identity and leaves an explicit global bound to the reader. -/
theorem su2_commutator_factor {U : Gate 1}
    (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1) :
    ∃ V W : Gate 1,
      Matrix.det (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 ∧
        Matrix.det (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 ∧
        U = V * W * star V * star W ∧
        ‖(V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ ≤
          Real.sqrt ‖(U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ ∧
        ‖(W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ ≤
          Real.sqrt ‖(U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ := by
  obtain ⟨n, hn, ψ, hψ0, hψ2pi, rfl⟩ := su2_eq_rotAxis_Icc hU
  have hsin_nn : 0 ≤ Real.sin (ψ / 4) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  set r : ℝ := Real.sqrt (Real.sin (ψ / 4))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr (Real.sin_le_one _)
  set φ : ℝ := 2 * Real.arcsin r
  have hφ0 : 0 ≤ φ := by linarith [Real.arcsin_nonneg.mpr hr0]
  have hφpi : φ ≤ Real.pi := by linarith [Real.arcsin_le_pi_div_two r]
  have hsinφ2 : Real.sin (φ / 2) = r := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) hr1]
  have hsinφ2_sq : Real.sin (φ / 2) ^ 2 = Real.sin (ψ / 4) := by
    rw [hsinφ2, Real.sq_sqrt hsin_nn]
  -- Let `C = rotX φ * rotY φ * star (rotX φ) * star (rotY φ) ∈ SU(2)`:
  let C : Gate 1 := rotX φ * rotY φ * star (rotX φ) * star (rotY φ)
  have hdetC : Matrix.det (C : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
    dsimp only [C]
    rw [det_gate_mul, det_gate_mul, det_gate_mul, det_gate_star, det_gate_star,
      rotX_eq_rotAxis, rotY_eq_rotAxis, det_rotAxis, det_rotAxis, star_one]
    ring
  obtain ⟨a, ha, ψ', hψ'0, hψ'2pi, hCeq⟩ := su2_eq_rotAxis_Icc hdetC
  have hcos_eq : Real.cos (ψ' / 2) = Real.cos (ψ / 2) := by
    have hCre := rotX_rotY_commutator_re φ
    have hCeq_re : ((C : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (bit1 false) (bit1 false)).re =
        Real.cos (ψ' / 2) := by
      rw [hCeq]
      simp only [rotAxis_apply, bit1, Bool.false_eq_true, ↓reduceIte, Complex.sub_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero]
    have hcosψ := cos_half_eq_one_sub_two_sin_sq ψ
    have hpow4 : Real.sin (φ / 2) ^ 4 = Real.sin (ψ / 4) ^ 2 := by
      rw [show Real.sin (φ / 2) ^ 4 = (Real.sin (φ / 2) ^ 2) ^ 2 by ring, hsinφ2_sq]
    linarith
  have hψ_eq : ψ' = ψ := by
    have hhalf := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos_eq
    linarith
  subst hψ_eq
  obtain ⟨S, hdetS, hSconj⟩ := exists_conj_rotAxis ha hn
  let V : Gate 1 := S * rotX φ * star S
  let W : Gate 1 := S * rotY φ * star S
  have hdetV : Matrix.det (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
    rw [det_conj_gate hdetS, rotX_eq_rotAxis, det_rotAxis]
  have hdetW : Matrix.det (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
    rw [det_conj_gate hdetS, rotY_eq_rotAxis, det_rotAxis]
  have hcomm : rotAxis n hn ψ' = V * W * star V * star W := by
    rw [← hSconj ψ', ← hCeq]
    dsimp only [C, V, W]
    rw [conj_mul_gate, conj_mul_gate, conj_mul_gate, conj_star_gate, conj_star_gate]
  have hnorm_bound : 2 * |Real.sin (φ / 4)| ≤
      Real.sqrt ‖(rotAxis n hn ψ' : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ := by
    rw [norm_rotAxis_sub_one, abs_of_nonneg hsin_nn]
    apply Real.le_sqrt_of_sq_le
    have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (φ / 4) := by
      rw [← Real.cos_pi_div_four]
      exact Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩ (by linarith)
    have hcos_sq : (1 : ℝ) / 2 ≤ Real.cos (φ / 4) ^ 2 := by
      have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hdouble : Real.sin (φ / 2) = 2 * Real.sin (φ / 4) * Real.cos (φ / 4) := by
      have h := sin_eq_two_sin_cos_half (φ / 2)
      rwa [show φ / 2 / 2 = φ / 4 by ring] at h
    have hsq_eq : 2 * Real.sin (φ / 2) ^ 2 =
        8 * Real.sin (φ / 4) ^ 2 * Real.cos (φ / 4) ^ 2 := by
      rw [hdouble]; ring
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (Real.sin (φ / 4)), hsinφ2_sq, hsq_eq, hcos_sq]
  have hnormV : ‖(V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ = 2 * |Real.sin (φ / 4)| := by
    rw [norm_conj_sub_one, rotX_eq_rotAxis, norm_rotAxis_sub_one]
  have hnormW : ‖(W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ = 2 * |Real.sin (φ / 4)| := by
    rw [norm_conj_sub_one, rotY_eq_rotAxis, norm_rotAxis_sub_one]
  exact ⟨V, W, hdetV, hdetW, hcomm, hnormV ▸ hnorm_bound, hnormW ▸ hnorm_bound⟩

end Cslib.Quantum.Synthesis
