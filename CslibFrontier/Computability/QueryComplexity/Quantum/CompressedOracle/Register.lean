/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracleLocal

/-!
# Compression and query operators on one register

The local reflection swaps an empty cell and a uniform value. Conjugating a
value-controlled operation by this reflection gives the compressed query on that cell.
-/

public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset

open scoped Kronecker InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The **controlled operator** `∑ k, |k⟩⟨k| ⊗ A k`: block diagonal, with the control `k` first.
It is Mathlib's `Matrix.blockDiagonal`, which puts the control second, with the factors swapped
(`controlled_submatrix_swap`); `Cslib.Quantum.TableRegister.ctrl` is `blockDiagonal` for a control
by a table (`ctrl_eq_controlled_submatrix_swap`). -/
@[expose]
def controlled (A : κ → Matrix ι ι ℂ) : Matrix (κ × ι) (κ × ι) ℂ :=
  (blockDiagonal A).submatrix Prod.swap Prod.swap

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
@[simp] theorem controlled_apply (A : κ → Matrix ι ι ℂ) (i j : κ × ι) :
    controlled A i j = if i.1 = j.1 then A i.1 i.2 j.2 else 0 :=
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- `1 ⊗ A` is controlled in the trivial way: Mathlib's `Matrix.one_kronecker`. -/
theorem one_kronecker_eq_controlled (A : Matrix ι ι ℂ) :
    (1 : Matrix κ κ ℂ) ⊗ₖ A = controlled fun _ => A := by
  rw [Matrix.one_kronecker]
  rfl

omit [DecidableEq ι] in
theorem controlled_mul_controlled (A B : κ → Matrix ι ι ℂ) :
    controlled A * controlled B = controlled fun k => A k * B k := by
  ext ⟨k, i⟩ ⟨k', j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, controlled_apply, ite_mul, zero_mul,
    mul_ite, mul_zero]
  by_cases hk : k = k'
  · subst hk
    simp
  · simp only [hk, ite_false]
    refine sum_eq_zero fun k'' _ => sum_eq_zero fun i'' _ => ?_
    split_ifs <;> simp_all

/-- A rank-one operator `|u⟩⟨v|` applied to `φ`. -/
theorem vecMulVec_toEuclideanLin (u v φ : EuclideanSpace ℂ ι) :
    (vecMulVec u.ofLp (star v.ofLp)).toEuclideanLin φ = ⟪v, φ⟫_ℂ • u := by
  ext i
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, vecMulVec_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
    Pi.star_apply, sum_mul]
  exact sum_congr rfl fun j _ => by ring

end Cslib.Quantum.CompressedOracle

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset

open Cslib.Crypto.QROM (decompDiff decompDiff_eq localDecomp)

open scoped Kronecker InnerProductSpace ComplexConjugate

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- The matrix of the reflection about the hyperplane orthogonal to `decompDiff V`.
The entry formula also makes sense for an empty value type. -/
@[expose]
noncomputable def F : Matrix (Option V) (Option V) ℂ :=
  1 - vecMulVec (decompDiff V).ofLp (star (decompDiff V).ofLp)

variable {V}

/-- `F` is self-adjoint. -/
theorem F_conjTranspose : (F V)ᴴ = F V := by
  rw [F, conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

/-- The matrix used by the database acts as the QROM single-slot compression isometry. -/
theorem F_toEuclideanLin [Nonempty V] (φ : EuclideanSpace ℂ (Option V)) :
    (F V).toEuclideanLin φ = localDecomp V φ := by
  rw [F, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply,
    vecMulVec_toEuclideanLin, Cslib.Crypto.QROM.localDecomp_apply_eq]

/-- The matrix inherits involutivity from the single-slot isometry. -/
theorem F_mul_self [Nonempty V] : F V * F V = 1 := by
  apply Matrix.toEuclideanLin.injective
  ext1 φ
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, F_toEuclideanLin, F_toEuclideanLin,
    Cslib.Crypto.QROM.localDecomp_involutive, Matrix.toLpLin_one, LinearMap.id_apply]

/-- `F` is unitary. -/
theorem F_mem_unitaryGroup [Nonempty V] : F V ∈ unitaryGroup (Option V) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, F_conjTranspose, F_mul_self]

variable {Dev : Type*} [Fintype Dev] [DecidableEq Dev]

variable (V) in
/-- The controlled operator `C = ∑ o, C o ⊗ |o⟩⟨o|` on `Dev × Option V`: the value `o` of the
register controls the operator `C o` on the device. It is Mathlib's `Matrix.blockDiagonal`, with the
control second, and `controlled C` with the factors swapped (`valueControlled_eq_submatrix`). -/
@[expose]
def valueControlled (C : Option V → Matrix Dev Dev ℂ) :
    Matrix (Dev × Option V) (Dev × Option V) ℂ :=
  blockDiagonal C

variable (V) in
/-- The compressed-oracle query `O = (1 ⊗ F) C (1 ⊗ F)`, generalizing Eq. (7) of Don et al.
[DonFehrMajenzSchaffner2022] by replacing CNOT with the controlled operator `C`. -/
@[expose]
noncomputable def compressedQuery (C : Option V → Matrix Dev Dev ℂ) :
    Matrix (Dev × Option V) (Dev × Option V) ℂ :=
  ((1 : Matrix Dev Dev ℂ) ⊗ₖ F V) * valueControlled V C * ((1 : Matrix Dev Dev ℂ) ⊗ₖ F V)

omit [Fintype V] [Fintype Dev] [DecidableEq Dev] in
theorem valueControlled_eq_submatrix (C : Option V → Matrix Dev Dev ℂ) :
    valueControlled V C =
      (controlled C).submatrix (Equiv.prodComm Dev (Option V)) (Equiv.prodComm Dev (Option V)) := by
  ext ⟨d, o⟩ ⟨d', o'⟩
  rfl

end Cslib.Quantum.CompressedOracle
