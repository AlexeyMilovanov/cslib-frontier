/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.TableRegister

/-!
# Uniform table vectors and their slices

`allPlus` appends a uniform superposition of tables to a device vector. The product
operator lemmas let us reason about one address at a time.
-/

public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix Finset Function TableRegister

open scoped Kronecker

variable {X : Type*} {V : X → Type*} {D : Type*}

section Plus

variable [∀ x, Fintype (V x)]

variable (V) in
/-- The **uniform unit vector** `|+⟩ = |V x|^{-1/2} ∑ v, |v⟩` on the register `x`. -/
@[expose]
noncomputable def plus (x : X) : EuclideanSpace ℂ (V x) :=
  WithLp.toLp 2 fun _ => (((√(Fintype.card (V x) : ℝ))⁻¹ : ℝ) : ℂ)

@[simp] theorem plus_apply (x : X) (v : V x) :
    (plus V x).ofLp v = (((√(Fintype.card (V x) : ℝ))⁻¹ : ℝ) : ℂ) :=
  rfl

variable [∀ x, Nonempty (V x)]

private theorem card_pos (x : X) : (0 : ℝ) < Fintype.card (V x) := by
  exact_mod_cast Fintype.card_pos

end Plus

section AllPlus

variable [Fintype X] [∀ x, Fintype (V x)]

/-- The **purified state** `ψ ⊗ |+⟩^X`, with amplitude `ψ d · ∏ x, ⟨T x|+⟩` at `(d, T)`. -/
@[expose]
noncomputable def allPlus (ψ : EuclideanSpace ℂ D) : EuclideanSpace ℂ (D × Table V) :=
  WithLp.toLp 2 fun p => ψ.ofLp p.1 * ∏ x, (plus V x).ofLp (p.2 x)

theorem allPlus_apply (ψ : EuclideanSpace ℂ D) (d : D) (T : Table V) :
    (allPlus ψ).ofLp (d, T) = ψ.ofLp d * ∏ x, (plus V x).ofLp (T x) :=
  rfl

variable [DecidableEq X] [∀ x, Nonempty (V x)]

/-- Every amplitude of `|+⟩^X` is `|Table|^{-1/2}`. -/
theorem prod_plus_apply (T : Table V) :
    ∏ x, (plus V x).ofLp (T x) = (((√(Fintype.card (Table V) : ℝ))⁻¹ : ℝ) : ℂ) := by
  simp only [plus_apply, ← Complex.ofReal_prod, Fintype.card_pi, Nat.cast_prod,
    Finset.prod_inv_distrib]
  rw [Real.sqrt_prod _ fun x _ => (card_pos x).le]

/-- The purified state at `(d, T)`: `ψ d · |Table|^{-1/2}`, the same for every table. -/
theorem allPlus_apply' (ψ : EuclideanSpace ℂ D) (d : D) (T : Table V) :
    (allPlus ψ).ofLp (d, T) = ψ.ofLp d * (((√(Fintype.card (Table V) : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [allPlus_apply, prod_plus_apply]

theorem slice_allPlus (ψ : EuclideanSpace ℂ D) (T : Table V) :
    slice (allPlus ψ) T = (((√(Fintype.card (Table V) : ℝ))⁻¹ : ℝ) : ℂ) • ψ := by
  ext d
  rw [slice_apply, allPlus_apply', PiLp.smul_apply, smul_eq_mul, mul_comm]

end AllPlus

end Cslib.Quantum.PurifiedOracle

namespace Cslib.Quantum.PurifiedOracle

open Matrix Finset Function TableRegister

open scoped Kronecker

section ProdOp

variable {X : Type*} [Fintype X] {V : X → Type*}

/-- The **product operator** `⊗_x M x` on the tables: its entry at `(T, T')` is
`∏ x, M x (T x) (T' x)`. -/
@[expose]
def prodOp (M : (x : X) → Matrix (V x) (V x) ℂ) : Matrix (Table V) (Table V) ℂ :=
  Matrix.of fun T T' => ∏ x, M x (T x) (T' x)

theorem prodOp_apply (M : (x : X) → Matrix (V x) (V x) ℂ) (T T' : Table V) :
    prodOp M T T' = ∏ x, M x (T x) (T' x) :=
  rfl

theorem conjTranspose_prodOp (M : (x : X) → Matrix (V x) (V x) ℂ) :
    (prodOp M)ᴴ = prodOp fun x => (M x)ᴴ := by
  ext T T'
  simp only [conjTranspose_apply, prodOp_apply, star_prod]

variable [DecidableEq X] [∀ x, Fintype (V x)]

theorem prodOp_mul (M N : (x : X) → Matrix (V x) (V x) ℂ) :
    prodOp M * prodOp N = prodOp fun x => M x * N x := by
  ext T T'
  simp only [Matrix.mul_apply, prodOp_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

variable [∀ x, DecidableEq (V x)]

omit [DecidableEq X] [∀ x, Fintype (V x)] in
@[simp] theorem prodOp_one : prodOp (fun x => (1 : Matrix (V x) (V x) ℂ)) = 1 := by
  ext T T'
  rw [prodOp_apply, Matrix.one_apply]
  by_cases h : T = T'
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (Matrix.one_apply_ne hx)

omit [∀ x, Fintype (V x)] in
/-- An operator on one register is the product operator with the identity elsewhere. -/
theorem tableOp_eq_prodOp (x : X) (M : Matrix (V x) (V x) ℂ) :
    tableOp x M = prodOp (update (fun y => (1 : Matrix (V y) (V y) ℂ)) x M) := by
  ext T T'
  rw [tableOp_apply, prodOp_apply, Fintype.prod_eq_mul_prod_compl x, update_self]
  by_cases h : update T x (T' x) = T'
  · rw [ite_eq_left h, Finset.prod_eq_one, mul_one]
    intro y hy
    have hyx : y ≠ x := by simpa using hy
    rw [update_of_ne hyx, ← congrFun h y, update_of_ne hyx, Matrix.one_apply_eq]
  · rw [ite_eq_right h]
    obtain ⟨y, hyx, hy⟩ : ∃ y, y ≠ x ∧ T y ≠ T' y := by
      by_contra hc
      refine h (funext fun y => ?_)
      by_cases hyx : y = x
      · subst hyx
        rw [update_self]
      · rw [update_of_ne hyx]
        by_contra hy
        exact hc ⟨y, hyx, hy⟩
    rw [Finset.prod_eq_zero (i := y) (by simpa using hyx), mul_zero]
    rw [update_of_ne hyx, Matrix.one_apply_ne hy]

end ProdOp

end Cslib.Quantum.PurifiedOracle
