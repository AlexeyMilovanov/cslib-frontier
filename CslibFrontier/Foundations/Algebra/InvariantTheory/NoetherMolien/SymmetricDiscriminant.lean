/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-!
# Symmetric Polynomials, Weighted Degree, and the Universal Hankel Discriminant

Develops all-`CommRing` foundations for symmetric polynomials and discriminants directly on top
of Mathlib's `MvPolynomial.esymmAlgEquiv`, `MvPolynomial.symmetricSubalgebra`, and
`MvPolynomial.psum`, without importing `Real` or `Complex`.

## Main results

- `Cslib.Algebra.InvariantTheory.isHomogeneous_iff_isWeightedHomogeneous_equiv`: exact
  conservation of degree under the fundamental theorem of symmetric polynomials (`esymmAlgEquiv`
  maps weight-`d` weighted-homogeneous polynomials for `esymmWeight n` bijectively to degree-`d`
  homogeneous symmetric polynomials).
- `Cslib.Algebra.InvariantTheory.discriminantPoly_eq_det_powerSum`: universal Hankel determinant
  formula `∏_{i < j} (X i - X j)^2 = det [p_{a + b}]` over every commutative ring `R` (including
  `ℤ`, `ZMod 2`, `ZMod 4`, and `n = 0`).
- `Cslib.Algebra.InvariantTheory.discriminantPoly_mem_symSubalgebra_and_unique_elemSym`:
  membership of `discriminantPoly R n` in `MvPolynomial.symmetricSubalgebra (Fin n) R` together
  with its unique weighted-homogeneous representation of weight `n * (n - 1)` in elementary
  symmetric polynomials.

## Implementation notes

`vandermondePoly` and its permutation/homogeneity laws (`rename_vandermondePoly`,
`vandermondePoly_isHomogeneous`) are exported so that both the Hankel discriminant here and the
alternating-invariant decomposition in
`CslibFrontier/Foundations/Algebra/InvariantTheory/NoetherMolien/ClassicalReps.lean` share the
same underlying Vandermonde polynomial `∏_{i < j} (X j - X i)`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.InvariantTheory

open scoped BigOperators

universe u

section WeightedDegree

variable {R : Type u} [CommRing R]

/-- Standard weight assignment `i ↦ i + 1` corresponding to `MvPolynomial.esymm (Fin n) R (i + 1)`.
-/
@[expose] def esymmWeight (n : ℕ) (i : Fin n) : ℕ := i.val + 1

private theorem esymm_isHomogeneous (n : ℕ) (k : ℕ) :
    (MvPolynomial.esymm (Fin n) R k).IsHomogeneous k := by
  simp only [MvPolynomial.esymm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht => ?_
  have htcard : t.card = k := (Finset.mem_powersetCard.mp ht).right
  have hk : k = ∑ _i ∈ t, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, htcard]
  rw [hk]
  exact MvPolynomial.IsHomogeneous.prod t _ (fun _ => 1) fun i _ =>
    MvPolynomial.isHomogeneous_X R i

private theorem isHomogeneous_esymmAlgEquiv_of_isWeightedHomogeneous {n w : ℕ}
    {P : MvPolynomial (Fin n) R}
    (hP : MvPolynomial.IsWeightedHomogeneous (esymmWeight n) P w) :
    (MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n) P).val.IsHomogeneous w := by
  let e := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  -- Expand `P` into monomials and push `e` inside the finite sum.
  rw [P.as_sum]
  have hmap : (e (∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d))).val =
      ∑ d ∈ P.support, (e (MvPolynomial.monomial d (P.coeff d))).val := by
    rw [map_sum]
    exact map_sum (MvPolynomial.symmetricSubalgebra (Fin n) R).val _ _
  rw [hmap]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  -- Each monomial of weight `w` maps to a homogeneous product of elementary symmetric polynomials.
  have hw : Finsupp.weight (esymmWeight n) d = w :=
    hP (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod, Subalgebra.coe_mul]
  have hprod_val : (∏ x ∈ d.support, e (MvPolynomial.X x ^ d x)).val =
      ∏ x ∈ d.support, (e (MvPolynomial.X x ^ d x)).val :=
    map_prod (MvPolynomial.symmetricSubalgebra (Fin n) R).val _ _
  rw [hprod_val]
  have hC : (e (MvPolynomial.C (P.coeff d))).val = MvPolynomial.C (P.coeff d) := by
    change (e (algebraMap R (MvPolynomial (Fin n) R) (P.coeff d))).val = _
    rw [AlgEquiv.commutes]
    rfl
  rw [hC]
  have hprod : (∏ x ∈ d.support, (e (MvPolynomial.X x ^ d x)).val).IsHomogeneous w := by
    have hsumw : ∑ x ∈ d.support, d x * (x.val + 1) = w := by
      simpa only [Finsupp.weight_apply, Finsupp.sum, esymmWeight, smul_eq_mul] using hw
    rw [← hsumw]
    refine MvPolynomial.IsHomogeneous.prod d.support _ (fun x => d x * (x.val + 1)) fun x _ => ?_
    have heX : (e (MvPolynomial.X x)).val = MvPolynomial.esymm (Fin n) R (x.val + 1) := by
      change (MvPolynomial.esymmAlgHom (Fin n) R n (MvPolynomial.X x)).val = _
      simp only [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_X]
    rw [map_pow, SubmonoidClass.coe_pow, heX]
    simpa only [mul_comm] using (esymm_isHomogeneous (R := R) n (x.val + 1)).pow (d x)
  exact hprod.C_mul (P.coeff d)

/-- A symmetric polynomial is homogeneous of degree `d` iff its representation in elementary
symmetric polynomials is weighted-homogeneous of weight `d` under `esymmWeight n`. -/
theorem isHomogeneous_iff_isWeightedHomogeneous_equiv {n d : ℕ}
    (f : MvPolynomial.symmetricSubalgebra (Fin n) R) :
    f.val.IsHomogeneous d ↔
      MvPolynomial.IsWeightedHomogeneous (esymmWeight n)
        ((MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm f) d := by
  let e := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  constructor
  · intro hf
    set P := e.symm f with hPdef
    -- Decompose `P` by `esymmWeight` and map each weighted component to a homogeneous summand.
    have hPsum : P = ∑ w ∈ P.support.image (Finsupp.weight (esymmWeight n)),
        MvPolynomial.weightedHomogeneousComponent (esymmWeight n) w P :=
      (MvPolynomial.sum_weightedHomogeneousComponent (esymmWeight n) P).symm.trans <|
        finsum_eq_sum_of_support_subset _ (s := P.support.image (Finsupp.weight (esymmWeight n)))
          fun w hw => by
            by_contra hnot
            exact hw (MvPolynomial.weightedHomogeneousComponent_eq_zero_of_notMem _ P w hnot)
    have hfval : f.val =
        ∑ w ∈ P.support.image (Finsupp.weight (esymmWeight n)),
          (e (MvPolynomial.weightedHomogeneousComponent (esymmWeight n) w P)).val := by
      have h1 : f = e P := by simp only [hPdef, AlgEquiv.apply_symm_apply]
      conv_lhs => rw [h1, hPsum, map_sum]
      exact map_sum (MvPolynomial.symmetricSubalgebra (Fin n) R).val _ _
    -- Match the degree-`d` homogeneous component of `f` with the weight-`d` component of `P`.
    have hcomp : MvPolynomial.homogeneousComponent d f.val =
        (e (MvPolynomial.weightedHomogeneousComponent (esymmWeight n) d P)).val := by
      by_cases hd : d ∈ P.support.image (Finsupp.weight (esymmWeight n))
      · rw [hfval, map_sum, Finset.sum_eq_single d]
        · exact MvPolynomial.homogeneousComponent_eq_self
            (isHomogeneous_esymmAlgEquiv_of_isWeightedHomogeneous
              (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d P))
        · intro w _ hne
          rw [MvPolynomial.homogeneousComponent_of_mem
            (isHomogeneous_esymmAlgEquiv_of_isWeightedHomogeneous
              (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous w P))]
          exact ite_eq_right hne.symm
        · intro hnot
          exact absurd hd hnot
      · have hzero : MvPolynomial.weightedHomogeneousComponent (esymmWeight n) d P = 0 :=
          MvPolynomial.weightedHomogeneousComponent_eq_zero_of_notMem _ P d hd
        rw [hzero, map_zero, ZeroMemClass.coe_zero, hfval, map_sum]
        refine Finset.sum_eq_zero fun w hw => ?_
        have hne : w ≠ d := fun h => hd (h ▸ hw)
        rw [MvPolynomial.homogeneousComponent_of_mem
          (isHomogeneous_esymmAlgEquiv_of_isWeightedHomogeneous
            (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous w P))]
        exact ite_eq_right hne.symm
    -- Injectivity of `e` forces `P` to equal its weight-`d` component.
    have hfeq : f.val =
        (e (MvPolynomial.weightedHomogeneousComponent (esymmWeight n) d P)).val := by
      rw [← MvPolynomial.homogeneousComponent_eq_self hf, hcomp]
    have hPeq : P = MvPolynomial.weightedHomogeneousComponent (esymmWeight n) d P := by
      apply e.injective
      apply Subtype.ext
      have h1 : (e P).val = f.val := by
        simp only [hPdef, AlgEquiv.apply_symm_apply]
      rw [h1, hfeq]
    rw [hPeq]
    exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d P
  · intro hP
    have h1 : (e (e.symm f)).val = f.val := by
      simp only [AlgEquiv.apply_symm_apply]
    rw [← h1]
    exact isHomogeneous_esymmAlgEquiv_of_isWeightedHomogeneous hP

end WeightedDegree

section Discriminant

variable (R : Type u) [CommRing R]

/-- The Vandermonde alternating polynomial `∏_{i < j} (X j - X i)` in `n` variables over `R`. -/
@[expose] noncomputable def vandermondePoly (n : ℕ) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
    (MvPolynomial.X j - MvPolynomial.X i)

/-- The universal polynomial discriminant `∏_{i < j} (X i - X j)^2` in `n` variables over `R`. -/
@[expose] noncomputable def discriminantPoly (n : ℕ) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
    (MvPolynomial.X i - MvPolynomial.X j) ^ 2

private theorem vandermondePoly_eq_det_vandermonde (n : ℕ) :
    vandermondePoly R n =
      (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) R))).det := by
  rw [Matrix.det_vandermonde, vandermondePoly]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Finset.prod_congr ?_ fun j _ => rfl
  ext j
  simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem discriminantPoly_eq_vandermondePoly_sq (n : ℕ) :
    discriminantPoly R n = vandermondePoly R n ^ 2 := by
  rw [discriminantPoly, vandermondePoly, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

/-- Universal Hankel determinant formula: `discriminantPoly R n = det [psum (a + b)]`
over every commutative ring `R`. -/
theorem discriminantPoly_eq_det_powerSum (n : ℕ) :
    discriminantPoly R n =
      (Matrix.of fun a b : Fin n => MvPolynomial.psum (Fin n) R (a.val + b.val)).det := by
  let V := Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) R))
  have hmul : V.transpose * V =
      Matrix.of (fun a b : Fin n => MvPolynomial.psum (Fin n) R (a.val + b.val)) := by
    ext a b
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Matrix.of_apply, MvPolynomial.psum, ← pow_add]
  rw [← hmul, Matrix.det_mul, Matrix.det_transpose, ← sq,
    ← vandermondePoly_eq_det_vandermonde, discriminantPoly_eq_vandermondePoly_sq]

/-- Permuting the indeterminates of `vandermondePoly R n` by `σ` multiplies it by `sign σ`. -/
theorem rename_vandermondePoly {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (vandermondePoly R n) =
      (Equiv.Perm.sign σ : ℤ) • vandermondePoly R n := by
  rw [vandermondePoly_eq_det_vandermonde]
  change (MvPolynomial.rename σ).toRingHom _ = _
  rw [RingHom.map_det]
  change ((Matrix.vandermonde (fun i : Fin n =>
      (MvPolynomial.X i : MvPolynomial (Fin n) R))).map (MvPolynomial.rename σ).toRingHom).det = _
  have hsub : (Matrix.vandermonde (fun i : Fin n =>
        (MvPolynomial.X i : MvPolynomial (Fin n) R))).map (MvPolynomial.rename σ).toRingHom =
      (Matrix.vandermonde (fun i : Fin n =>
        (MvPolynomial.X i : MvPolynomial (Fin n) R))).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde_apply]
  rw [hsub, Matrix.det_permute, zsmul_eq_mul]

private theorem discriminantPoly_mem_symSubalgebra (n : ℕ) :
    discriminantPoly R n ∈ MvPolynomial.symmetricSubalgebra (Fin n) R := by
  change (discriminantPoly R n).IsSymmetric
  intro σ
  rw [discriminantPoly_eq_vandermondePoly_sq, map_pow, rename_vandermondePoly]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp

private theorem sum_card_filter_gt_eq_choose_two (n : ℕ) :
    ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card = n.choose 2 := by
  have hcard_i : ∀ i : Fin n,
      (Finset.univ.filter (fun j : Fin n => i < j)).card = n - 1 - i.val := by
    intro i
    have heq : Finset.univ.filter (fun j : Fin n => i < j) =
        (Finset.Ioo i.val n).attach.image
          (fun k => ⟨k.val, (Finset.mem_Ioo.mp k.property).right⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      constructor
      · intro hij
        exact ⟨j.val, Finset.mem_Ioo.mpr ⟨hij, j.isLt⟩, rfl⟩
      · rintro ⟨k, hk, hkj⟩
        have hlt := (Finset.mem_Ioo.mp hk).left
        rw [← hkj]
        exact hlt
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ioo]
    omega
  simp_rw [hcard_i]
  clear hcard_i
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have hstep : ∑ i : Fin m, (m - (i.val + 1)) = ∑ i : Fin m, (m - 1 - i.val) :=
      Finset.sum_congr rfl fun i _ => by omega
    rw [hstep, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- `vandermondePoly R n` is homogeneous of degree `n.choose 2`. -/
theorem vandermondePoly_isHomogeneous (n : ℕ) :
    (vandermondePoly R n).IsHomogeneous (n.choose 2) := by
  rw [vandermondePoly, ← sum_card_filter_gt_eq_choose_two n]
  refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ => ?_
  have hc : (Finset.univ.filter (fun j : Fin n => i < j)).card =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin n => i < j), 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one]
  rw [hc]
  exact MvPolynomial.IsHomogeneous.prod _ _ (fun _ => 1) fun j _ =>
    (MvPolynomial.isHomogeneous_X R j).sub (MvPolynomial.isHomogeneous_X R i)

private theorem discriminantPoly_isHomogeneous (n : ℕ) :
    (discriminantPoly R n).IsHomogeneous (n * (n - 1)) := by
  rw [discriminantPoly_eq_vandermondePoly_sq]
  have hdeg : n.choose 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    rcases Nat.even_mul_pred_self n with ⟨t, ht⟩
    omega
  rw [← hdeg]
  exact (vandermondePoly_isHomogeneous R n).pow 2

/-- The discriminant belongs to `MvPolynomial.symmetricSubalgebra (Fin n) R` and has a unique
representation as a weighted-homogeneous polynomial of weight `n * (n - 1)` in the elementary
symmetric polynomials. -/
theorem discriminantPoly_mem_symSubalgebra_and_unique_elemSym (n : ℕ) :
    discriminantPoly R n ∈ MvPolynomial.symmetricSubalgebra (Fin n) R ∧
      ∃! P : MvPolynomial (Fin n) R,
        (MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n) P).val = discriminantPoly R n ∧
          MvPolynomial.IsWeightedHomogeneous (esymmWeight n) P (n * (n - 1)) := by
  let e := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  have hmem := discriminantPoly_mem_symSubalgebra R n
  refine ⟨hmem, e.symm ⟨discriminantPoly R n, hmem⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [e, AlgEquiv.apply_symm_apply]
  · exact (isHomogeneous_iff_isWeightedHomogeneous_equiv ⟨discriminantPoly R n, hmem⟩).mp
      (discriminantPoly_isHomogeneous R n)
  · intro Q ⟨hQval, _⟩
    apply e.injective
    apply Subtype.ext
    rw [hQval, AlgEquiv.apply_symm_apply]

end Discriminant

end Cslib.Algebra.InvariantTheory
