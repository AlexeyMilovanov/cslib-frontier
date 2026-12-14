/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Foundations.Data.Code.LowDegreeExtension
import CslibFrontier.Foundations.Data.Nat.Radix.Digit

/-!
# Rowwise restriction from a binary coefficient tensor

For a tensor of integer polynomials with variables grouped by row, one binary table
suffices for all specializations over infinite fields. Interpolate on a grid of powers
and factor the Lagrange weights by row. Each row selects its grid addresses. A
distinguished row also selects an exponent and reconstructs the integer coefficient
from its signed bits [OpenAI2026HamiltonianPermanent, proof of Theorem 11.2].

## Main definitions

* `Cslib.Circuits.signedDigit` picks a binary digit in the matching sign channel.
* `Cslib.Circuits.signedBinaryTensor` stores those digits on the distinguished row.
* `Cslib.Circuits.kronecker` substitutes powers of one variable.
* `Cslib.Circuits.coefficientArray` indexes the coefficients by row addresses and exponent.

## Main results

* `Cslib.Circuits.le_signedBinaryTensor` recovers bounded integers over a commutative ring.
* `Cslib.Circuits.specialization_le_coefficientArray` needs a grid of distinct powers.
* `Cslib.Circuits.specialization_le_signedBinaryTensor` combines them over infinite fields.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
namespace Cslib.PartyTensor

variable {I : Type} {K : Type*} [Fintype I] [DecidableEq I] [CommSemiring K]
variable {V B : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- Summing auxiliary labels with rowwise weights is a tensor restriction. -/
private theorem le_of_sum_labels (t : (∀ i, V i) → K)
    (T : (∀ i, V i × B i) → K) (w : ∀ i, B i → K)
    (h : ∀ x, t x = ∑ a : ∀ i, B i, (∏ i, w i (a i)) * T (fun i => (x i, a i))) :
    ({Index := V, entry := t} : PartyTensor K I) ≤
      ({Index := fun i => V i × B i, entry := T} : PartyTensor K I) := by
  refine ⟨fun i x y => if y.1 = x then w i y.2 else 0, fun x => ?_⟩
  change t x = ∑ y : ∀ i, V i × B i, (∏ i, if (y i).1 = x i then w i (y i).2 else 0) * T y
  let e := Equiv.arrowProdEquivProdArrow I V B
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simpa [e, Equiv.arrowProdEquivProdArrow] using h x
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    apply sum_eq_zero
    intro a _
    rw [prod_eq_zero (f := fun j => if (e.symm (y, a) j).1 = x j then
      w j (e.symm (y, a) j).2 else 0) (mem_univ i) (ite_eq_right hi), zero_mul]
  · simp

variable {A : Type} [Fintype A] [DecidableEq A]

private theorem sum_one_row (i₀ : I) (a₀ : A) (w g : A → K) :
    ∑ a : I → A, (∏ i, if i = i₀ then w (a i) else if a i = a₀ then 1 else 0) * g (a i₀) =
      ∑ a, w a * g a := by
  let L (i : I) (a : A) := if i = i₀ then w a * g a else if a = a₀ then 1 else 0
  have hf (a : I → A) : (∏ i, if i = i₀ then w (a i) else if a i = a₀ then 1 else 0) *
      g (a i₀) = ∏ i, L i (a i) := by
    conv_lhs => rhs; rw [show g (a i₀) = ∏ i, (if i = i₀ then g (a i) else 1) by simp]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i = i₀ <;> simp [L, h]
  simp_rw [hf]
  rw [← Fintype.prod_sum L]
  simp [L, sum_ite_irrel]

end Cslib.PartyTensor

namespace Cslib.Circuits

open Cslib.PartyTensor

variable {I : Type} {K : Type*} [Fintype I] [DecidableEq I]
    {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- The sign and bit position determine a zero-one entry of the integer's binary expansion.
The Boolean sign is true for negative integers. -/
@[expose] def signedDigit (z : ℤ) (ε : Bool) (j : ℕ) : Bool :=
  (ε == decide (z < 0)) && z.natAbs.testBit j

private theorem signedDigit_reconstruct [CommRing K] (z : ℤ) {B : ℕ} (h : z.natAbs < 2 ^ (B + 1)) :
    ∑ s : Bool × Fin (B + 1), (if s.1 then -1 else (1 : K)) * 2 ^ (s.2 : ℕ) *
      (if signedDigit z s.1 s.2 then 1 else 0) = z := by
  have hn : (∑ j : Fin (B + 1), if z.natAbs.testBit j then (2 : K) ^ (j : ℕ) else 0) =
      z.natAbs := by
    simpa [Bool.toNat, mul_ite] using
      congrArg (Nat.cast : ℕ → K) (Nat.sum_two_pow_mul_testBit h)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases hz : z < 0
  · have hneg (a : Fin (B + 1)) :
        (if z.natAbs.testBit a then -(2 : K) ^ (a : ℕ) else 0) =
          -(if z.natAbs.testBit a then (2 : K) ^ (a : ℕ) else 0) := by split <;> simp
    simp [signedDigit, hz, mul_ite, hneg, hn, abs_of_neg hz]
  · simp [signedDigit, hz, mul_ite, hn, abs_of_nonneg (le_of_not_gt hz)]

/-- The universal binary array encoding integral entries by sign and bit on one row. -/
@[expose] def signedBinaryTensor [Zero K] [One K] (i₀ : I) (t : (∀ i, V i) → ℤ) (B : ℕ) :
    PartyTensor K I where
  Index i := V i × (Bool × Fin (B + 1))
  entry x :=
    let (sign, bit) := (x i₀).2
    if signedDigit (t (fun i => (x i).1)) sign bit then 1 else 0

/-- An integral tensor restricts from its binary array over every commutative ring. -/
theorem le_signedBinaryTensor [CommRing K] (i₀ : I) (t : (∀ i, V i) → ℤ) (B : ℕ)
    (ht : ∀ x, (t x).natAbs < 2 ^ (B + 1)) :
    ({Index := V, entry := fun x => (t x : K)} : PartyTensor K I) ≤ signedBinaryTensor i₀ t B := by
  let w := fun s : Bool × Fin (B + 1) => (if s.1 then -1 else (1 : K)) * 2 ^ (s.2 : ℕ)
  let zeroTag : Bool × Fin (B + 1) := (false, 0)
  apply le_of_sum_labels (w := fun i s => if i = i₀ then w s else if s = zeroTag then 1 else 0)
  intro x
  change (t x : K) = ∑ a : I → Bool × Fin (B + 1), _ *
    (if signedDigit (t x) (a i₀).1 (a i₀).2 then 1 else 0)
  rw [sum_one_row i₀ zeroTag w (fun s => if signedDigit (t x) s.1 s.2 then 1 else 0)]
  exact (signedDigit_reconstruct (t x) (ht x)).symm

variable {d q D S : ℕ} {R : Fin d → Type} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

/-- Substitute `X ^ a j` for each variable `j`, obtaining a univariate polynomial. -/
@[expose] noncomputable def kronecker {σ R : Type*} [CommSemiring R] (a : σ → ℕ)
    (P : MvPolynomial σ R) : Polynomial R :=
  MvPolynomial.aeval (fun j => (Polynomial.X : Polynomial R) ^ a j) P

private def addresses {A : Type} :
    (Fin d → Fin q → A) ≃ (Fin (d * q) → A) :=
  (Equiv.curry (Fin d) (Fin q) A).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

private theorem addresses_apply {A : Type} (a : Fin d → Fin q → A) (i : Fin d) (j : Fin q) :
    addresses a (finProdFinEquiv (i, j)) = a i j := by
  simp [addresses]

/-- The integer coefficient array. Each row carries its original letter, `q` addresses,
and an exponent label. Only the exponent at the distinguished row is read. -/
@[expose] noncomputable def coefficientArray (i₀ : Fin d)
    (P : (∀ i, R i) → MvPolynomial (Fin (d * q)) ℤ) (D S : ℕ)
    (v : ∀ i, R i × ((Fin q → Fin (D + 1)) × Fin (S + 1))) : ℤ :=
  let (_, power) := (v i₀).2
  (kronecker (fun j =>
    let (row, slot) := finProdFinEquiv.symm j
    let (address, _) := (v row).2
    (address slot).val) (P fun i => (v i).1)).coeff power

private theorem exists_injective_powers [Field K] [Infinite K] (D : ℕ) :
    ∃ u : K, Function.Injective (fun a : Fin (D + 1) => u ^ (a : ℕ)) := by
  have h : ∀ᶠ u : K in Filter.cofinite, ∀ a b : Fin (D + 1), a ≠ b → u ^ (a : ℕ) ≠ u ^ (b : ℕ) := by
    simp only [Filter.eventually_all]
    intro a b hab
    have hp : (Polynomial.X : Polynomial K) ^ (a : ℕ) - Polynomial.X ^ (b : ℕ) ≠ 0 := by
      intro he
      have hdeg := congrArg Polynomial.natDegree (sub_eq_zero.mp he)
      exact hab (Fin.ext (by simpa using hdeg))
    filter_upwards [Polynomial.eventually_cofinite_not_isRoot hp] with u hu
    intro he
    exact hu (by simp [Polynomial.IsRoot, he])
  obtain ⟨u, hu⟩ := h.exists
  exact ⟨u, fun a b hab => by_contra fun hn => hu a b hn hab⟩

/-- Grid interpolation as a rowwise tensor restriction. Every specialization of the
integral polynomial entries restricts from a single coefficient array. -/
theorem specialization_le_coefficientArray [Field K] (i₀ : Fin d)
    (u : K) (hu : Function.Injective fun a : Fin (D + 1) => u ^ (a : ℕ))
    (P : (∀ i, R i) → MvPolynomial (Fin (d * q)) ℤ)
    (hD : ∀ x j, (P x).degreeOf j ≤ D)
    (hS : ∀ x (a : Fin (d * q) → Fin (D + 1)),
      (kronecker (fun j => (a j : ℕ)) (P x)).natDegree ≤ S)
    (ξ : Fin (d * q) → K) :
    ({Index := R, entry := fun x => MvPolynomial.eval ξ ((P x).map (Int.castRingHom K))} :
      PartyTensor K (Fin d)) ≤
        {Index := fun i => R i × ((Fin q → Fin (D + 1)) × Fin (S + 1)),
         entry := fun v => (coefficientArray i₀ P D S v : K)} := by
  let w : Fin (D + 1) ↪ K := ⟨fun a => u ^ (a : ℕ), hu⟩
  let lag (a : Fin (D + 1)) (t : K) := (Lagrange.basis univ w a).eval t
  let L (i : Fin d) (a : Fin q → Fin (D + 1)) : K :=
    ∏ j, lag (a j) (ξ (finProdFinEquiv (i, j)))
  let E (i : Fin d) (s : Fin (S + 1)) : K :=
    if i = i₀ then u ^ (s : ℕ) else if s = 0 then 1 else 0
  apply le_of_sum_labels (w := fun i a => L i a.1 * E i a.2)
  intro x
  let c (a : Fin d → Fin q → Fin (D + 1)) (s : Fin (S + 1)) : K :=
    ((kronecker (fun j => (addresses a j).val) (P x)).coeff s : K)
  have hL (a : Fin d → Fin q → Fin (D + 1)) :
      (∏ i, L i (a i)) = ∏ j, lag (addresses a j) (ξ j) := by
    rw [← finProdFinEquiv.prod_comp (fun j => lag (addresses a j) (ξ j)), Fintype.prod_prod_type]
    simp only [addresses_apply, L]
  let e := Equiv.arrowProdEquivProdArrow (Fin d)
    (fun _ => Fin q → Fin (D + 1)) (fun _ => Fin (S + 1))
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  change _ = ∑ a : Fin d → Fin q → Fin (D + 1), ∑ s : Fin d → Fin (S + 1),
    (∏ i, L i (a i) * E i (s i)) * c a (s i₀)
  have hE (a) : (∑ s : Fin d → Fin (S + 1), (∏ i, E i (s i)) * c a (s i₀)) =
      ∑ s : Fin (S + 1), u ^ (s : ℕ) * c a s :=
    sum_one_row i₀ (0 : Fin (S + 1)) (fun s => u ^ (s : ℕ)) (c a)
  have hp := Code.eval_map_eq_lowDegreeExtension_powers u hu (hD x) (hS x) ξ
  rw [Code.lowDegreeExtension, ← addresses.sum_comp] at hp
  refine hp.trans (sum_congr rfl fun a _ => ?_)
  rw [mul_comm _ (∏ j, _), ← hL]
  simp_rw [prod_mul_distrib, mul_assoc]
  rw [← Finset.mul_sum, hE]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun s => u ^ s * ((kronecker
    (fun j => (addresses a j).val) (P x)).coeff s : K))]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- One field-independent binary table realizes every specialization by restriction over
each infinite field, using the prescribed degree, exponent, and signed bit bounds. -/
theorem specialization_le_signedBinaryTensor [Field K] [Infinite K] (i₀ : Fin d)
    (P : (∀ i, R i) → MvPolynomial (Fin (d * q)) ℤ)
    (hD : ∀ x j, (P x).degreeOf j ≤ D)
    (hS : ∀ x (a : Fin (d * q) → Fin (D + 1)),
      (kronecker (fun j => (a j : ℕ)) (P x)).natDegree ≤ S)
    (B : ℕ) (hB : ∀ v, (coefficientArray i₀ P D S v).natAbs < 2 ^ (B + 1))
    (ξ : Fin (d * q) → K) :
    ({Index := R, entry := fun x => MvPolynomial.eval ξ ((P x).map (Int.castRingHom K))} :
      PartyTensor K (Fin d)) ≤ signedBinaryTensor i₀ (coefficientArray i₀ P D S) B := by
  obtain ⟨u, hu⟩ := exists_injective_powers (K := K) D
  exact (specialization_le_coefficientArray i₀ u hu P hD hS ξ).trans
    (le_signedBinaryTensor _ _ _ hB)

omit [Fintype I] [DecidableEq I] in
/-- The entries of the signed bit table are zero or one. -/
theorem signedBinaryTensor_binary [Zero K] [One K] (i₀ : I) (t : (∀ i, V i) → ℤ) (B : ℕ)
    (x : ∀ i, (signedBinaryTensor (K := K) i₀ t B).Index i) :
    (signedBinaryTensor i₀ t B).entry x = (0 : K) ∨
      (signedBinaryTensor i₀ t B).entry x = (1 : K) := by
  simp only [signedBinaryTensor]
  split <;> simp

end Cslib.Circuits
