/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Data.Int.Interval

/-!
# Ambient Laurent polynomial rows for Cartier transitions

The coefficient extractor in the ambient variables acts on the additive monoid algebra of
integer exponent vectors. Multiplying a test monomial by the powered product of the curve
equations, extracting and shifting gives the polynomial of one transition row. Its support
stays inside the finite test box of Section 18.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18,
  finite family of test differentials][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CartierRow

open AddMonoidAlgebra
open scoped Pointwise

variable {k ι : Type*} [Field k] (p u : ℕ) [ExpChar k p] [PerfectRing k p]

/-- The exponent read at an output index `m` by ambient Cartier extraction. -/
@[expose] def readExponent (q : ℕ) (m : ι → ℤ) : ι → ℤ := fun i => q * (m i + 1) - 1

/-- Distinct outputs of a positive-power Cartier extractor read distinct ambient indices. -/
theorem readExponent_injective {q : ℕ} (hq : 0 < q) :
    Function.Injective (readExponent q (ι := ι)) := by
  intro x y h
  funext i
  have he := congrFun h i
  simp only [readExponent] at he
  have : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  exact add_right_cancel (mul_left_cancel₀ this (sub_left_inj.mp he))

/-- The ambient operator `Λ_q` selects exponents congruent to `q - 1` in all coordinates
and applies inverse Frobenius to the surviving coefficients. -/
noncomputable def extract (V : AddMonoidAlgebra k (ι → ℤ)) : AddMonoidAlgebra k (ι → ℤ) :=
  ofCoeff <| Finsupp.mapRange (iterateFrobeniusEquiv k p u).symm (map_zero _) <|
    Finsupp.comapDomain (readExponent (p ^ u)) V.coeff
      (readExponent_injective (pow_pos (expChar_pos k p) u)).injOn

/-- A coordinate of the ambient Cartier transform. -/
@[simp] theorem coeff_extract (V : AddMonoidAlgebra k (ι → ℤ)) (m : ι → ℤ) :
    (extract p u V).coeff m =
      (iterateFrobeniusEquiv k p u).symm (V.coeff (readExponent (p ^ u) m)) := by rfl

private theorem extract_add (F G : AddMonoidAlgebra k (ι → ℤ)) :
    extract p u (F + G) = extract p u F + extract p u G := by ext m; simp

/-- The ambient extractor pulls a Frobenius power out of a product. -/
theorem extract_pow_mul (D F : AddMonoidAlgebra k (ι → ℤ)) :
    extract p u (D ^ p ^ u * F) = D * extract p u F := by
  have : ExpChar (AddMonoidAlgebra k (ι → ℤ)) p :=
    expChar_of_injective_ringHom (algebraMap k _).injective p
  induction D using AddMonoidAlgebra.induction_linear with
  | zero =>
    have hp := pow_pos (expChar_pos k p) u
    ext m
    simp [zero_pow hp.ne']
  | add A B hA hB =>
    rw [add_pow_expChar_pow, add_mul, extract_add, hA, hB, add_mul]
  | single m b =>
    ext n
    rw [single_pow, coeff_extract, coeff_single_mul_apply, coeff_single_mul_apply, map_mul,
      ← iterateFrobeniusEquiv_def, RingEquiv.symm_apply_apply, coeff_extract]
    congr 3
    funext i
    simp [readExponent, sub_eq_neg_add, nsmul_eq_mul]
    ring

/-- Iterating the ambient coefficient rule reads exactly the exponents for the
composite Frobenius power. -/
theorem extract_succ (F : AddMonoidAlgebra k (ι → ℤ)) :
    extract p (u + 1) F = extract p u (extract p 1 F) := by
  ext n
  simp only [coeff_extract, iterateFrobeniusEquiv_symm_add_apply]
  apply congrArg (iterateFrobeniusEquiv k p u).symm
  apply congrArg (iterateFrobeniusEquiv k p 1).symm
  apply congrArg F.coeff
  funext i
  simp only [readExponent, sub_add_cancel, pow_succ, pow_zero, Nat.cast_mul, Nat.cast_one]
  ring

/-- The transition row for test monomial `b Z^f`, multiplier `a Z^μ`, and product of
curve equations `G`. -/
@[expose] noncomputable def row (a b : k) (μ f : ι → ℤ) (G : AddMonoidAlgebra k (ι → ℤ)) :
    AddMonoidAlgebra k (ι → ℤ) :=
  single μ a * extract p u (single f b * G ^ (p ^ u - 1))

/-- A row entry is obtained from one coefficient of the shifted power of the equations. -/
theorem coeff_row (a b : k) (μ f n : ι → ℤ) (G : AddMonoidAlgebra k (ι → ℤ)) :
    (row p u a b μ f G).coeff n = a * (iterateFrobeniusEquiv k p u).symm
      ((single f b * G ^ (p ^ u - 1)).coeff (readExponent (p ^ u) (n - μ))) := by
  rw [row, coeff_single_mul_apply, coeff_extract, sub_eq_neg_add]

/-- An upper and lower bound on each coordinate in the support of a polynomial power. -/
theorem support_pow_bounds {k : Type*} [CommSemiring k]
    (G : AddMonoidAlgebra k (ι → ℤ)) (S n : ℕ)
    (hG : ∀ m ∈ G.coeff.support, ∀ i, 0 ≤ m i ∧ m i ≤ S) :
    ∀ m ∈ (G ^ n).coeff.support, ∀ i, 0 ≤ m i ∧ m i ≤ n * S := by
  classical
  induction n with
  | zero =>
    intro m hm i
    have : m = 0 := by
      by_contra h
      simp [AddMonoidAlgebra.one_def, coeff_single, Ne.symm h] at hm
    simp [this]
  | succ n ih =>
    intro m hm i
    rw [pow_succ] at hm
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset _ _ hm)
    obtain ⟨hx₀, hx₁⟩ := ih x hx i
    obtain ⟨hy₀, hy₁⟩ := hG y hy i
    simp only [Pi.add_apply, Nat.cast_succ, add_mul, one_mul]
    exact ⟨add_nonneg hx₀ hy₀, add_le_add hx₁ hy₁⟩

/-- The ambient test box uses the `none` coordinate for the invertible variable `t`
and the `some` coordinates for the ordinary polynomial variables. -/
@[expose] def InBox (H : ℕ) (m : Option ι → ℤ) : Prop :=
  (∀ i, m (some i) ≥ 0) ∧ -(H : ℤ) ≤ m none ∧ ∀ i, m i ≤ H

/-- Translation of the equation power by a test monomial leaves its coordinate widths unchanged. -/
theorem support_shift_pow_bounds {k : Type*} [CommSemiring k]
    (b : k) (f : ι → ℤ) (G : AddMonoidAlgebra k (ι → ℤ))
    (S n : ℕ) (hG : ∀ m ∈ G.coeff.support, ∀ i, 0 ≤ m i ∧ m i ≤ S)
    {m : ι → ℤ} (hm : m ∈ (single f b * G ^ n).coeff.support) (i : ι) :
    f i ≤ m i ∧ m i ≤ f i + n * S := by
  classical
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (support_coeff_single_mul_subset _ _ _ hm)
  obtain ⟨hl, hu⟩ := support_pow_bounds G S n hG d hd i
  simp only [Pi.add_apply]
  omega

/-- The support of every actual transition row stays in the prescribed finite box.
The exponent vector of the multiplier is nonnegative and at most `L` in every coordinate. -/
theorem row_support_inBox (a b : k) (μ f : Option ι → ℤ)
    (G : AddMonoidAlgebra k (Option ι → ℤ)) (S L : ℕ)
    (hq : 2 ≤ p ^ u) (hG : ∀ m ∈ G.coeff.support, ∀ i, 0 ≤ m i ∧ m i ≤ S)
    (hμ : ∀ i, 0 ≤ μ i ∧ μ i ≤ L) (hf : InBox (4 * (L + S + 2)) f) :
    ∀ n ∈ (row p u a b μ f G).coeff.support, InBox (4 * (L + S + 2)) n := by
  intro n hn
  have hcoef := Finsupp.mem_support_iff.mp hn
  rw [coeff_row, mul_ne_zero_iff] at hcoef
  have hinner : (single f b * G ^ (p ^ u - 1)).coeff (readExponent (p ^ u) (n - μ)) ≠ 0 := by
    intro h
    exact hcoef.2 (by rw [h, map_zero])
  have h := support_shift_pow_bounds b f G S (p ^ u - 1) hG (Finsupp.mem_support_iff.mpr hinner)
  let q : ℤ := p ^ u
  have hq' : 2 ≤ q := by dsimp [q]; exact_mod_cast hq
  have he (i) : 0 ≤ -f i + (q * (n i - μ i + 1) - 1) ∧
      -f i + (q * (n i - μ i + 1) - 1) ≤ (q - 1) * S := by
    have hi := h i
    simp only [readExponent, Pi.sub_apply, Nat.cast_sub (by omega : 1 ≤ p ^ u),
      Nat.cast_one, Nat.cast_pow] at hi
    dsimp [q]
    omega
  obtain ⟨hf₁, hf₂, hf₃⟩ := hf
  let H : ℤ := 4 * ((L : ℤ) + S + 2)
  have hupper (i) : f i ≤ H := by exact_mod_cast hf₃ i
  have hlower : -H ≤ f none := by exact_mod_cast hf₂
  have hS : (0 : ℤ) ≤ S := by positivity
  have hL : (0 : ℤ) ≤ L := by positivity
  have hH : 2 * ((L : ℤ) + S + 1) ≤ H := by dsimp [H]; linarith
  have hresult (i) : n i ≤ H := by
    by_contra! hn
    have hdiff : H + 1 - μ i + 1 ≤ n i - μ i + 1 := by omega
    have h₁ := mul_le_mul_of_nonneg_left hdiff (by omega : 0 ≤ q)
    have h₂ := mul_nonneg (show 0 ≤ q - 2 by omega)
      (show 0 ≤ H - μ i - S by have := hμ i; omega)
    have := (he i).2
    have := (hμ i).2
    have := hupper i
    nlinarith
  refine ⟨fun i => ?_, ?_, fun i => by exact_mod_cast hresult i⟩
  · by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q by omega)
      (show n (some i) - μ (some i) + 1 ≤ 0 by have := hμ (some i); omega)
    have := (he (some i)).1
    have := hf₁ i
    omega
  · suffices -H ≤ n none by exact_mod_cast this
    by_contra! hn
    have := mul_le_mul_of_nonpos_right (show 1 ≤ q by omega)
      (show n none - μ none + 1 ≤ 0 by have := hμ none; omega)
    have := (he none).1
    have := (hμ none).1
    nlinarith

/-- The explicit finite box indexing the ambient monomials. -/
def testBox [Fintype ι] [DecidableEq ι] (H : ℕ) : Finset (Option ι → ℤ) :=
  Fintype.piFinset fun
    | none => Finset.Icc (-(H : ℤ)) H
    | some _ => Finset.Icc 0 H

@[simp] theorem mem_testBox [Fintype ι] [DecidableEq ι] {H : ℕ} {m : Option ι → ℤ} :
    m ∈ testBox H ↔ InBox H m := by
  simp only [testBox, Fintype.mem_piFinset, InBox]
  constructor
  · intro h
    refine ⟨fun i => (Finset.mem_Icc.mp (h (some i))).1, (Finset.mem_Icc.mp (h none)).1, ?_⟩
    rintro (_ | i)
    · exact (Finset.mem_Icc.mp (h none)).2
    · exact (Finset.mem_Icc.mp (h (some i))).2
  · rintro ⟨hx, ht, hu⟩ (_ | i)
    · exact Finset.mem_Icc.mpr ⟨ht, hu _⟩
    · exact Finset.mem_Icc.mpr ⟨hx i, hu _⟩

/-- There are `(2H + 1)(H + 1)^h` test monomials in `h` ordinary variables. -/
theorem card_testBox [Fintype ι] [DecidableEq ι] (H : ℕ) :
    (testBox (ι := ι) H).card = (2 * H + 1) * (H + 1) ^ Fintype.card ι := by
  rw [testBox, Fintype.card_piFinset, Fintype.prod_option]
  simp [Int.card_Icc]
  omega

end Cslib.CartierRow
