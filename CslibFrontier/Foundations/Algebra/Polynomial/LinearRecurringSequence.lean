/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/Algebra/LinearRecurrence.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Nat.Periodic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Minimal polynomials and linear complexity of sequences

A polynomial `p = ∑ cᵢ X ^ i` over a field `K` *annihilates* a sequence `u : ℕ → K` when
`∑ cᵢ u (n + i) = 0` for every `n`, that is, when `aeval shift p u = 0` for the shift operator
`Cslib.LinearRecurringSeq.shift`. For a monic `p` of degree `d` this is the linear recurrence
`u (n + d) = -∑_{i < d} cᵢ u (n + i)` of Mathlib's `LinearRecurrence` with characteristic
polynomial `p` (`LinearRecurrence.isSolution_iff_aeval_shift`); a polynomial `X ^ k * q`
annihilates the sequences that satisfy the recurrence of `q` from index `k` on. The annihilating
polynomials of `u` form an ideal of `K[X]` (the torsion ideal of `u` in the `K[X]`-module
`Module.AEval' shift`),
and its monic generator is the *minimal polynomial* `Cslib.LinearRecurringSeq.minpoly u`. Its
degree is the *linear complexity* `Cslib.LinearRecurringSeq.linearComplexity u`. A sequence with
no nonzero annihilating polynomial has minimal polynomial `0` and linear complexity `0`, a junk
value; over a finite field these are exactly the sequences that are not eventually periodic.

Lidl and Niederreiter [Lidl and Niederreiter, Ch. 8][LidlNiederreiter1997] define the minimal
polynomial of a linear recurring sequence as the monic characteristic polynomial of least degree
and show that it divides every characteristic polynomial (Theorem 8.42, p. 418); the divisibility
`Cslib.LinearRecurringSeq.minpoly_dvd_iff` is stated after that theorem, for every sequence and
every polynomial. They speak of the degree of the minimal
polynomial; the name *linear complexity* is the usual one for it in the theory of shift-register
sequences.

The linear complexity `L` measures how much of a sequence determines the rest: the sequence is
the output of a linear feedback shift register of length `L` started from its first `L` terms, so
the first `L` terms and the minimal polynomial determine every later term. If the minimal
polynomial is nonzero and of degree at most `k`, then the first `2k` terms determine the whole
sequence (`Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul`) and hence the minimal polynomial
itself, which the Berlekamp–Massey algorithm computes from them [Lidl and
Niederreiter, Ch. 8, §6, pp. 439–444][LidlNiederreiter1997]. Both statements are about the
first terms of the sequence, not any window of consecutive terms: the sequence `(1, 0, 0, ...)`
over `𝔽₂` has minimal polynomial `X` and the zero sequence has minimal polynomial `1`, both of
degree at most `1`, yet their terms at indices `1` and `2` agree. When the minimal polynomials
have nonzero constant term (over a finite field: when the sequences are purely periodic), any
`2k` consecutive terms do determine the sequence
(`Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul_add`), since the recurrence can then be run
backwards. The algorithm is in
`CslibFrontier.Foundations.Algebra.Polynomial.BerlekampMassey`
(`Cslib.LinearRecurringSeq.berlekampMassey_eq_minpoly`); in this file
`Cslib.LinearRecurringSeq.minpoly_eq_iff_hankel` checks a claimed minimal polynomial against the
Hankel matrix of the sequence instead. Finite prefixes are in
`CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringPrefix`.

## Main definitions

* `Cslib.LinearRecurringSeq.shift`: the shift operator `u ↦ (n ↦ u (n + 1))`.
* `Cslib.LinearRecurringSeq.annIdeal`: the ideal of polynomials that annihilate a sequence.
* `Cslib.LinearRecurringSeq.minpoly`: its monic generator, the minimal polynomial.
* `Cslib.LinearRecurringSeq.linearComplexity`: the degree of the minimal polynomial.
* `Cslib.LinearRecurringSeq.hankel`: the `d × d` Hankel matrix `(u (j + k))` of a sequence.

## Main results

* `Cslib.LinearRecurringSeq.minpoly_dvd_iff`: the minimal polynomial divides exactly the
  annihilating polynomials, after [Lidl and Niederreiter, Theorem 8.42][LidlNiederreiter1997].
* `Cslib.LinearRecurringSeq.minpoly_eq_of_irreducible`,
  `Cslib.LinearRecurringSeq.linearComplexity_mkSol_of_irreducible`: a nonzero sequence with an
  irreducible monic characteristic polynomial `p` has minimal polynomial `p`; a shift register
  with an irreducible characteristic polynomial of degree `n`, started from a nonzero state, has
  linear complexity `n`.
* `Cslib.LinearRecurringSeq.minpoly_add_dvd`, `Cslib.LinearRecurringSeq.linearComplexity_add_le`:
  the minimal polynomial of `u + v` divides every common multiple of those of `u` and `v`, so the
  linear complexity is subadditive (for nonzero minimal polynomials), a consequence of
  [Lidl and Niederreiter, Theorem 8.55][LidlNiederreiter1997].
* `Cslib.LinearRecurringSeq.minpoly_add_of_isCoprime`,
  `Cslib.LinearRecurringSeq.minpoly_sum_of_pairwise_isCoprime`: for pairwise coprime minimal
  polynomials the minimal polynomial of the sum is their product, after
  [Lidl and Niederreiter, Theorem 8.57][LidlNiederreiter1997]; the linear complexities also add
  (`Cslib.LinearRecurringSeq.linearComplexity_add_of_isCoprime`,
  `Cslib.LinearRecurringSeq.linearComplexity_sum_of_pairwise_isCoprime`).
* `Cslib.LinearRecurringSeq.minpoly_sum_of_irreducible`: a sum of nonzero sequences with
  pairwise distinct irreducible monic characteristic polynomials has their product as minimal
  polynomial, and its linear complexity is the sum of their degrees.
* `Cslib.LinearRecurringSeq.eq_of_forall_lt_linearComplexity_add`,
  `Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul`: two sequences with nonzero minimal
  polynomials that agree on their first `L₁ + L₂` terms are equal; so a sequence of linear
  complexity at most `k` is determined by its first `2k` terms (a step of
  [Lidl and Niederreiter, Ch. 8, §6][LidlNiederreiter1997], not a cited result).
* `Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul_add`,
  `Cslib.LinearRecurringSeq.eq_of_isSolution_of_forall_lt_two_mul_add`: when the minimal
  polynomials have nonzero constant term, any `2k` consecutive terms determine the sequence; an
  LFSR of length `L` with nonzero last tap is determined by any `2L` consecutive output terms.
* `Cslib.LinearRecurringSeq.minpoly_aeval_shift_dvd`,
  `LinearRecurrence.IsSolution.aeval_shift`, `LinearRecurrence.charPoly_coeff`: a linear function
  `aeval shift p u` of the state of an LFSR solves the same recurrence, so the previous result
  applies to it; the last tap is the constant term of the characteristic polynomial, up to sign.
* `Cslib.LinearRecurringSeq.minpoly_eq_iff_hankel`, `Cslib.LinearRecurringSeq.det_hankel_ne_zero`:
  a monic annihilating polynomial `m` of degree `d` is the minimal polynomial exactly when the
  `d × d` Hankel matrix has a left inverse; the Hankel matrix of the size of the linear complexity
  is invertible, after [Lidl and Niederreiter, Theorem 8.51][LidlNiederreiter1997].
* `Cslib.LinearRecurringSeq.periodic_iff_aeval_shift`,
  `Cslib.LinearRecurringSeq.minpoly_ne_zero_of_periodic`: a sequence is `N`-periodic exactly when
  `X ^ N - 1` annihilates it, so a periodic sequence has a nonzero minimal polynomial.
* `Cslib.LinearRecurringSeq.minimalPeriod_shift_eq_orderOf`,
  `Cslib.LinearRecurringSeq.minimalPeriod_shift_pos_iff`: the least period of pure periodicity is
  the order of the minimal polynomial, the purely periodic case of
  [Lidl and Niederreiter, Theorem 8.44][LidlNiederreiter1997] (the ultimately periodic statement is
  open in #12246); over a finite field it is positive exactly when the minimal polynomial has
  nonzero constant term.
* `Cslib.LinearRecurringSeq.minimalPeriod_shift_add_of_isCoprime`,
  `Cslib.LinearRecurringSeq.minimalPeriod_shift_sum_of_pairwise_isCoprime`: for pairwise coprime
  minimal polynomials the least period of pure periodicity of the sum is the lcm of the least
  periods, the purely periodic case of
  [Lidl and Niederreiter, Theorem 8.59][LidlNiederreiter1997] (open for ultimate periods in
  #12246).
* `Cslib.LinearRecurringSeq.aeval_shift_eq_zero_of_periodic`: on an `N`-periodic sequence, a
  polynomial that annihilates the first `N` windows annihilates the sequence.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed., Ch. 8.
-/

public section

namespace Cslib.LinearRecurringSeq

open Polynomial

variable {K : Type*} [Field K]

/-! ### The shift operator -/

/-- The shift operator `u ↦ (n ↦ u (n + 1))` on sequences. -/
noncomputable def shift : Module.End K (ℕ → K) := LinearMap.funLeft K K Nat.succ

/-- The `i`-th power of the shift drops the first `i` terms. -/
theorem shift_pow_apply (i : ℕ) (u : ℕ → K) (n : ℕ) : (shift ^ i) u n = u (n + i) := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => rw [pow_succ, mul_apply_eq_comp, ih]; rfl

/-- **A polynomial in the shift**: term `n` of `aeval shift p u` is `∑ cᵢ u (n + i)`. -/
theorem aeval_shift_apply (p : K[X]) (u : ℕ → K) (n : ℕ) :
    aeval shift p u n = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u (n + i) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, shift_pow_apply]

/-- **Mathlib's linear recurrences are annihilation by the characteristic polynomial**: `u`
solves the recurrence `E` exactly when `E.charPoly` annihilates it. -/
theorem _root_.LinearRecurrence.isSolution_iff_aeval_shift (E : LinearRecurrence K)
    (u : ℕ → K) : E.IsSolution u ↔ aeval shift E.charPoly u = 0 := by
  rw [funext_iff, LinearRecurrence.IsSolution]
  refine forall_congr' fun n => ?_
  simp only [LinearRecurrence.charPoly, map_sub, map_sum, aeval_monomial, LinearMap.sub_apply,
    LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, map_one,
    one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shift_pow_apply, Pi.zero_apply,
    sub_eq_zero]

/-- **The coefficients of the characteristic polynomial** below its degree are the negated
coefficients of the recurrence. In particular, for a recurrence of positive order the constant
term is `-E.coeffs 0`: it is nonzero exactly when the oldest term of the state enters the
feedback, the *last tap* of the shift register. -/
theorem _root_.LinearRecurrence.charPoly_coeff {R : Type*} [CommRing R] (E : LinearRecurrence R)
    (i : Fin E.order) : E.charPoly.coeff i = -E.coeffs i := by
  rw [LinearRecurrence.charPoly, coeff_sub, finsetSum_coeff, Finset.sum_eq_single i
    (fun j _ hj => coeff_monomial_of_ne _ fun h => hj (Fin.ext h.symm)) (by simp)]
  simp [coeff_monomial, i.isLt.ne']

/-! ### Annihilating ideal and minimal polynomial -/

/-- The ideal of polynomials that annihilate `u`: the torsion ideal of `u` in the
`K[X]`-module `Module.AEval' shift`, where `X` acts as the shift. -/
noncomputable def annIdeal (u : ℕ → K) : Ideal K[X] :=
  Ideal.torsionOf K[X] (Module.AEval' (shift (K := K))) (Module.AEval'.of shift u)

theorem mem_annIdeal {u : ℕ → K} {p : K[X]} : p ∈ annIdeal u ↔ aeval shift p u = 0 := by
  rw [annIdeal, Ideal.mem_torsionOf_iff, ← Module.AEval.of_aeval_smul,
    LinearEquiv.map_eq_zero_iff]
  rfl

/-- **The minimal polynomial** of a sequence: the monic generator of its annihilating ideal, or
`0` when only `0` annihilates it. -/
noncomputable def minpoly (u : ℕ → K) : K[X] :=
  let g := Submodule.IsPrincipal.generator (annIdeal u)
  g * C g.leadingCoeff⁻¹

theorem span_minpoly (u : ℕ → K) : Ideal.span {minpoly u} = annIdeal u := by
  rw [minpoly]
  by_cases h : Submodule.IsPrincipal.generator (annIdeal u) = 0
  · rw [h, zero_mul, Set.singleton_zero, Ideal.span_zero, eq_comm]
    exact (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).2 h
  · rw [Ideal.span_singleton_mul_right_unit
      (isUnit_C.2 (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.2 h)))),
      Ideal.span_singleton_generator]

/-- **The minimal polynomial divides exactly the annihilating polynomials**, after
[Lidl and Niederreiter, Theorem 8.42, p. 418][LidlNiederreiter1997]. The source states this for a
homogeneous linear recurring sequence and its monic characteristic polynomials of positive
degree. Here it holds for every sequence and every polynomial: when no nonzero polynomial
annihilates `u`, `minpoly u = 0`, which divides only `0`. -/
theorem minpoly_dvd_iff {u : ℕ → K} {p : K[X]} : minpoly u ∣ p ↔ aeval shift p u = 0 := by
  rw [← Ideal.mem_span_singleton, span_minpoly, mem_annIdeal]

/-- The minimal polynomial annihilates the sequence. -/
theorem aeval_minpoly (u : ℕ → K) : aeval shift (minpoly u) u = 0 :=
  minpoly_dvd_iff.1 dvd_rfl

/-- A nonzero minimal polynomial is monic. -/
theorem monic_minpoly {u : ℕ → K} (h : minpoly u ≠ 0) : (minpoly u).Monic :=
  monic_mul_leadingCoeff_inv (mul_ne_zero_iff.1 h).1

/-- A sequence with a nonzero annihilating polynomial has a nonzero minimal polynomial. -/
theorem minpoly_ne_zero {u : ℕ → K} {p : K[X]} (hp : p ≠ 0) (h : aeval shift p u = 0) :
    minpoly u ≠ 0 := fun h0 => hp (zero_dvd_iff.1 (h0 ▸ minpoly_dvd_iff.2 h))

/-- The minimal polynomial is `1` exactly for the zero sequence. -/
theorem minpoly_eq_one_iff {u : ℕ → K} : minpoly u = 1 ↔ u = 0 := by
  constructor
  · intro h
    simpa [h] using aeval_minpoly u
  · rintro rfl
    exact eq_one_of_monic_natDegree_zero (monic_minpoly (minpoly_ne_zero one_ne_zero
      (map_zero _))) (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (minpoly_dvd_iff.2
        (map_zero _))))

/-- A monic annihilating polynomial that divides the minimal polynomial is the minimal
polynomial. -/
theorem minpoly_eq_of_dvd {u : ℕ → K} {m : K[X]} (hm : m.Monic) (hmu : aeval shift m u = 0)
    (hdvd : m ∣ minpoly u) : minpoly u = m :=
  eq_of_monic_of_associated (monic_minpoly (minpoly_ne_zero hm.ne_zero hmu)) hm
    (associated_of_dvd_dvd (minpoly_dvd_iff.2 hmu) hdvd)

/-- **The linear complexity** of a sequence: the degree of its minimal polynomial. It is `0`
for a sequence with no nonzero annihilating polynomial. -/
@[expose] noncomputable def linearComplexity (u : ℕ → K) : ℕ := (minpoly u).natDegree

/-! ### Irreducible characteristic polynomials -/

/-- **A nonzero sequence annihilated by an irreducible monic `p` has minimal polynomial `p`**,
since the minimal polynomial divides `p` (`Cslib.LinearRecurringSeq.minpoly_dvd_iff`) and is
not `1`. -/
theorem minpoly_eq_of_irreducible {u : ℕ → K} {p : K[X]} (hp : Irreducible p) (hpm : p.Monic)
    (hpu : aeval shift p u = 0) (hu : u ≠ 0) : minpoly u = p := by
  obtain ⟨r, hr⟩ := minpoly_dvd_iff.2 hpu
  have hm := monic_minpoly (minpoly_ne_zero hpm.ne_zero hpu)
  rcases hp.isUnit_or_isUnit hr with h | h
  · exact absurd (minpoly_eq_one_iff.1 ((hm.isUnit_iff).1 h)) hu
  · exact eq_of_monic_of_associated hm hpm ⟨h.unit, hr.symm⟩

/-- The shift register `E` started from the state `init` has minimal polynomial
`E.charPoly` when that polynomial is irreducible and the state is nonzero. -/
theorem minpoly_mkSol_of_irreducible (E : LinearRecurrence K) (hE : Irreducible E.charPoly)
    {init : Fin E.order → K} (hinit : init ≠ 0) : minpoly (E.mkSol init) = E.charPoly :=
  minpoly_eq_of_irreducible hE E.charPoly_monic
    ((E.isSolution_iff_aeval_shift _).1 (E.is_sol_mkSol init))
    fun h => hinit (funext fun i => by
      rw [← E.mkSol_eq_init init i, h, Pi.zero_apply, Pi.zero_apply])

/-- **A shift register with an irreducible characteristic polynomial, started from a nonzero
state, has linear complexity equal to its length** (the degree of the polynomial). -/
theorem linearComplexity_mkSol_of_irreducible (E : LinearRecurrence K)
    (hE : Irreducible E.charPoly) {init : Fin E.order → K} (hinit : init ≠ 0) :
    linearComplexity (E.mkSol init) = E.order := by
  rw [linearComplexity, minpoly_mkSol_of_irreducible E hE hinit,
    natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]

/-! ### Sums of sequences -/

/-- **The minimal polynomial of a sum divides every common multiple** of the minimal polynomials
of the summands, in particular their least common multiple; a consequence of
[Lidl and Niederreiter, Theorem 8.55, p. 425][LidlNiederreiter1997]. -/
theorem minpoly_add_dvd {u v : ℕ → K} {p : K[X]} (hu : minpoly u ∣ p) (hv : minpoly v ∣ p) :
    minpoly (u + v) ∣ p := by
  rw [minpoly_dvd_iff] at hu hv ⊢
  rw [map_add, hu, hv, add_zero]

/-- `minpoly (u + v) * minpoly v` annihilates `u = (u + v) - v`. -/
private theorem aeval_minpoly_add_mul_minpoly (u v : ℕ → K) :
    aeval shift (minpoly (u + v) * minpoly v) u = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, u = w - v := ⟨u + v, (add_sub_cancel_right u v).symm⟩
  rw [sub_add_cancel, map_sub, mul_comm, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    aeval_minpoly w, map_zero, zero_sub, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul,
    mul_apply_eq_comp, aeval_minpoly, map_zero, neg_zero]

/-- **Linear complexity is subadditive** for sequences with nonzero minimal polynomials. The
hypotheses keep out the junk value `0` of a sequence with no nonzero annihilating polynomial,
whose true linear complexity is infinite. -/
theorem linearComplexity_add_le {u v : ℕ → K} (hu : minpoly u ≠ 0) (hv : minpoly v ≠ 0) :
    linearComplexity (u + v) ≤ linearComplexity u + linearComplexity v := by
  rw [linearComplexity, linearComplexity, linearComplexity, ← natDegree_mul hu hv]
  exact natDegree_le_of_dvd (minpoly_add_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    (mul_ne_zero hu hv)

/-- **For coprime minimal polynomials, the minimal polynomial of the sum is their product**,
after [Lidl and Niederreiter, Theorem 8.57, p. 426][LidlNiederreiter1997]. The source states it
for linear recurring sequences over a finite field; here `K` is any field, and a minimal
polynomial may be `0` (then `IsCoprime` forces the other sequence to be `0`). -/
theorem minpoly_add_of_isCoprime {u v : ℕ → K} (h : IsCoprime (minpoly u) (minpoly v)) :
    minpoly (u + v) = minpoly u * minpoly v := by
  have hu : minpoly u ∣ minpoly (u + v) :=
    h.dvd_of_dvd_mul_right (minpoly_dvd_iff.2 (aeval_minpoly_add_mul_minpoly u v))
  have hv : minpoly v ∣ minpoly (u + v) :=
    h.symm.dvd_of_dvd_mul_right
      (minpoly_dvd_iff.2 (add_comm v u ▸ aeval_minpoly_add_mul_minpoly v u))
  set m := minpoly (u + v)
  have hm : m ∣ minpoly u * minpoly v :=
    minpoly_add_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hab : minpoly u * minpoly v ∣ m := h.mul_dvd hu hv
  by_cases h0 : minpoly u * minpoly v = 0
  · rw [h0, zero_dvd_iff] at hab
    rw [hab, h0]
  · obtain ⟨hu0, hv0⟩ := mul_ne_zero_iff.1 h0
    exact minpoly_eq_of_dvd ((monic_minpoly hu0).mul (monic_minpoly hv0))
      (minpoly_dvd_iff.1 hm) hab

/-- **For coprime minimal polynomials, linear complexity is additive.** When either minimal
polynomial is `0`, `IsCoprime` forces the other to be a unit (hence degree `0`) and the sum also
has minimal polynomial `0`, giving `0 = 0 + 0`. -/
theorem linearComplexity_add_of_isCoprime {u v : ℕ → K} (h : IsCoprime (minpoly u) (minpoly v)) :
    linearComplexity (u + v) = linearComplexity u + linearComplexity v := by
  by_cases hu : minpoly u = 0
  · have hvu : IsUnit (minpoly v) := isCoprime_zero_left.1 (hu ▸ h)
    have hsum : minpoly (u + v) = 0 := by rw [minpoly_add_of_isCoprime h, hu, zero_mul]
    simp only [linearComplexity, hu, hsum, natDegree_zero, natDegree_eq_zero_of_isUnit hvu,
      add_zero]
  · by_cases hv : minpoly v = 0
    · have huu : IsUnit (minpoly u) := isCoprime_zero_right.1 (hv ▸ h)
      have hsum : minpoly (u + v) = 0 := by rw [minpoly_add_of_isCoprime h, hv, mul_zero]
      simp only [linearComplexity, hv, hsum, natDegree_zero, natDegree_eq_zero_of_isUnit huu,
        zero_add]
    · rw [linearComplexity, minpoly_add_of_isCoprime h, natDegree_mul hu hv]
      rfl

/-- **The minimal polynomial of a finite sum** of sequences with pairwise coprime minimal
polynomials is their product, after [Lidl and Niederreiter, Theorem 8.57][LidlNiederreiter1997].
As in `Cslib.LinearRecurringSeq.minpoly_add_of_isCoprime`, `K` is any field and the minimal
polynomials may be `0`. -/
theorem minpoly_sum_of_pairwise_isCoprime {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → K)
    (h : (s : Set ι).Pairwise fun i j => IsCoprime (minpoly (u i)) (minpoly (u j))) :
    minpoly (∑ i ∈ s, u i) = ∏ i ∈ s, minpoly (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, minpoly_eq_one_iff.2 rfl]
  | insert i s hi ih =>
    have ih := ih (h.mono (by simp))
    have hc : IsCoprime (minpoly (u i)) (minpoly (∑ j ∈ s, u j)) := by
      rw [ih]
      exact IsCoprime.prod_right fun j hj =>
        h (by simp) (by simp [hj]) fun hij => hi (hij ▸ hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, minpoly_add_of_isCoprime hc, ih]

/-- **The linear complexity of a finite sum** of sequences with pairwise coprime minimal
polynomials is the sum of theirs. Whenever some summand has minimal polynomial `0`, pairwise
coprimality forces every other summand's minimal polynomial to be a unit of degree `0` and the
sum's minimal polynomial to be `0`, giving `0 = ∑ 0`. -/
theorem linearComplexity_sum_of_pairwise_isCoprime {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → K)
    (h : (s : Set ι).Pairwise fun i j => IsCoprime (minpoly (u i)) (minpoly (u j))) :
    linearComplexity (∑ i ∈ s, u i) = ∑ i ∈ s, linearComplexity (u i) := by
  classical
  by_cases h0 : ∀ i ∈ s, minpoly (u i) ≠ 0
  · rw [linearComplexity, minpoly_sum_of_pairwise_isCoprime s u h, natDegree_prod _ _ h0]
    rfl
  · push Not at h0
    obtain ⟨i₀, hi₀, hi₀_zero⟩ := h0
    have hsum : minpoly (∑ i ∈ s, u i) = 0 := by
      rw [minpoly_sum_of_pairwise_isCoprime s u h]
      exact Finset.prod_eq_zero hi₀ hi₀_zero
    have hterm : ∀ i ∈ s, linearComplexity (u i) = 0 := fun i hi => by
      by_cases heq : i = i₀
      · subst heq
        simp [linearComplexity, hi₀_zero]
      · have hunit : IsUnit (minpoly (u i)) :=
          isCoprime_zero_left.1 (hi₀_zero ▸ h hi₀ hi (Ne.symm heq))
        simp [linearComplexity, natDegree_eq_zero_of_isUnit hunit]
    rw [linearComplexity, hsum, natDegree_zero]
    exact (Finset.sum_eq_zero hterm).symm

/-- **A sum of shift-register sequences with pairwise distinct irreducible characteristic
polynomials and nonzero states has their product as minimal polynomial.** Both hypotheses
matter: two summands with the same polynomial merge into one sequence with that polynomial, and a
zero summand contributes nothing. -/
theorem minpoly_sum_of_irreducible {ι : Type*} (s : Finset ι) (p : ι → K[X])
    (u : ι → ℕ → K) (hirr : ∀ i ∈ s, Irreducible (p i)) (hmonic : ∀ i ∈ s, (p i).Monic)
    (hinj : Set.InjOn p s) (hpu : ∀ i ∈ s, aeval shift (p i) (u i) = 0)
    (hu : ∀ i ∈ s, u i ≠ 0) :
    minpoly (∑ i ∈ s, u i) = ∏ i ∈ s, p i ∧
      linearComplexity (∑ i ∈ s, u i) = ∑ i ∈ s, (p i).natDegree := by
  have hmin : ∀ i ∈ s, minpoly (u i) = p i := fun i hi =>
    minpoly_eq_of_irreducible (hirr i hi) (hmonic i hi) (hpu i hi) (hu i hi)
  have h₁ := minpoly_sum_of_pairwise_isCoprime s u fun i hi j hj hij => by
    change IsCoprime (minpoly (u i)) (minpoly (u j))
    rw [hmin i hi, hmin j hj, (hirr i hi).coprime_iff_not_dvd,
      (hirr i hi).dvd_irreducible_iff_associated (hirr j hj)]
    exact fun hass => hij (hinj hi hj (eq_of_monic_of_associated (hmonic i hi) (hmonic j hj) hass))
  replace h₁ := h₁.trans (Finset.prod_congr rfl hmin)
  refine ⟨h₁, ?_⟩
  rw [linearComplexity, h₁, natDegree_prod _ _ fun i hi => (hirr i hi).ne_zero]

/-! ### Sequences annihilated by a monic polynomial -/

/-- Term `n` of `aeval shift p u` as a sum over any range that covers the coefficients of `p`. -/
private theorem aeval_shift_apply_of_natDegree_lt {p : K[X]} {N : ℕ} (hp : p.natDegree < N)
    (u : ℕ → K) (n : ℕ) :
    aeval shift p u n = ∑ i ∈ Finset.range N, p.coeff i * u (n + i) := by
  rw [aeval_shift_apply]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- Term `j` of `aeval shift p u` depends only on the terms of `u` in the window
`j, …, j + deg p`. -/
theorem aeval_shift_apply_congr {p : K[X]} {u v : ℕ → K} {j : ℕ}
    (h : ∀ i ≤ p.natDegree, u (j + i) = v (j + i)) : aeval shift p u j = aeval shift p v j := by
  rw [aeval_shift_apply, aeval_shift_apply]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Finset.mem_range] at hi
    rw [h i (by omega)]

/-- **A monic polynomial determines the first `n` terms from the first `d`**: if a monic `m` of
degree `d` annihilates the windows of `w` that end before `n`, and the first `d` terms of `w`
vanish, then every term of `w` before `n` vanishes. -/
theorem eq_zero_of_monic_of_lt {w : ℕ → K} {m : K[X]} (hm : m.Monic) {n : ℕ}
    (hmw : ∀ j, j + m.natDegree < n → aeval shift m w j = 0)
    (hinit : ∀ j < m.natDegree, w j = 0) : ∀ j < n, w j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases hjd : j < m.natDegree
    · exact hinit j hjd
    obtain ⟨k, rfl⟩ : ∃ k, j = k + m.natDegree := ⟨j - m.natDegree, by omega⟩
    have h := hmw k hj
    rw [aeval_shift_apply, Finset.sum_range_succ, ← leadingCoeff, hm.leadingCoeff, one_mul,
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        rw [ih (k + i) (by omega) (by omega), mul_zero],
      zero_add] at h
    exact h

/-- A sequence annihilated by a monic `m` of degree `d` whose first `d` terms vanish is `0`. -/
theorem eq_zero_of_monic {w : ℕ → K} {m : K[X]} (hm : m.Monic) (hmw : aeval shift m w = 0)
    (hinit : ∀ j < m.natDegree, w j = 0) : w = 0 :=
  funext fun j => eq_zero_of_monic_of_lt hm (n := j + 1) (fun i _ => congrFun hmw i) hinit j
    (Nat.lt_succ_self j)

/-- The product of the minimal polynomials of `u` and `v` annihilates `u - v`. -/
private theorem aeval_minpoly_mul_minpoly_sub (u v : ℕ → K) :
    aeval shift (minpoly u * minpoly v) (u - v) = 0 := by
  rw [map_sub, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, aeval_minpoly v, map_zero,
    sub_zero, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp,
    aeval_minpoly, map_zero]

/-- **Two sequences with nonzero minimal polynomials that agree on their first
`linearComplexity u + linearComplexity v` terms are equal**: the product of the minimal
polynomials, monic of that degree, annihilates the difference. -/
theorem eq_of_forall_lt_linearComplexity_add {u v : ℕ → K} (hu : minpoly u ≠ 0)
    (hv : minpoly v ≠ 0) (h : ∀ j < linearComplexity u + linearComplexity v, u j = v j) :
    u = v := by
  refine sub_eq_zero.1 (eq_zero_of_monic ((monic_minpoly hu).mul (monic_minpoly hv))
    (aeval_minpoly_mul_minpoly_sub u v) fun j hj => ?_)
  rw [natDegree_mul hu hv] at hj
  exact sub_eq_zero.2 (h j hj)

/-- A step towards the uniqueness statements behind the Berlekamp–Massey algorithm, not one of
them: two sequences with nonzero minimal polynomials of degree at most `k` that agree on the terms
at `0, …, 2k - 1` are equal, so a sequence of linear complexity at most `k` is determined by its
first `2k` terms. It is a step of the discussion in
[Lidl and Niederreiter, Ch. 8, §6, pp. 439–440][LidlNiederreiter1997]; the cited finite-prefix
statements stay open in #10766 (milestone 4d). The terms must be the first ones: over `𝔽₂` the
sequence `1, 0, 0, …` (minimal polynomial `X`) and the zero sequence (minimal polynomial `1`)
agree at indices `1` and `2`. -/
theorem eq_of_forall_lt_two_mul {u v : ℕ → K} (hu : minpoly u ≠ 0) (hv : minpoly v ≠ 0)
    {k : ℕ} (huk : linearComplexity u ≤ k) (hvk : linearComplexity v ≤ k)
    (h : ∀ j < 2 * k, u j = v j) : u = v :=
  eq_of_forall_lt_linearComplexity_add hu hv fun j hj => h j (by omega)

/-- The minimal polynomial of `aeval shift p u` divides that of `u`: polynomials in the shift
commute, so whatever annihilates `u` annihilates `aeval shift p u`. -/
theorem minpoly_aeval_shift_dvd (u : ℕ → K) (p : K[X]) :
    minpoly (aeval shift p u) ∣ minpoly u := by
  rw [minpoly_dvd_iff, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp,
    aeval_minpoly, map_zero]

/-- The minimal polynomial of a shifted sequence `n ↦ u (n + m)` divides that of `u`. -/
theorem minpoly_shift_dvd (u : ℕ → K) (m : ℕ) : minpoly (fun n => u (n + m)) ∣ minpoly u := by
  have hs : (fun n => u (n + m)) = aeval shift (X ^ m : K[X]) u := funext fun n => by
    rw [map_pow, aeval_X, shift_pow_apply]
  rw [hs]
  exact minpoly_aeval_shift_dvd u _

/-- **A linear function of the state solves the same recurrence**: if `u` solves `E`, so does
`aeval shift p u`, whose term `n` is `∑ cᵢ u (n + i)` for `p = ∑ cᵢ X ^ i`. So a bit computed
linearly from the state of a shift register of length `L` has linear complexity at most `L`. -/
theorem _root_.LinearRecurrence.IsSolution.aeval_shift {E : LinearRecurrence K} {u : ℕ → K}
    (hu : E.IsSolution u) (p : K[X]) : E.IsSolution (aeval shift p u) :=
  (E.isSolution_iff_aeval_shift _).2 (minpoly_dvd_iff.1 ((minpoly_aeval_shift_dvd u p).trans
    (minpoly_dvd_iff.2 ((E.isSolution_iff_aeval_shift u).1 hu))))

/-- **Running a recurrence backwards**: a sequence annihilated by a polynomial with nonzero
constant term that vanishes from index `m` on is `0`, since each term is determined by the
later ones. -/
theorem eq_zero_of_coeff_zero_ne_zero {w : ℕ → K} {f : K[X]} (hf : f.coeff 0 ≠ 0)
    (hfw : aeval shift f w = 0) {m : ℕ} (h : ∀ n, w (n + m) = 0) : w = 0 := by
  have key : ∀ d n, w (n + (m - d)) = 0 := by
    intro d
    induction d with
    | zero => exact h
    | succ d ih =>
      intro n
      rcases Nat.lt_or_ge d m with hd | hd
      · have e := congrFun hfw (n + (m - (d + 1)))
        rw [aeval_shift_apply, Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
          rw [show n + (m - (d + 1)) + (i + 1) = n + i + (m - d) by omega, ih, mul_zero],
          zero_add, add_zero, Pi.zero_apply] at e
        exact (mul_eq_zero.1 e).resolve_left hf
      · rw [show m - (d + 1) = m - d by omega]
        exact ih n
  funext n
  simpa using key m n

/-- **For minimal polynomials with nonzero constant term, any `2k` consecutive terms determine
the sequence**: two sequences of linear complexity at most `k` whose minimal polynomials have
nonzero constant term and that agree on the terms at `m, …, m + 2k - 1` are equal. The shifted
sequences `n ↦ u (n + m)` and `n ↦ v (n + m)` have minimal polynomials dividing those of `u` and
`v`, so they agree by `Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul`; the nonzero constant
terms then let the recurrence run backwards to index `0`
(`Cslib.LinearRecurringSeq.eq_zero_of_coeff_zero_ne_zero`). Over a finite field, a nonzero
constant term means that the sequence is purely periodic
(`Cslib.LinearRecurringSeq.minimalPeriod_shift_pos_iff`).

The hypothesis on the constant terms is needed: over `𝔽₂` the sequence `1, 0, 0, …` has
minimal polynomial `X`, with constant term `0`, and agrees with the zero sequence (minimal
polynomial `1`) at indices `1` and `2`, a window of `2k` terms for `k = 1`. -/
theorem eq_of_forall_lt_two_mul_add {u v : ℕ → K} (hu : (minpoly u).coeff 0 ≠ 0)
    (hv : (minpoly v).coeff 0 ≠ 0) {k : ℕ} (huk : linearComplexity u ≤ k)
    (hvk : linearComplexity v ≤ k) (m : ℕ) (h : ∀ i < 2 * k, u (m + i) = v (m + i)) : u = v := by
  have hs (w : ℕ → K) (hw : (minpoly w).coeff 0 ≠ 0) (hwk : linearComplexity w ≤ k) :
      minpoly (fun n => w (n + m)) ≠ 0 ∧ linearComplexity (fun n => w (n + m)) ≤ k := by
    have hw0 : minpoly w ≠ 0 := fun h0 => hw (by rw [h0, coeff_zero])
    exact ⟨ne_zero_of_dvd_ne_zero hw0 (minpoly_shift_dvd w m),
      (natDegree_le_of_dvd (minpoly_shift_dvd w m) hw0).trans hwk⟩
  have e := eq_of_forall_lt_two_mul (hs u hu huk).1 (hs v hv hvk).1 (hs u hu huk).2
    (hs v hv hvk).2 fun j hj => by simp only [add_comm j m, h j hj]
  refine sub_eq_zero.1 (eq_zero_of_coeff_zero_ne_zero ?_ (aeval_minpoly_mul_minpoly_sub u v)
    (m := m) fun n => sub_eq_zero.2 (congrFun e n))
  rw [mul_coeff_zero]
  exact mul_ne_zero hu hv

/-- **An LFSR of length `L` with nonzero last tap is determined by any `2L` consecutive output
terms**, for instance any `2L` consecutive output bits over `𝔽₂`: outputs `u` and `v` of linear
recurrences `E` and `F` of order at most `L` whose characteristic polynomials have nonzero
constant term, and that agree on the terms at `m, …, m + 2L - 1`, are equal. For a recurrence
of positive order the constant term of `E.charPoly` is `-E.coeffs 0`, so the hypothesis says
that the oldest term enters the feedback with a nonzero coefficient. Without it the statement
fails, as for `Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul_add`: the sequence `1, 0, 0, …`
solves `u (n + 1) = 0 * u n` and agrees with the zero sequence at indices `1` and `2`. -/
theorem eq_of_isSolution_of_forall_lt_two_mul_add {E F : LinearRecurrence K}
    (hE : E.charPoly.coeff 0 ≠ 0) (hF : F.charPoly.coeff 0 ≠ 0) {L : ℕ} (hEL : E.order ≤ L)
    (hFL : F.order ≤ L) {u v : ℕ → K} (hu : E.IsSolution u) (hv : F.IsSolution v) (m : ℕ)
    (h : ∀ i < 2 * L, u (m + i) = v (m + i)) : u = v := by
  have key (E : LinearRecurrence K) (u : ℕ → K) (hE : E.charPoly.coeff 0 ≠ 0)
      (hu : E.IsSolution u) : (minpoly u).coeff 0 ≠ 0 ∧ linearComplexity u ≤ E.order := by
    obtain ⟨r, hr⟩ := minpoly_dvd_iff.2 ((E.isSolution_iff_aeval_shift u).1 hu)
    refine ⟨fun h0 => hE (by rw [hr, mul_coeff_zero, h0, zero_mul]), ?_⟩
    rw [linearComplexity, ← natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]
    exact natDegree_le_of_dvd ⟨r, hr⟩ E.charPoly_monic.ne_zero
  exact eq_of_forall_lt_two_mul_add (key E u hE hu).1 (key F v hF hv).1
    ((key E u hE hu).2.trans hEL) ((key F v hF hv).2.trans hFL) m h

/-! ### Hankel certificates -/

/-- The `d × d` Hankel matrix `(u (j + k))_{j, k < d}` of a sequence. -/
@[expose] def hankel (u : ℕ → K) (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun j k => u (j + k)

/-- The Hankel matrix applied to the coefficients of a polynomial `q` of degree less than `d`
gives the first `d` terms of `aeval shift q u`. -/
theorem hankel_mulVec_coeff (u : ℕ → K) {d : ℕ} {q : K[X]} (hq : q.natDegree < d) :
    Matrix.mulVec (hankel u d) (fun k : Fin d => q.coeff k) =
      fun j : Fin d => aeval shift q u j := by
  funext j
  rw [aeval_shift_apply_of_natDegree_lt hq, Matrix.mulVec, dotProduct,
    ← Fin.sum_univ_eq_sum_range (fun i => q.coeff i * u (j + i)) d]
  simp only [hankel, Matrix.of_apply, mul_comm]

omit [Field K] in
/-- Two sequences that agree before `2d - 1` have the same `d × d` Hankel matrix. -/
theorem hankel_congr {u v : ℕ → K} {d : ℕ} (h : ∀ j, j + 1 < 2 * d → u j = v j) :
    hankel u d = hankel v d := by
  ext j k
  exact h _ (by omega)

/-- **A Hankel certificate for the minimal polynomial**: a monic annihilating polynomial `m` of
degree `d` is the minimal polynomial when the `d × d` Hankel matrix of the sequence has a left
inverse `G`. A polynomial of lower degree that annihilated the sequence would give a nonzero
vector in the kernel of the Hankel matrix. -/
theorem minpoly_eq_of_hankel {u : ℕ → K} {m : K[X]} (hm : m.Monic) (hmu : aeval shift m u = 0)
    {G : Matrix (Fin m.natDegree) (Fin m.natDegree) K} (hG : G * hankel u m.natDegree = 1) :
    minpoly u = m := by
  have hdvd : minpoly u ∣ m := minpoly_dvd_iff.2 hmu
  have hq := monic_minpoly (minpoly_ne_zero hm.ne_zero hmu)
  refine (eq_of_monic_of_dvd_of_natDegree_le hq hm hdvd ?_).symm
  by_contra hlt
  rw [not_le] at hlt
  have hc := hankel_mulVec_coeff u hlt
  rw [aeval_minpoly] at hc
  have h0 : (fun k : Fin m.natDegree => (minpoly u).coeff k) = 0 := by
    rw [← Matrix.one_mulVec (fun k : Fin m.natDegree => (minpoly u).coeff k), ← hG,
      ← Matrix.mulVec_mulVec, hc]
    exact Matrix.mulVec_zero G
  have := congrFun h0 ⟨(minpoly u).natDegree, hlt⟩
  rw [Pi.zero_apply, ← leadingCoeff, hq.leadingCoeff] at this
  exact one_ne_zero this

/-- **The Hankel matrix of the size of the linear complexity is invertible**, after
[Lidl and Niederreiter, Theorem 8.51, pp. 422–423][LidlNiederreiter1997] (the proof of their
Theorem 8.75 uses it for this step), for a sequence with a nonzero minimal polynomial. A vector
`c` in its kernel gives a polynomial `q` of lower degree with `aeval shift q u` vanishing on its
first `d` terms; that sequence is annihilated by the minimal polynomial, so it is `0`, so the
minimal polynomial divides `q` and `q = 0`. Without
the hypothesis the statement holds trivially: the junk value `linearComplexity u = 0` gives the
`0 × 0` matrix, of determinant `1`. -/
theorem det_hankel_ne_zero {u : ℕ → K} (h : minpoly u ≠ 0) :
    (hankel u (linearComplexity u)).det ≠ 0 := by
  classical
  set d := linearComplexity u
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set q : K[X] := ((degreeLTEquiv K d).symm c : K[X])
  have hcq : (fun k : Fin d => q.coeff k) = c := (degreeLTEquiv K d).apply_symm_apply c
  have hq0 : q ≠ 0 := fun h0 => hc0 (by rw [← hcq, h0]; rfl)
  have hqd : q.natDegree < d :=
    (natDegree_lt_iff_degree_lt hq0).2 (mem_degreeLT.1 ((degreeLTEquiv K d).symm c).property)
  have hw : aeval shift q u = 0 := by
    refine eq_zero_of_monic (monic_minpoly h) ?_ fun j hj => ?_
    · rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, aeval_minpoly,
        map_zero]
    · have := congrFun (hankel_mulVec_coeff u hqd) ⟨j, hj⟩
      rw [hcq, hc] at this
      exact this.symm
  exact hq0 (eq_zero_of_dvd_of_natDegree_lt (minpoly_dvd_iff.2 hw) hqd)

/-- **The Hankel certificate is complete**: a monic `m` is the minimal polynomial exactly when it
annihilates the sequence and the Hankel matrix of its degree has a left inverse. -/
theorem minpoly_eq_iff_hankel {u : ℕ → K} {m : K[X]} (hm : m.Monic) :
    minpoly u = m ↔ aeval shift m u = 0 ∧
      ∃ G : Matrix (Fin m.natDegree) (Fin m.natDegree) K, G * hankel u m.natDegree = 1 := by
  refine ⟨fun h => ?_, fun ⟨hmu, G, hG⟩ => minpoly_eq_of_hankel hm hmu hG⟩
  subst h
  exact ⟨aeval_minpoly u, _, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2
    (det_hankel_ne_zero hm.ne_zero))⟩

/-! ### Periods -/

/-- **A sequence is `N`-periodic exactly when `X ^ N - 1` annihilates it.** -/
theorem periodic_iff_aeval_shift {u : ℕ → K} {N : ℕ} :
    Function.Periodic u N ↔ aeval shift (X ^ N - 1 : K[X]) u = 0 := by
  rw [funext_iff]
  refine forall_congr' fun n => ?_
  rw [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, one_apply_eq_self,
    Pi.sub_apply, shift_pow_apply, Pi.zero_apply, sub_eq_zero]

/-- `N`-periodicity of a sequence is `N`-periodicity of the point `u` under the shift. -/
theorem isPeriodicPt_shift_iff {u : ℕ → K} {N : ℕ} :
    Function.IsPeriodicPt shift N u ↔ Function.Periodic u N := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← FunLike.coe_pow_eq_iterate, funext_iff]
  exact forall_congr' fun n => by rw [shift_pow_apply]

/-- The minimal polynomial of an `N`-periodic sequence divides `X ^ N - 1`. -/
theorem minpoly_dvd_X_pow_sub_one {u : ℕ → K} {N : ℕ} (hu : Function.Periodic u N) :
    minpoly u ∣ X ^ N - 1 :=
  minpoly_dvd_iff.2 (periodic_iff_aeval_shift.1 hu)

/-- **A periodic sequence has a nonzero minimal polynomial.** -/
theorem minpoly_ne_zero_of_periodic {u : ℕ → K} {N : ℕ} (hN : 0 < N)
    (hu : Function.Periodic u N) : minpoly u ≠ 0 :=
  minpoly_ne_zero (X_pow_sub_C_ne_zero hN 1) (periodic_iff_aeval_shift.1 hu)

/-- **The least period of pure periodicity of a sequence is the order of its minimal
polynomial**: for purely periodic sequences over a finite field this is
[Lidl and Niederreiter, Theorem 8.44, p. 420][LidlNiederreiter1997], which also covers the least
period of ultimately periodic sequences; that general statement is open (#12246). The order here
is that of the root `X` in `K[X] / (minpoly u)`, the least `e > 0` with `minpoly u ∣ X ^ e - 1`
[Lidl and Niederreiter, Definition 3.2, p. 84][LidlNiederreiter1997]; that definition agrees with
`orderOf (AdjoinRoot.root f)` when `f (0) ≠ 0` (for `f = X ^ h * g` with `g (0) ≠ 0` it takes the
order of `g` instead). The period is that of pure periodicity, `u (n + e) = u n` for all `n`, and
both sides are `0` when there is none, for example when `X` divides the minimal polynomial. -/
theorem minimalPeriod_shift_eq_orderOf (u : ℕ → K) :
    Function.minimalPeriod shift u = orderOf (AdjoinRoot.root (minpoly u)) := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  rw [isPeriodicPt_mul_iff_pow_eq_one, isPeriodicPt_shift_iff, periodic_iff_aeval_shift,
    ← minpoly_dvd_iff, AdjoinRoot.root, ← map_pow, ← map_one (AdjoinRoot.mk (minpoly u)),
    AdjoinRoot.mk_eq_mk]

/-- **Over a finite field, a sequence is periodic exactly when its minimal polynomial has nonzero
constant term.** The minimal polynomial is then nonzero, since `(0 : K[X]).coeff 0 = 0`. -/
theorem minimalPeriod_shift_pos_iff [Finite K] {u : ℕ → K} :
    0 < Function.minimalPeriod shift u ↔ (minpoly u).coeff 0 ≠ 0 := by
  constructor
  · intro h h0
    have hu := isPeriodicPt_shift_iff.1 (Function.isPeriodicPt_minimalPeriod shift u)
    have := (X_dvd_iff.2 h0).trans (minpoly_dvd_X_pow_sub_one hu)
    rw [X_dvd_iff] at this
    simp [coeff_X_pow, h.ne] at this
  · intro h0
    have h : minpoly u ≠ 0 := fun hz => h0 (by rw [hz, coeff_zero])
    set f := minpoly u
    have : Module.Finite K (AdjoinRoot f) := (monic_minpoly h).finite_adjoinRoot
    have : Finite (AdjoinRoot f) := Module.finite_of_finite K
    obtain ⟨a, b, hab⟩ : IsCoprime X f :=
      (irreducible_X.coprime_iff_not_dvd).2 fun hX => h0 (X_dvd_iff.1 hX)
    have hunit : IsUnit (AdjoinRoot.root f) := by
      have e := congrArg (AdjoinRoot.mk f) hab
      rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one,
        AdjoinRoot.mk_X] at e
      exact .of_mul_eq_one_right _ e
    rw [minimalPeriod_shift_eq_orderOf, ← hunit.unit_spec, orderOf_units]
    exact (isOfFinOrder_of_finite _).orderOf_pos

/-- **The least period of pure periodicity of a sum of sequences with coprime minimal polynomials
is the least common multiple of their least periods**: for purely periodic summands this is the
two-summand case of [Lidl and Niederreiter, Theorem 8.59, p. 428][LidlNiederreiter1997], which also
covers ultimately periodic sequences; that general statement is open (#12246). The sum is
`N`-periodic exactly when both summands are, since its minimal polynomial is the product of
theirs. This theorem has two summands;
`Cslib.LinearRecurringSeq.minimalPeriod_shift_sum_of_pairwise_isCoprime` has any finite number
with pairwise coprime minimal polynomials, as in the source. The period here is `0` when a summand
is not purely periodic (for example when `X` divides its minimal polynomial). -/
theorem minimalPeriod_shift_add_of_isCoprime {u v : ℕ → K}
    (h : IsCoprime (minpoly u) (minpoly v)) :
    Function.minimalPeriod shift (u + v) =
      (Function.minimalPeriod shift u).lcm (Function.minimalPeriod shift v) := by
  rw [← Function.minimalPeriod_prodMap shift shift (u, v)]
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  rw [Function.isPeriodicPt_prodMap, isPeriodicPt_shift_iff, isPeriodicPt_shift_iff,
    isPeriodicPt_shift_iff, periodic_iff_aeval_shift, periodic_iff_aeval_shift,
    periodic_iff_aeval_shift, ← minpoly_dvd_iff, ← minpoly_dvd_iff, ← minpoly_dvd_iff,
    minpoly_add_of_isCoprime h]
  exact ⟨fun hd => ⟨(dvd_mul_right _ _).trans hd, (dvd_mul_left _ _).trans hd⟩,
    fun ⟨hu, hv⟩ => h.mul_dvd hu hv⟩

/-- **The least period of pure periodicity of a finite sum of sequences with pairwise coprime
minimal polynomials is the least common multiple of their least periods**: for purely periodic
summands this is [Lidl and Niederreiter, Theorem 8.59, p. 428][LidlNiederreiter1997] (open for
ultimately periodic sequences in #12246), with the period of pure periodicity as in
`Cslib.LinearRecurringSeq.minimalPeriod_shift_add_of_isCoprime`. -/
theorem minimalPeriod_shift_sum_of_pairwise_isCoprime {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → K)
    (h : (s : Set ι).Pairwise fun i j => IsCoprime (minpoly (u i)) (minpoly (u j))) :
    Function.minimalPeriod shift (∑ i ∈ s, u i) =
      s.lcm fun i => Function.minimalPeriod shift (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.lcm_empty, Function.minimalPeriod_eq_one_iff_isFixedPt]
    exact map_zero shift
  | insert i s hi ih =>
    have hc : IsCoprime (minpoly (u i)) (minpoly (∑ j ∈ s, u j)) := by
      rw [minpoly_sum_of_pairwise_isCoprime s u (h.mono (by simp))]
      exact IsCoprime.prod_right fun j hj =>
        h (by simp) (by simp [hj]) fun hij => hi (hij ▸ hj)
    rw [Finset.sum_insert hi, Finset.lcm_insert, minimalPeriod_shift_add_of_isCoprime hc,
      ih (h.mono (by simp))]
    rfl

/-- **Periodic sequences**: on an `N`-periodic sequence, `aeval shift p u` is `N`-periodic, so it
vanishes once its first `N` terms do. -/
theorem aeval_shift_eq_zero_of_periodic {u : ℕ → K} {N : ℕ} (hN : 0 < N)
    (hu : Function.Periodic u N) {p : K[X]} (h : ∀ n < N, aeval shift p u n = 0) :
    aeval shift p u = 0 := by
  have hper : Function.Periodic (aeval shift p u) N := fun n => by
    simp only [aeval_shift_apply, Nat.add_right_comm n N, hu _]
  funext n
  rw [← hper.map_mod_nat n]
  exact h _ (Nat.mod_lt _ hN)

end Cslib.LinearRecurringSeq
