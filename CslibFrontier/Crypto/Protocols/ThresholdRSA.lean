/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
import CslibFrontier.Foundations.Algebra.Group.ZPowCoprime
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic

/-!
# Practical threshold RSA signatures via denominator clearing

This module formalizes the fixed-group algebraic core of Victor Shoup's `2Δ`-scaled threshold RSA
signature combination ([Shoup2000Threshold]; Feb 23, 2000 preprint Section 3, pp. 7–9,
Eqs. (1)–(4), (6), and p. 9 "Combining shares") together with its unscaled single-`Δ` algebraic
simplification (dropping the squaring factor `2` and the extra simulation factor `Δ` on partial
shares from Protocol 1, Section 4, p. 10) over any commutative group `G` and concretely over
`(ZMod N)ˣ`:

1. **Integer denominator clearing (`lagrangeNum`, `lagrangeDenom`, `lagrangeInt`)**: for `n` parties
   indexed `i : Fin n` with interpolation nodes `i.val + 1 : ℤ` and multiplier `Δ = (n! : ℤ)`
   (Section 3, Eq. (2)), the Lagrange denominator `∏ j ∈ S.erase i, ((j.val : ℤ) - (i.val : ℤ))` is
   nonzero (`lagrangeDenom_ne_zero`) and divides `(n! : ℤ)` (`lagrangeDenom_dvd_delta`) by
   splitting into `j < i` and `i < j` and bounding by `i! * (n - 1 - i)! ∣ (n - 1)! ∣ n!`. Hence
   `lagrangeInt n S i` is an exact integer satisfying
   `∑ i ∈ S, lagrangeInt n S i * f.eval (i.val + 1) = n! * f.eval 0` for every integer
   polynomial `f : Polynomial ℤ` of degree `< S.card` (`sum_lagrangeInt_mul_eval`).
2. **Threshold RSA partial signatures & combination (`combineSingleDelta`, `partialSigShoup`,
   `combineShoup`)**: combining a threshold-sized coalition `S` of partial signatures
   `partialSigShoup n x share := x ^ (2 * n! * share)` (Eq. (4) with unreduced integer share;
   p. 9 "Combining shares" with `2 * lagrangeInt` weights) yields `x ^ (4 * (n!)^2 * f(0))`
   (`combineShoup_eq_zpow`), reducing under `x ^ (4 * m) = 1` and `f(0) ≡ d [ZMOD m]` to
   `x ^ (4 * (n!)^2 * d)` (`combineShoup_eq_pow_secret`) and raising to `e` under
   `(x ^ 4) ^ (e * d) = x ^ 4` to `x ^ (4 * (n!)^2)` (`combineShoup_pow_e`, Eq. (6)). The unscaled
   single-`Δ` algebraic simplification satisfies analogous identities (`combineSingleDelta_eq_zpow`,
   `combineSingleDelta_eq_pow_secret`, `combineSingleDelta_pow_e`).
3. **Bézout signature extraction (`extractSig`)**: when `Nat.Coprime e c` (for instance, any prime
   `e > max 2 n` with `c = 4 * (n!) ^ 2`, proved in `coprime_four_mul_factorial_sq_of_prime`),
   Bézout coefficients `(Nat.gcdA c e, Nat.gcdB c e)` extract `y := w ^ gcdA c e * x ^ gcdB c e`
   satisfying `y ^ e = x` (`extractSig_pow_e`, proved via
   `Commute.zpow_mul_zpow_zpow_eq_right`), yielding valid threshold signing over `(ZMod N)ˣ` for
   every `m` with `N.totient ∣ 4 * m` (`thresholdRSA_shoup_zmodUnits`, covering safe-prime
   `4 * m = N.totient` with `m = p' * q'` even when `d` is even and `x ∉ Q_N`), and exact
   equality with `x ^ d` whenever `e * d ≡ 1 [MOD N.totient]` (`extractSig_eq_pow_secret`,
   `thresholdRSA_shoup_zmodUnits_eq_pow`, `thresholdRSA_singleDelta_zmodUnits`).

## Scope

* Standalone fixed-group algebraic core for integer-cleared Lagrange interpolation, Shoup's
  `2Δ`-scaled combination (Section 3, pp. 7–9, Eqs. (1)–(4), (6), and p. 9 "Combining shares"),
  its unscaled single-`Δ` algebraic simplification, and Bézout `e`-th root extraction over
  commutative groups `G` and `(ZMod N)ˣ`.
* *Concrete source-to-Lean deviations*:
  - Partial signing takes unreduced integer evaluations `f.eval (i.val + 1)` directly rather than
    Shoup Eq. (1)'s reduced shares `s_i = f(i) mod m`; under `x ^ (4 * m) = 1`, both yield the
    same combined value `w` because `(4 * m) ∣ 4 * n! * m`.
  - Over `(ZMod N)ˣ`, `thresholdRSA_shoup_zmodUnits` generalizes Shoup's safe-prime RSA setting
    (`N = (2 * p' + 1) * (2 * q' + 1)`, `m = p' * q'`, `φ(N) = 4 * m`) to any `m` with
    `N.totient ∣ 4 * m` (thus also covering `m = N.totient`), guaranteeing `y ^ e = x` even when
    `d` is even and `x ^ (e * d) ≠ x`; equality `y = x ^ d` requires `e * d ≡ 1 [MOD N.totient]`
    (`thresholdRSA_shoup_zmodUnits_eq_pow`).
  - Desmedt–Frankel (CRYPTO 1989) originally worked over cyclotomic extensions rather than integer
    `n!`-clearing and is not modeled here.
  - Honest-dealer share verification (such as Chaum–Pedersen DLEQ share proofs), Shoup Protocol 2
    (Section 5), interactive robustness, key generation, and computational RSA unforgeability are
    outside the scope of this module.

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdRSA.lagrangeNum`,
  `Cslib.Crypto.Protocols.ThresholdRSA.lagrangeDenom`,
  `Cslib.Crypto.Protocols.ThresholdRSA.lagrangeInt`: integer-cleared Lagrange interpolation
  coefficients with multiplier `(n! : ℤ)`.
* `Cslib.Crypto.Protocols.ThresholdRSA.combineSingleDelta`: unscaled single-`Δ`
  denominator-cleared combination of partial signatures over a coalition `S`.
* `Cslib.Crypto.Protocols.ThresholdRSA.partialSigShoup`,
  `Cslib.Crypto.Protocols.ThresholdRSA.combineShoup`: Shoup `2Δ`-scaled partial signing and
  combination.
* `Cslib.Crypto.Protocols.ThresholdRSA.extractSig`: Bézout `e`-th root extraction from
  `w ^ e = x ^ c`.

## Main results

* `Cslib.Crypto.Protocols.ThresholdRSA.lagrangeDenom_ne_zero`,
  `Cslib.Crypto.Protocols.ThresholdRSA.lagrangeDenom_dvd_delta`: the integer Lagrange denominator is
  nonzero and divides `(n! : ℤ)`.
* `Cslib.Crypto.Protocols.ThresholdRSA.sum_lagrangeInt_mul_eval`: exact integer polynomial
  interpolation at `0` scaled by `(n! : ℤ)`.
* `Cslib.Crypto.Protocols.ThresholdRSA.combineSingleDelta_eq_zpow`,
  `Cslib.Crypto.Protocols.ThresholdRSA.combineShoup_eq_zpow`,
  `Cslib.Crypto.Protocols.ThresholdRSA.combineSingleDelta_eq_pow_secret`,
  `Cslib.Crypto.Protocols.ThresholdRSA.combineShoup_eq_pow_secret`,
  `Cslib.Crypto.Protocols.ThresholdRSA.combineSingleDelta_pow_e`,
  `Cslib.Crypto.Protocols.ThresholdRSA.combineShoup_pow_e`: threshold combination identities and
  `e`-th power cancellation.
* `Cslib.Crypto.Protocols.ThresholdRSA.partialSigShoup_zmod_eq_of_modEq`: reducing an integer
  share modulo `m` leaves `partialSigShoup n x share` unchanged when `x ^ (2 * m) = 1`.
* `Cslib.Crypto.Protocols.ThresholdRSA.extractSig_pow_e`,
  `Cslib.Crypto.Protocols.ThresholdRSA.extractSig_eq_pow_secret`: Bézout `e`-th root extraction
  and equality with `x ^ d` under `∀ y, y ^ (e * d) = y`.
* `Cslib.Crypto.Protocols.ThresholdRSA.coprime_four_mul_factorial_sq_of_prime`: `Nat.Prime e`,
  `2 < e`, `n < e` ensures `Nat.Coprime e (4 * (n!) ^ 2)`.
* `Cslib.Crypto.Protocols.ThresholdRSA.thresholdRSA_shoup_zmodUnits`,
  `Cslib.Crypto.Protocols.ThresholdRSA.thresholdRSA_shoup_zmodUnits_eq_pow`,
  `Cslib.Crypto.Protocols.ThresholdRSA.thresholdRSA_singleDelta_zmodUnits`: end-to-end threshold
  RSA signing correctness over `(ZMod N)ˣ`.

## References

* [Victor Shoup, *Practical Threshold Signatures*, EUROCRYPT 2000, LNCS 1807,
  pp. 207–220][Shoup2000Threshold], DOI `10.1007/3-540-45539-6_15` (preprint revision dated
  Feb 23, 2000, IBM Research Report RZ 3121).
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdRSA

open Polynomial Finset

/-! ### 1. Integer denominator clearing (`Δ = n!`) and exact `ℤ`-interpolation -/

/-- Numerator product `∏ j ∈ S.erase i, (j.val + 1 : ℤ)` for Lagrange interpolation at `0`
on `1`-indexed nodes `j.val + 1`. -/
@[expose] def lagrangeNum (n : ℕ) (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  ∏ j ∈ S.erase i, ((j.val : ℤ) + 1)

/-- Denominator product `∏ j ∈ S.erase i, ((j.val : ℤ) - (i.val : ℤ))` for `1`-indexed nodes
`j.val + 1` (equal to `∏ j ∈ S.erase i, ((j.val + 1 : ℤ) - (i.val + 1 : ℤ))`). -/
@[expose] def lagrangeDenom (n : ℕ) (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  ∏ j ∈ S.erase i, ((j.val : ℤ) - (i.val : ℤ))

/-- Integer-cleared Lagrange weight at `0`: `((n! : ℤ) / lagrangeDenom n S i) * lagrangeNum n S i`.
Because `lagrangeDenom n S i ∣ (n! : ℤ)`, the division is exact in `ℤ`. -/
@[expose] def lagrangeInt (n : ℕ) (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  ((Nat.factorial n : ℤ) / lagrangeDenom n S i) * lagrangeNum n S i

/-- `lagrangeDenom n S i` is always nonzero because distinct `Fin n` elements give nonzero
differences. -/
theorem lagrangeDenom_ne_zero (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    lagrangeDenom n S i ≠ 0 := by
  rw [lagrangeDenom, Finset.prod_ne_zero_iff]
  intro j hj
  rcases Finset.mem_erase.mp hj with ⟨hne, _⟩
  have hval : j.val ≠ i.val := fun h => hne (Fin.ext h)
  omega

/-- The product of distinct positive integers bounded by `m` divides `m!`. -/
theorem prod_dvd_factorial_of_injOn {α : Type*} {s : Finset α} {m : ℕ} (g : α → ℕ)
    (hinj : Set.InjOn g s) (hmem : ∀ j ∈ s, g j ∈ Finset.Icc 1 m) :
    (∏ j ∈ s, g j) ∣ Nat.factorial m := by
  have hprod : (∏ j ∈ s, g j) = ∏ k ∈ s.image g, k :=
    (Finset.prod_image (f := id) fun a ha b hb hab => hinj ha hb hab).symm
  rw [hprod]
  calc (∏ k ∈ s.image g, k)
      ∣ ∏ k ∈ Finset.Icc 1 m, k :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.image_subset_iff.mpr hmem)
    _ = Nat.factorial m := Finset.prod_Ico_id_eq_factorial m

/-- **Denominator clearing**: for any party `i : Fin n` and any subset `S : Finset (Fin n)`,
`lagrangeDenom n S i` divides `(n! : ℤ)`. -/
theorem lagrangeDenom_dvd_delta (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    lagrangeDenom n S i ∣ (Nat.factorial n : ℤ) := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, lagrangeDenom, Int.natAbs_prod]
  rw [← Finset.prod_filter_mul_prod_filter_not (S.erase i) (fun j => j < i)]
  have hdvd1 :
      (∏ j ∈ (S.erase i).filter (· < i), ((j.val : ℤ) - (i.val : ℤ)).natAbs) ∣
        Nat.factorial i.val := by
    refine prod_dvd_factorial_of_injOn (fun j : Fin n => ((j.val : ℤ) - (i.val : ℤ)).natAbs)
      ?_ ?_
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      have ha' : a.val < i.val := ha.right
      have hb' : b.val < i.val := hb.right
      exact Fin.ext (by dsimp only at hab; omega)
    · intro j hj
      have hj' : j.val < i.val := (Finset.mem_filter.mp hj).right
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdvd2 :
      (∏ j ∈ (S.erase i).filter (fun j => ¬ j < i), ((j.val : ℤ) - (i.val : ℤ)).natAbs) ∣
        Nat.factorial (n - 1 - i.val) := by
    refine prod_dvd_factorial_of_injOn (fun j : Fin n => ((j.val : ℤ) - (i.val : ℤ)).natAbs)
      ?_ ?_
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase] at ha hb
      have hna : a.val ≠ i.val := fun h => ha.left.left (Fin.ext h)
      have hnb : b.val ≠ i.val := fun h => hb.left.left (Fin.ext h)
      have hga : i.val ≤ a.val := not_lt.mp ha.right
      have hgb : i.val ≤ b.val := not_lt.mp hb.right
      exact Fin.ext (by dsimp only at hab; omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_erase] at hj
      have hnj : j.val ≠ i.val := fun h => hj.left.left (Fin.ext h)
      have hgj : i.val ≤ j.val := not_lt.mp hj.right
      have hjub : j.val < n := j.isLt
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfac : Nat.factorial i.val * Nat.factorial (n - 1 - i.val) ∣ Nat.factorial n :=
    (Nat.factorial_mul_factorial_dvd_factorial (Nat.le_sub_one_of_lt i.isLt)).trans
      (Nat.factorial_dvd_factorial (Nat.sub_le n 1))
  exact (Nat.mul_dvd_mul hdvd1 hdvd2).trans hfac

private theorem ratCast_lagrangeInt_eq (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    (lagrangeInt n S i : ℚ) =
      ((Nat.factorial n : ℤ) : ℚ) *
        (Lagrange.basis S (fun j : Fin n => ((j.val : ℤ) + 1 : ℚ)) i).eval 0 := by
  have hdiv : lagrangeDenom n S i ∣ (Nat.factorial n : ℤ) := lagrangeDenom_dvd_delta n S i
  have hden0 : (lagrangeDenom n S i : ℚ) ≠ 0 := by
    exact_mod_cast lagrangeDenom_ne_zero n S i
  have hquo : (((Nat.factorial n : ℤ) / lagrangeDenom n S i : ℤ) : ℚ) =
      ((Nat.factorial n : ℤ) : ℚ) / (lagrangeDenom n S i : ℚ) := by
    rw [eq_div_iff hden0, ← Int.cast_mul, Int.ediv_mul_cancel hdiv]
  have hbasis : (Lagrange.basis S (fun j : Fin n => ((j.val : ℤ) + 1 : ℚ)) i).eval 0 =
      (lagrangeNum n S i : ℚ) / (lagrangeDenom n S i : ℚ) := by
    rw [Lagrange.eval_basis, lagrangeNum, lagrangeDenom, Int.cast_prod, Int.cast_prod,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_sub, zero_sub]
    have hsub : ((i.val : ℚ) + 1) - ((j.val : ℚ) + 1) = -((j.val : ℚ) - (i.val : ℚ)) := by
      ring
    rw [hsub, neg_div_neg_eq]
  rw [lagrangeInt, Int.cast_mul, hquo, hbasis]
  ring

/-- **Exact integer Lagrange interpolation at `0`**: for every integer polynomial
`f : Polynomial ℤ` with `f.degree < S.card`,
`∑ i ∈ S, lagrangeInt n S i * f.eval (i.val + 1 : ℤ) = (n! : ℤ) * f.eval 0`. -/
theorem sum_lagrangeInt_mul_eval {n : ℕ} {S : Finset (Fin n)} {f : Polynomial ℤ}
    (hf : f.degree < S.card) :
    ∑ i ∈ S, lagrangeInt n S i * f.eval ((i.val : ℤ) + 1) =
      (Nat.factorial n : ℤ) * f.eval 0 := by
  refine Int.cast_injective (α := ℚ) ?_
  let v : Fin n → ℚ := fun j => ((j.val : ℤ) + 1 : ℚ)
  have hv : Set.InjOn v S := by
    intro a _ b _ hab
    dsimp only [v] at hab
    simp only [Int.cast_natCast] at hab
    have hval : (a.val : ℚ) = (b.val : ℚ) := by linarith
    exact Fin.ext (Nat.cast_injective hval)
  let fq : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hdeg : fq.degree < S.card :=
    (Polynomial.degree_map_le).trans_lt hf
  have heval := Lagrange.eval_eq_sum_eval_basis_mul_eval hv hdeg 0
  have heval_int : ∀ z : ℤ, fq.eval (z : ℚ) = ((f.eval z : ℤ) : ℚ) := by
    intro z
    change (f.map (Int.castRingHom ℚ)).eval ((Int.castRingHom ℚ) z) =
      (Int.castRingHom ℚ) (f.eval z)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have heval0 : fq.eval 0 = ((f.eval 0 : ℤ) : ℚ) := by
    simpa using heval_int 0
  have heval_pt : ∀ i : Fin n, fq.eval (v i) = ((f.eval ((i.val : ℤ) + 1) : ℤ) : ℚ) := fun i => by
    simpa [v] using heval_int ((i.val : ℤ) + 1)
  simp only [Int.cast_sum, Int.cast_mul, ratCast_lagrangeInt_eq, mul_assoc]
  rw [← Finset.mul_sum, ← heval0, heval]
  refine congrArg (((Nat.factorial n : ℤ) : ℚ) * ·) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heval_pt i]

/-! ### 2. Threshold RSA partial signatures, combination, and Bézout extraction -/

section Protocol

variable {G : Type*} [CommGroup G]

/-- Combine unscaled single-`Δ` partial signatures over coalition `S` with `lagrangeInt` weights:
`∏ i ∈ S, sigs i ^ lagrangeInt n S i`. -/
@[expose] def combineSingleDelta (n : ℕ) (S : Finset (Fin n)) (sigs : Fin n → G) : G :=
  ∏ i ∈ S, sigs i ^ lagrangeInt n S i

/-- Shoup `2Δ`-scaled partial signature share `x ^ (2 * n! * share)` in `[CommGroup G]`
([Shoup2000Threshold], Feb 23, 2000 preprint Section 3, p. 8, Eq. (4)). -/
@[expose] def partialSigShoup (n : ℕ) (x : G) (share : ℤ) : G :=
  x ^ (2 * (Nat.factorial n : ℤ) * share)

/-- Shoup combination over coalition `S`: `∏ i ∈ S, sigs i ^ (2 * lagrangeInt n S i)`
([Shoup2000Threshold], Feb 23, 2000 preprint Section 3, p. 9, "Combining shares"). -/
@[expose] def combineShoup (n : ℕ) (S : Finset (Fin n)) (sigs : Fin n → G) : G :=
  ∏ i ∈ S, sigs i ^ (2 * lagrangeInt n S i)

/-- Bézout extraction of the `e`-th root `y` satisfying `y ^ e = x` from `w ^ e = x ^ c` when
`Nat.Coprime e c`: `w ^ (Nat.gcdA c e) * x ^ (Nat.gcdB c e)` ([Shoup2000Threshold],
Feb 23, 2000 preprint Section 3, p. 9). -/
@[expose] def extractSig (e c : ℕ) (w x : G) : G :=
  w ^ Nat.gcdA c e * x ^ Nat.gcdB c e

private theorem finset_prod_zpow {ι : Type*} (s : Finset ι) (x : G) (f : ι → ℤ) :
    (∏ i ∈ s, x ^ f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => simp [Finset.prod_insert has, Finset.sum_insert has, ih, zpow_add]

/-- Combined single-`Δ` value equals `x ^ (n! * f.eval 0)`. -/
theorem combineSingleDelta_eq_zpow {n : ℕ} {S : Finset (Fin n)} (x : G) {f : Polynomial ℤ}
    (hf : f.degree < S.card) :
    combineSingleDelta n S (fun i => x ^ f.eval ((i.val : ℤ) + 1)) =
      x ^ ((Nat.factorial n : ℤ) * f.eval 0) := by
  simp only [combineSingleDelta, ← zpow_mul]
  rw [finset_prod_zpow]
  refine congrArg (x ^ ·) ?_
  have hmul : ∑ i ∈ S, f.eval ((i.val : ℤ) + 1) * lagrangeInt n S i =
      ∑ i ∈ S, lagrangeInt n S i * f.eval ((i.val : ℤ) + 1) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hmul]
  exact sum_lagrangeInt_mul_eval hf

/-- Combined Shoup value equals `x ^ (4 * (n!) ^ 2 * f.eval 0)`. -/
theorem combineShoup_eq_zpow {n : ℕ} {S : Finset (Fin n)} (x : G) {f : Polynomial ℤ}
    (hf : f.degree < S.card) :
    combineShoup n S (fun i => partialSigShoup n x (f.eval ((i.val : ℤ) + 1))) =
      x ^ (4 * (Nat.factorial n : ℤ) ^ 2 * f.eval 0) := by
  simp only [combineShoup, partialSigShoup, ← zpow_mul]
  rw [finset_prod_zpow]
  refine congrArg (x ^ ·) ?_
  have hfactor : ∀ i : Fin n,
      2 * (Nat.factorial n : ℤ) * f.eval ((i.val : ℤ) + 1) * (2 * lagrangeInt n S i) =
        4 * (Nat.factorial n : ℤ) * (lagrangeInt n S i * f.eval ((i.val : ℤ) + 1)) := by
    intro i
    ring
  simp_rw [hfactor, ← Finset.mul_sum, sum_lagrangeInt_mul_eval hf]
  ring

/-- When `x ^ m = 1` and `f.eval 0 ≡ (d : ℤ) [ZMOD m]`, `combineSingleDelta` equals
`x ^ (n! * d)`. -/
theorem combineSingleDelta_eq_pow_secret {n m d : ℕ} {S : Finset (Fin n)} {x : G} (hx : x ^ m = 1)
    {f : Polynomial ℤ} (hf : f.degree < S.card) (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) :
    combineSingleDelta n S (fun i => x ^ f.eval ((i.val : ℤ) + 1)) =
      x ^ (Nat.factorial n * d) := by
  rw [combineSingleDelta_eq_zpow x hf]
  have hmod : (Nat.factorial n : ℤ) * f.eval 0 ≡ ((Nat.factorial n : ℤ) * (d : ℤ)) [ZMOD m] :=
    hsec.mul_left _
  rw [zpow_eq_zpow_iff_modEq.mpr
    (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx)))]
  norm_cast

/-- When `x ^ (4 * m) = 1` and `f.eval 0 ≡ (d : ℤ) [ZMOD m]`, `combineShoup` equals
`x ^ (4 * (n!) ^ 2 * d)`. -/
theorem combineShoup_eq_pow_secret {n m d : ℕ} {S : Finset (Fin n)} {x : G}
    (hx : x ^ (4 * m) = 1) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) :
    combineShoup n S (fun i => partialSigShoup n x (f.eval ((i.val : ℤ) + 1))) =
      x ^ (4 * (Nat.factorial n) ^ 2 * d) := by
  rw [combineShoup_eq_zpow x hf]
  have hmod : 4 * (Nat.factorial n : ℤ) ^ 2 * f.eval 0 ≡
      4 * (Nat.factorial n : ℤ) ^ 2 * (d : ℤ) [ZMOD ((4 * m : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hsec ⊢
    rcases hsec with ⟨k, hk⟩
    refine ⟨(Nat.factorial n : ℤ) ^ 2 * k, ?_⟩
    calc 4 * (Nat.factorial n : ℤ) ^ 2 * (d : ℤ) - 4 * (Nat.factorial n : ℤ) ^ 2 * f.eval 0
        = 4 * (Nat.factorial n : ℤ) ^ 2 * ((d : ℤ) - f.eval 0) := by ring
      _ = 4 * (Nat.factorial n : ℤ) ^ 2 * ((m : ℤ) * k) := by rw [hk]
      _ = ((4 * m : ℕ) : ℤ) * ((Nat.factorial n : ℤ) ^ 2 * k) := by push_cast; ring
  rw [zpow_eq_zpow_iff_modEq.mpr
    (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx)))]
  norm_cast

/-- Raising `combineSingleDelta` to `e` yields `x ^ (n!)` when `x ^ (e * d) = x`. -/
theorem combineSingleDelta_pow_e {n m e d : ℕ} {S : Finset (Fin n)} {x : G} (hx : x ^ m = 1)
    (hed : x ^ (e * d) = x) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) :
    (combineSingleDelta n S (fun i => x ^ f.eval ((i.val : ℤ) + 1))) ^ e =
      x ^ Nat.factorial n := by
  rw [combineSingleDelta_eq_pow_secret hx hf hsec, ← pow_mul,
    show Nat.factorial n * d * e = e * d * Nat.factorial n by ring, pow_mul, hed]

/-- Raising `combineShoup` to `e` yields `x ^ (4 * (n!) ^ 2)` when `x ^ (4 * m) = 1` and
`(x ^ 4) ^ (e * d) = x ^ 4` ([Shoup2000Threshold], Feb 23, 2000 preprint Section 3, p. 9,
Eq. (6)), covering safe-prime `N = (2p' + 1)(2q' + 1)` with `m = p'q'` even when `d` is even and
`x ^ (e * d) ≠ x`. -/
theorem combineShoup_pow_e {n m e d : ℕ} {S : Finset (Fin n)} {x : G} (hx : x ^ (4 * m) = 1)
    (hed : (x ^ 4) ^ (e * d) = x ^ 4) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) :
    (combineShoup n S (fun i => partialSigShoup n x (f.eval ((i.val : ℤ) + 1)))) ^ e =
      x ^ (4 * (Nat.factorial n) ^ 2) := by
  rw [combineShoup_eq_pow_secret hx hf hsec, ← pow_mul,
    show 4 * (Nat.factorial n) ^ 2 * d * e = 4 * (e * d) * (Nat.factorial n) ^ 2 by ring,
    pow_mul, pow_mul x 4 (e * d), hed, ← pow_mul]

/-- **Bézout root extraction**: if `w ^ e = x ^ c` and `Nat.Coprime e c`, then
`(extractSig e c w x) ^ e = x`. -/
theorem extractSig_pow_e {e c : ℕ} {w x : G} (hw : w ^ e = x ^ c) (hc : Nat.Coprime e c) :
    (extractSig e c w x) ^ e = x := by
  have hbez : (e : ℤ) * Nat.gcdB c e + (c : ℤ) * Nat.gcdA c e = 1 := by
    have h := Nat.gcd_eq_gcd_ab c e
    rw [hc.symm.gcd_eq_one, Nat.cast_one] at h
    linarith
  have hwz : w ^ (e : ℤ) = x ^ (c : ℤ) := by exact_mod_cast hw
  rw [extractSig, mul_comm, ← zpow_natCast]
  exact (Commute.all w x).zpow_mul_zpow_zpow_eq_right hbez hwz

/-- **Uniqueness / standard-RSA equivalence**: when `w ^ e = x ^ c`, `Nat.Coprime e c`, and every
element `y : G` satisfies `y ^ (e * d) = y`, `extractSig e c w x` equals `x ^ d` (independent of
which signing subset `S` produced `w`). -/
theorem extractSig_eq_pow_secret {e c d : ℕ} {w x : G} (hw : w ^ e = x ^ c)
    (hc : Nat.Coprime e c) (hkey : ∀ y : G, y ^ (e * d) = y) :
    extractSig e c w x = x ^ d := by
  have h1 : extractSig e c w x = (extractSig e c w x) ^ (e * d) := (hkey _).symm
  rw [h1, pow_mul, extractSig_pow_e hw hc]

end Protocol

/-! ### 3. Coprimality with `4 * (n!) ^ 2` and `(ZMod N)ˣ` end-to-end theorems -/

/-- Any prime `e` with `2 < e` and `n < e` is coprime to `4 * (n!) ^ 2`. -/
theorem coprime_four_mul_factorial_sq_of_prime {e n : ℕ} (he : Nat.Prime e)
    (h2 : 2 < e) (hle : n < e) :
    Nat.Coprime e (4 * (Nat.factorial n) ^ 2) := by
  have h4 : Nat.Coprime e 4 := by
    simpa using ((Nat.coprime_primes he Nat.prime_two).mpr (by omega)).pow_right 2
  exact h4.mul_right ((he.coprime_factorial_of_lt hle).pow_right 2)

private theorem pow_mul_eq_self_of_pow_eq_one {G : Type*} [Group G] {m e d : ℕ}
    (hed : e * d ≡ 1 [MOD m]) {y : G} (hy : y ^ m = 1) :
    y ^ (e * d) = y :=
  (pow_eq_pow_of_modEq hed hy).trans (pow_one y)

/-- **End-to-end Shoup threshold RSA theorem over `(ZMod N)ˣ`**: for any `m : ℕ` with
`N.totient ∣ 4 * m` (covering both safe-prime `4 * m = N.totient` with `m = p' * q'` and general
`m = N.totient`), any threshold coalition `S : Finset (Fin n)` with `f.degree < S.card`,
`e * d ≡ 1 [MOD m]`, `f.eval 0 ≡ d [ZMOD m]`, and `Nat.Coprime e (4 * (n!) ^ 2)`, Shoup
combination and Bézout extraction produce a valid `e`-th root `y ^ e = x`. -/
theorem thresholdRSA_shoup_zmodUnits {N m n e d : ℕ} (hm : N.totient ∣ 4 * m)
    (hed : e * d ≡ 1 [MOD m]) (he : Nat.Coprime e (4 * (Nat.factorial n) ^ 2))
    {S : Finset (Fin n)} (x : (ZMod N)ˣ) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) :
    let w := combineShoup n S (fun i => partialSigShoup n x (f.eval ((i.val : ℤ) + 1)))
    let y := extractSig e (4 * (Nat.factorial n) ^ 2) w x
    y ^ e = x := by
  rcases hm with ⟨k, hk⟩
  have hx4m : x ^ (4 * m) = 1 := by
    rw [hk, pow_mul, ZMod.pow_totient, one_pow]
  have hx4 : (x ^ 4) ^ m = 1 := by
    rwa [← pow_mul]
  have hed4 : (x ^ 4) ^ (e * d) = x ^ 4 :=
    pow_mul_eq_self_of_pow_eq_one hed hx4
  have hw : (combineShoup n S
      (fun i => partialSigShoup n x (f.eval ((i.val : ℤ) + 1)))) ^ e =
      x ^ (4 * (Nat.factorial n) ^ 2) :=
    combineShoup_pow_e hx4m hed4 hf hsec
  exact extractSig_pow_e hw he

/-- **Exact standard-RSA equality for Shoup threshold RSA over `(ZMod N)ˣ`**: when
`N.totient ∣ 4 * m`, `e * d ≡ 1 [MOD N.totient]`, `Nat.Coprime e (4 * (n!) ^ 2)`,
`f.degree < S.card`, and `f.eval 0 ≡ d [ZMOD m]`, the extracted Shoup signature equals `x ^ d`. -/
theorem thresholdRSA_shoup_zmodUnits_eq_pow {N m n e d : ℕ} (hm : N.totient ∣ 4 * m)
    (hed : e * d ≡ 1 [MOD N.totient]) (he : Nat.Coprime e (4 * (Nat.factorial n) ^ 2))
    {S : Finset (Fin n)} (x : (ZMod N)ˣ) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD m]) :
    let w := combineShoup n S (fun i => partialSigShoup n x (f.eval ((i.val : ℤ) + 1)))
    extractSig e (4 * (Nat.factorial n) ^ 2) w x = x ^ d := by
  rcases hm with ⟨k, hk⟩
  have hx4m : x ^ (4 * m) = 1 := by
    rw [hk, pow_mul, ZMod.pow_totient, one_pow]
  have hed4 : (x ^ 4) ^ (e * d) = x ^ 4 :=
    pow_mul_eq_self_of_pow_eq_one hed (ZMod.pow_totient (x ^ 4))
  have hw : (combineShoup n S
      (fun i => partialSigShoup n x (f.eval ((i.val : ℤ) + 1)))) ^ e =
      x ^ (4 * (Nat.factorial n) ^ 2) :=
    combineShoup_pow_e hx4m hed4 hf hsec
  exact extractSig_eq_pow_secret hw he
    (fun y => pow_mul_eq_self_of_pow_eq_one hed (ZMod.pow_totient y))

/-- **End-to-end single-`Δ` threshold RSA theorem over `(ZMod N)ˣ`**. -/
theorem thresholdRSA_singleDelta_zmodUnits {N n e d : ℕ}
    (hed : e * d ≡ 1 [MOD N.totient]) (he : Nat.Coprime e (Nat.factorial n))
    {S : Finset (Fin n)} (x : (ZMod N)ˣ) {f : Polynomial ℤ} (hf : f.degree < S.card)
    (hsec : f.eval 0 ≡ (d : ℤ) [ZMOD N.totient]) :
    let w := combineSingleDelta n S (fun i => x ^ f.eval ((i.val : ℤ) + 1))
    let y := extractSig e (Nat.factorial n) w x
    y ^ e = x ∧ y = x ^ d := by
  have hx : x ^ (e * d) = x := pow_mul_eq_self_of_pow_eq_one hed (ZMod.pow_totient x)
  have hw : (combineSingleDelta n S (fun i => x ^ f.eval ((i.val : ℤ) + 1))) ^ e =
      x ^ Nat.factorial n :=
    combineSingleDelta_pow_e (ZMod.pow_totient x) hx hf hsec
  exact ⟨extractSig_pow_e hw he, extractSig_eq_pow_secret hw he
    (fun y => pow_mul_eq_self_of_pow_eq_one hed (ZMod.pow_totient y))⟩

/-- When `x ^ (2 * m) = 1` (e.g. `m = N.totient` or safe-prime `m = p' * q'`), reducing an integer
share modulo `m` leaves `partialSigShoup n x share` unchanged. -/
theorem partialSigShoup_zmod_eq_of_modEq {G : Type*} [CommGroup G] {n m : ℕ} {x : G}
    (hx2m : x ^ (2 * m) = 1) {s s' : ℤ} (hs : s ≡ s' [ZMOD m]) :
    partialSigShoup n x s = partialSigShoup n x s' := by
  have hmod : 2 * (Nat.factorial n : ℤ) * s ≡
      2 * (Nat.factorial n : ℤ) * s' [ZMOD ((2 * m : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hs ⊢
    rcases hs with ⟨k, hk⟩
    refine ⟨(Nat.factorial n : ℤ) * k, ?_⟩
    push_cast
    calc
      (2 * (Nat.factorial n : ℤ) * s') - (2 * (Nat.factorial n : ℤ) * s)
          = 2 * (Nat.factorial n : ℤ) * (s' - s) := by ring
      _ = 2 * (Nat.factorial n : ℤ) * ((m : ℤ) * k) := by rw [hk]
      _ = 2 * (m : ℤ) * ((Nat.factorial n : ℤ) * k) := by ring
  exact zpow_eq_zpow_iff_modEq.mpr
    (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx2m)))

end Cslib.Crypto.Protocols.ThresholdRSA
