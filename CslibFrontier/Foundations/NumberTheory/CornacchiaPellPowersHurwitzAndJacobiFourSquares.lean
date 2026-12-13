/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.CornacchiaPellPowersHurwitzAndJacobiFourSquares.Cornacchia
public import CslibFrontier.Foundations.NumberTheory.CornacchiaPellPowersHurwitzAndJacobiFourSquares.HurwitzQuaternions
public import CslibFrontier.Foundations.NumberTheory.CornacchiaPellPowersHurwitzAndJacobiFourSquares.JacobiFourSquares
public import CslibFrontier.Foundations.NumberTheory.CornacchiaPellPowersHurwitzAndJacobiFourSquares.PellPowers

/-!
# Cornacchia's Algorithm, Pell Cyclic Powers, Hurwitz Quaternions, and Jacobi's Four-Square Theorem

Umbrella re-export module for the computable (`0` `noncomputable` public definitions), zero-`Real`,
zero-`Complex` formalization of three classical pillars of Diophantine and algorithmic number
theory:

1. **`Cornacchia`:** Computable Euclidean-descent solver `cornacchia`, complete `iff`
   characterization for every prime `p` and `1 ≤ d < p` via pure-`ℕ` continuants (G. Cornacchia
   1908; A. Nitaj 1995), unconditional success and exact congruence/uniqueness theorems for
   `d ∈ {1, 2, 3}` (Fermat, Euler), and the class-number-`2` counterexample at `(p, d) = (7, 5)`.
2. **`PellPowers`:** Exact cyclic generation of all positive solutions to Pell's equation
   `x² - D y² = 1` by formal powers `pellPow` from the minimal positive fundamental solution for
   every non-square `D : ℕ` (J.-L. Lagrange 1768), together with the positive-square obstruction
   `not_exists_pell_pos_of_isSquare`.
3. **`HurwitzQuaternions` & `JacobiFourSquares` (using `HurwitzModPrime` internally):**
   Doubled-coordinate Hurwitz integer quaternion ring (`HurwitzQuat`), norm-Euclidean left
   division, enumeration of all `24` Hurwitz units (A. Hurwitz 1896), explicit `M₂(ZMod p)`
   representation giving `p + 1` norm-`p` left ideals for odd primes `p`, and C. G. J. Jacobi's
   (1829) exact formula `r₄(n) = 8 ∑_{d ∣ n, ¬ 4 ∣ d} d` with odd, even, and
   coprime-multiplicativity corollaries (for qualitative four-square existence, Mathlib provides
   `Nat.sum_four_squares`).

## Main definitions

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchiaLoop`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchiaStep`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.pellPow`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.HurwitzQuat`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.instRingHurwitzQuat`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzNorm`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzUnits`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareReps`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount`.

## Main results

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_sound`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_iff`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchiaStep_spec_of_le_three`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_seven_five_counterexample`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.prime_eq_sq_add_sq_iff_and_unique`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.prime_eq_sq_add_two_mul_sq_iff_and_unique`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.prime_eq_sq_add_three_mul_sq_iff_and_unique`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.existsUnique_pell_fundamental_and_powers`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.not_exists_pell_pos_of_isSquare`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzQuat_ring_spec`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzNorm_mul`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzQuat_left_div`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.card_hurwitzUnits_and_mem`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.mem_fourSquareReps_iff`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_zero`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.jacobi_fourSquareCount`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_odd`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_two_pow_mul_odd`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_coprime_mul`.

## Implementation notes

Each mathematical component lives in its own sub-module under
`CslibFrontier/Foundations/NumberTheory/CornacchiaPellPowersHurwitzAndJacobiFourSquares/`.
`HurwitzModPrime` is imported privately by `JacobiFourSquares` so the umbrella's public import
closure remains free of `Real`, `Complex`, and matrix-algebra dependencies.

## References

* G. Cornacchia, *Su di un metodo per la risoluzione in numeri interi dell'equazione
  `∑_{h=0}^n C_h x^{n-h} y^h = P`*, Giorn. Mat. Battaglini **46** (1908), 33–90.
* A. Nitaj, *L'algorithme de Cornacchia*, Expo. Math. **13** (1995), no. 4, 358–365.
* J.-L. Lagrange, *Solution d'un problème d'arithmétique*, Mélanges Philos. Math. Soc. Roy. Turin
  **4** (1766–1769, publ. 1773), Œuvres de Lagrange, Vol. 1, 671–731.
* A. Hurwitz, *Ueber die Zahlentheorie der Quaternionen*, Nachr. Ges. Wiss. Göttingen Math.-Phys.
  Kl. (1896), 313–340.
* C. G. J. Jacobi, *Fundamenta Nova Theoriae Functionum Ellipticarum*, Borntraeger, Königsberg,
  1829, §§40, 65–66.
-/
