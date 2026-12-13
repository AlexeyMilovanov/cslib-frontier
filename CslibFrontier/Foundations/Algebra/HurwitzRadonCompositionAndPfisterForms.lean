/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.HurwitzRadon.Basic
public import CslibFrontier.Foundations.Algebra.HurwitzRadon.RadonHurwitz
public import CslibFrontier.Foundations.Algebra.HurwitzRadon.PfisterForms
public import CslibFrontier.Foundations.Algebra.HurwitzRadon.Stufe

/-!
# Hurwitz–Radon Sum-of-Squares Composition Theorems and Pfister Multiplicative Forms & Stufe

Umbrella re-export module for the strictly zero-`Real`, zero-`Complex` (`assert_not_exists Real`
and `assert_not_exists Complex`), zero-`noncomputable` formalization of Hurwitz–Radon sum-of-squares
composition theorems, Pfister multiplicative forms, and field Stufe, organized into four focused
submodules under `CslibFrontier.Foundations.Algebra.HurwitzRadon`:

* `HurwitzRadon.Basic`: `HasSumSqComposition`, the `Prop`-valued structure `IsHurwitzSystem` (with
  ring-homomorphism base change `IsHurwitzSystem.map`), computable `2`-adic arithmetic
  (`twoValStripAux`, `twoValStrip`, `radonHurwitzNum`, `hurwitzMinExp`, `radonHurwitzNum_spec`),
  Hurwitz's (1898) matrix-system characterization (`hasSumSqComposition_of_isHurwitzSystem`,
  `hasSumSqComposition_iff_isHurwitzSystem`), and constructive integer Kronecker realizations
  (`exists_int_isHurwitzSystem`, `hasSumSqComposition_of_le_radonHurwitzNum`).
* `HurwitzRadon.RadonHurwitz`: period-`4` signed-form Bott clock without Clifford algebras,
  complete odd-characteristic Radon–Hurwitz equivalence (`radon_hurwitz_composition_iff`),
  Hurwitz's `1, 2, 4, 8` theorem (`hurwitz_sum_of_squares_iff`), and the characteristic-`2`
  universal composition contrast and `(3, 2)` detector (`hasSumSqComposition_charTwo_and_detector`).
* `HurwitzRadon.PfisterForms`: Pfister's (1965) all-characteristic `2 ^ m × 2 ^ m` orthogonal
  similitude (`pfister_orthogonal_similitude`), `2 ^ m`-square product closure
  (`pfister_two_pow_sum_sq_mul`), sharp `16`-square rational-vs-bilinear separation
  (`sixteen_squares_rational_not_bilinear`), and general `m`-fold Pfister forms (`pfisterWeight`,
  `pfisterEval`, `pfister_form_mul_and_universal`).
* `HurwitzRadon.Stufe`: `IsNegOneSumOfSquares`, Pfister's (1965) power-of-`2` Stufe theorem
  (`pfister_stufe_eq_two_pow`), finite-field Stufe classification
  (`stufe_finiteField_classification`), linearly ordered / `ℚ` infinite Stufe
  (`not_exists_isNegOneSumOfSquares_ordered_and_rat`), and the computable Stufe-`4` field
  `ℚ(√(-7))` (`RatSqrtNegSeven`, `instFieldRatSqrtNegSeven`, `ratSqrtNegSeven_field_laws`,
  `stufe_ratSqrtNegSeven_eq_four`).

## Main definitions

* `Cslib.Algebra.HurwitzRadonPfister.HasSumSqComposition`,
  `Cslib.Algebra.HurwitzRadonPfister.IsHurwitzSystem`,
  `Cslib.Algebra.HurwitzRadonPfister.twoValStripAux`,
  `Cslib.Algebra.HurwitzRadonPfister.twoValStrip`,
  `Cslib.Algebra.HurwitzRadonPfister.radonHurwitzNum`,
  `Cslib.Algebra.HurwitzRadonPfister.hurwitzMinExp`.
* `Cslib.Algebra.HurwitzRadonPfister.pfisterWeight`,
  `Cslib.Algebra.HurwitzRadonPfister.pfisterEval`.
* `Cslib.Algebra.HurwitzRadonPfister.IsNegOneSumOfSquares`,
  `Cslib.Algebra.HurwitzRadonPfister.RatSqrtNegSeven`,
  `Cslib.Algebra.HurwitzRadonPfister.instFieldRatSqrtNegSeven`.

## Main results

* `Cslib.Algebra.HurwitzRadonPfister.radonHurwitzNum_spec`,
  `Cslib.Algebra.HurwitzRadonPfister.IsHurwitzSystem.map`,
  `Cslib.Algebra.HurwitzRadonPfister.hasSumSqComposition_of_isHurwitzSystem`,
  `Cslib.Algebra.HurwitzRadonPfister.hasSumSqComposition_iff_isHurwitzSystem`,
  `Cslib.Algebra.HurwitzRadonPfister.exists_int_isHurwitzSystem`,
  `Cslib.Algebra.HurwitzRadonPfister.hasSumSqComposition_of_le_radonHurwitzNum`.
* `Cslib.Algebra.HurwitzRadonPfister.radon_hurwitz_composition_iff`,
  `Cslib.Algebra.HurwitzRadonPfister.hurwitz_sum_of_squares_iff`,
  `Cslib.Algebra.HurwitzRadonPfister.hasSumSqComposition_charTwo_and_detector`.
* `Cslib.Algebra.HurwitzRadonPfister.pfister_orthogonal_similitude`,
  `Cslib.Algebra.HurwitzRadonPfister.pfister_two_pow_sum_sq_mul`,
  `Cslib.Algebra.HurwitzRadonPfister.sixteen_squares_rational_not_bilinear`,
  `Cslib.Algebra.HurwitzRadonPfister.pfister_form_mul_and_universal`.
* `Cslib.Algebra.HurwitzRadonPfister.pfister_stufe_eq_two_pow`,
  `Cslib.Algebra.HurwitzRadonPfister.stufe_finiteField_classification`,
  `Cslib.Algebra.HurwitzRadonPfister.not_exists_isNegOneSumOfSquares_ordered_and_rat`,
  `Cslib.Algebra.HurwitzRadonPfister.ratSqrtNegSeven_field_laws`,
  `Cslib.Algebra.HurwitzRadonPfister.stufe_ratSqrtNegSeven_eq_four`.

## Implementation notes

* All public declarations live in namespace `Cslib.Algebra.HurwitzRadonPfister`, so existing
  clients importing this umbrella module continue to resolve every name unchanged while new
  clients may import any individual submodule directly with minimal transitive dependencies.

## References

* A. Hurwitz, *Über die Komposition der quadratischen Formen von beliebig vielen Variabeln*,
  Nachr. Königl. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1898), 309–316.
* J. Radon, *Lineare Scharen orthogonaler Matrizen*, Abh. Math. Sem. Univ. Hamburg 1 (1922),
  1–14.
* A. Hurwitz, *Über die Komposition der quadratischen Formen*, Math. Ann. 88 (1923), 1–25.
* A. Pfister, *Zur Darstellung von `-1` als Summe von Quadraten in einem Körper*,
  J. London Math. Soc. 40 (1965), 159–165.
* A. Pfister, *Multiplikative quadratische Formen*, Arch. Math. (Basel) 16 (1965), 363–370.
* D. B. Shapiro, *Compositions of Quadratic Forms*, de Gruyter Expositions in Mathematics 33,
  Walter de Gruyter, 2000 (Ch. 1); T. Y. Lam, *Introduction to Quadratic Forms over Fields*,
  Graduate Studies in Mathematics 67, Amer. Math. Soc., 2005 (Ch. V §5, Ch. X, Ch. XI).
-/

assert_not_exists Real
assert_not_exists Complex
