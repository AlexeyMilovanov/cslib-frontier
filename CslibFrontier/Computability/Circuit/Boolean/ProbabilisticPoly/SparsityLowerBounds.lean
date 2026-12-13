/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.AndLowerBound
public import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.DisjCompLowerBounds
public import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.CompPmOne
public import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.MajorityLowerBound

/-!
# Sparsity lower bounds for probabilistic polynomials over commutative rings

Umbrella module re-exporting core unconditional sparsity lower bounds and basis-separation results
from Josh Alman, Arkadev Chattopadhyay, and R. Ryan Williams, *Sparsity Lower Bounds for
Probabilistic Polynomials*, ITCS 2025 [AlmanChattopadhyayWilliams2025] (LIPIcs Vol. 325, Article
No. 3, pp. 3:1–3:25, https://doi.org/10.4230/LIPIcs.ITCS.2025.3), together with Razborov–Smolensky
degree-to-sparsity compression over every prime-characteristic ring
([Razborov1987], [Smolensky1987]):

* `SparsityLowerBounds.Basic`: Boolean basis encodings `encodeBit`/`encodeBits`, `ProbPoly`, its
  sparsity/degree/error predicates, and the target Boolean functions `andBool`, `disjBool`, and
  `compBool`.
* `SparsityLowerBounds.AndLowerBound`: basis-independent `AND_m` sparsity–degree–error lower bounds
  (ITCS 2025, Theorems 3 & 16).
* `SparsityLowerBounds.DisjCompLowerBounds`: degree-free exponential sparsity–error lower bounds for
  `DISJ_n` and `COMP_n` over `{0, b}` (ITCS 2025, Theorems 4 & 5).
* `SparsityLowerBounds.CompPmOne`: `{-1, 1}`-basis probabilistic polynomial upper bound for
  `COMP_n` under the corrected hypothesis `IsUnit (2 : R)` (ITCS 2025, Theorem 7, where the paper
  states characteristic `≠ 2`) and the sharp `1 / 4` integer obstruction over `ℤ`.
* `SparsityLowerBounds.MajorityLowerBound`: Razborov–Smolensky sparsity-to-degree compression,
  generic `Ω(2 ^ ℓ)` sparsity lower bound from degree-`≤ ℓ * (p - 1)` inapproximability
  (`Ω(2 ^ d)` for `p = 2`), and unconditional `2 ^ Ω(√n / p)` sparsity lower bound for
  `majority n` over every prime-characteristic field.

## Main definitions

* `Cslib.Circuits.Boolean.ProbabilisticPoly.encodeBit`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.encodeBits`: Boolean encoding into any basis `{a, b}`
  of a commutative ring.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly`: finite probability distribution over
  multivariate polynomials `MvPolynomial σ R`, with predicates `ProbPoly.SparsityLe`,
  `ProbPoly.DegreeLe`, `ProbPoly.errorProb`, and `ProbPoly.ComputesWithError`.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.andBool`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.disjBool`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.compBool`: `AND_m`, `DISJ_n`, and `COMP_n`.

## Main results

* `Cslib.Circuits.Boolean.ProbabilisticPoly.andBool_sparsity_degree_error_tradeoff`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.andBool_degree_error_lb`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.not_exists_probPoly_andBool`: basis-independent `AND_m`
  sparsity–degree–error lower bounds (ITCS 2025, Theorems 3 & 16).
* `Cslib.Circuits.Boolean.ProbabilisticPoly.disjBool_sparsity_error_tradeoff`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.not_exists_probPoly_disjBool`: degree-free `DISJ_n`
  sparsity–error lower bounds (ITCS 2025, Theorem 4).
* `Cslib.Circuits.Boolean.ProbabilisticPoly.compBool_sparsity_error_tradeoff`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.not_exists_probPoly_compBool`: degree-free `COMP_n`
  sparsity–error lower bounds (ITCS 2025, Theorem 5).
* `Cslib.Circuits.Boolean.ProbabilisticPoly.exists_probPoly_compBool_pmOne`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.exists_poly_probPoly_compBool_pmOne`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.compBool_two_int_pmOne_error_ge_quarter`: basis
  sensitivity of `COMP_n` over `{-1, 1}` vs `{0, 1}` (ITCS 2025, Theorem 7).
* `Cslib.Circuits.Boolean.ProbabilisticPoly.exists_lowDegree_approx_of_probPoly_sparsity`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.sparsity_ge_of_lowDegree_inapprox`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.majority_probPoly_sparsity_tradeoff`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.majority_probPoly_sparsity_exp_lb`: generic
  degree-to-sparsity lower bound and unconditional `2 ^ Ω(√n / p)` sparsity lower bound for
  `majority n`.

## Implementation notes

* Shared subcube restriction, combinatorial, and asymptotic-parameter lemmas live in
  `SparsityLowerBounds.SubcubeMethod`, imported privately by `AndLowerBound` and
  `DisjCompLowerBounds` so internal proof helpers do not pollute the public umbrella exports.
* Every downstream module importing `SparsityLowerBounds` receives the exact same public namespace
  `Cslib.Circuits.Boolean.ProbabilisticPoly` as before the split.

## References

* [J. Alman, A. Chattopadhyay, and R. R. Williams, *Sparsity Lower Bounds for Probabilistic
  Polynomials*][AlmanChattopadhyayWilliams2025]
* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/
