/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PeresBlockMoments.ChainCrossing
public import CslibFrontier.Foundations.BooleanAnalysis.PeresBlockMoments.SparseKhintchine
public import CslibFrontier.Foundations.BooleanAnalysis.PeresBlockMoments.VarianceMoments

/-!
# Peres block moments and exact chain-crossing identities

Umbrella module re-exporting the block-partition identities and moment bounds underlying the exact
constant in Peres's theorem for linear threshold functions [Peres][Peres2004],
[O'Donnell, Section 5.5][ODonnell2014].

## Main definitions

* `Cslib.BitString.blockSum`, `Cslib.BitString.binomWeight`, `Cslib.BitString.blockMidSum`,
  `Cslib.BitString.blockPairDiff`, `Cslib.BitString.blockPairDiffSqSum`,
  `Cslib.BitString.chainCrossingProb`.

## Main results

* `Cslib.BitString.binomWeight_le_succ`, `Cslib.BitString.binomWeight_mid_eq_centralBinom`,
  `Cslib.BitString.noiseSensitivity_inv_eq_abel_sum`,
  `Cslib.BitString.chainCrossingProb_eq_expect_rademacher`,
  `Cslib.BitString.centralBinom_div_four_pow_lt_inv_sqrt`,
  `Cslib.BitString.choose_half_div_two_pow_lt_sqrt`,
  `Cslib.BitString.binomWeight_le_mid_mul_exp`, `Cslib.BitString.binomWeight_mid_lt_sqrt`:
  binomial-weight monotonicity and central normalization, exact chain-crossing Abel summation,
  pair-swap Rademacher symmetrization, and Wallis / Gaussian-tail binomial bounds
  (from `PeresBlockMoments.ChainCrossing`).
* `Cslib.BitString.exp_neg_mul_sq_div_two_le_one_sub_mul_one_sub_cos`,
  `Cslib.BitString.expect_blockSum_sq`,
  `Cslib.BitString.expect_abs_blockSum_le`, `Cslib.BitString.expect_blockMidSum_le`,
  `Cslib.BitString.expect_abs_blockSum_mul_le`, `Cslib.BitString.le_expect_blockPairDiffSqSum`:
  Huygens–Cusa exponential cosine inequality, second moment, sparse Khintchine bounds, and
  pairwise negative correlation (from `PeresBlockMoments.SparseKhintchine`).
* `Cslib.BitString.variance_blockPairDiffSqSum_le`,
  `Cslib.BitString.expect_sum_blockPairDiff_pow_three_le`:
  symmetric Efron–Stein variance bound ([EfronStein1981], [Steele1986]) and third-moment bound
  (from `PeresBlockMoments.VarianceMoments`).

## Implementation notes

The development is split along its three natural mathematical stages—chain-crossing and binomial
bounds (`ChainCrossing`), Fourier/Khintchine moment bounds (`SparseKhintchine`), and Efron–Stein
variance and third-moment estimates (`VarianceMoments`)—so each sub-module carries only the
analytic and probabilistic imports it needs while this umbrella module preserves the single-import
entry point.

## References

* [B. Efron, C. Stein, *The Jackknife Estimate of Variance*][EfronStein1981]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [Y. Peres, *Noise stability of weighted majority*][Peres2004]
* [J. M. Steele, *An Efron-Stein Inequality for Nonsymmetric Statistics*][Steele1986]
-/
