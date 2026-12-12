/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.AdaptiveTree
public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.Asymptotic
public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.FiniteBound
public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.PolishCounting
public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.SiblingClean
public import CslibFrontier.Init

/-!
# Komargodski–Raz exponentially small correlation for De Morgan formulas

This umbrella module re-exports the five submodules formalizing the Komargodski–Raz exponentially
small average-case correlation lower bound for De Morgan formulas [KomargodskiRaz2013] on the
Kane–Williams parity-block function `kaneWilliamsB` [KaneWilliams2016], using purely finite
combinatorics and two elementary finite-tree supermartingales (without `MeasureTheory` or
Azuma–Hoeffding filtrations):

* `CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.SiblingClean`:
  single-variable restriction (`DMFormula.restrictSimplify`), inductive sibling-cleanliness
  (`DMFormula.IsSiblingClean`), computable sibling cleaning (`DMFormula.siblingClean`), and the
  pointwise truncated Subbotovskaya drop lemma (`DMFormula.min_drop_false_add_true_ge`)
  [Subbotovskaya1961].
* `CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.PolishCounting`:
  prefix-free Polish bitstring encoding and counting bound (`card_dmFormula_eval_le`) for
  `k`-variable `DMFormula` formulas of leaf size at most `L`.
* `CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.AdaptiveTree`:
  finite adaptive heavy-variable restriction expectation (`AdaptiveShrinkage.adaptiveExpect`),
  path state invariant (`AdaptiveShrinkage.AdaptiveStateInv`), exact uniformity under uniform
  completion (`AdaptiveShrinkage.adaptiveExpect_finishUniform`), the shrinkage supermartingale
  (`AdaptiveShrinkage.adaptiveExpect_shrinkPot_le`), and the block-survival convexity
  supermartingale (`AdaptiveShrinkage.adaptiveExpect_blockPot_le`).
* `CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.FiniteBound`:
  formula block projection, cylinder decomposition, small-bias Johnson list-decoding, and the
  explicit-parameter correlation bound (`card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage`).
* `CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.Asymptotic`:
  asymptotic parameter verification and the canonical `Formula signature` correlation headlines
  (`card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr` and
  `exists_kaneWilliamsRows_card_agree_lt_of_formula_leafSize_lt_exp_corr`)
  [AlonGoldreichHastadPeralta1992], [KomargodskiRaz2013].

## Implementation notes

* Keeping each mathematical layer in its own submodule isolates pure Boolean-formula combinatorics
  (`SiblingClean`, `PolishCounting`) from real-analysis supermartingale bounds (`AdaptiveTree`),
  Kane–Williams/small-bias correlation plumbing (`FiniteBound`), and asymptotic threshold
  verification (`Asymptotic`), while this umbrella preserves a single import path for downstream
  clients.

## References

* [AlonGoldreichHastadPeralta1992]
* [KaneWilliams2016]
* [KomargodskiRaz2013]
* [Subbotovskaya1961]
-/
