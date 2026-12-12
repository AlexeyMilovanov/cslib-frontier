/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.InvariantTheory.NoetherMolien.ClassicalReps
public import CslibFrontier.Foundations.Algebra.InvariantTheory.NoetherMolien.Molien
public import CslibFrontier.Foundations.Algebra.InvariantTheory.NoetherMolien.NoetherBound
public import CslibFrontier.Foundations.Algebra.InvariantTheory.NoetherMolien.RichmanChasm
public import CslibFrontier.Foundations.Algebra.InvariantTheory.NoetherMolien.RichmanLift
public import CslibFrontier.Foundations.Algebra.InvariantTheory.NoetherMolien.SymmetricDiscriminant
public import CslibFrontier.Init

/-!
# Emmy Noether's Degree Bound, Richman's Modular Chasm, and Molien's Hilbert-Series Theorem

Umbrella module re-exporting finite-group polynomial invariant theory strictly over pure algebra
(without `Real` or `Complex`) across six cohesive submodules under
`CslibFrontier/Foundations/Algebra/InvariantTheory/NoetherMolien/`:

1. `CslibFrontier/Foundations/Algebra/InvariantTheory/NoetherMolien/SymmetricDiscriminant.lean`:
   all-`CommRing` symmetric polynomials, weighted degree conservation under `esymmAlgEquiv`, and
   the universal Hankel determinant formula for `discriminantPoly`.
2. `CslibFrontier/Foundations/Algebra/InvariantTheory/NoetherMolien/NoetherBound.lean`:
   matrix-induced polynomial actions `polyAct`, `invariantSubalgebra`, `homogInvariants`,
   `reynoldsOp` / `IsReynoldsProjection`, and Emmy Noether's (1915/1916) `≤ |G|` degree bound and
   finite-generation theorem.
3. `CslibFrontier/Foundations/Algebra/InvariantTheory/NoetherMolien/RichmanLift.lean`:
   D. R. Richman's unipotent `m`-copy representation `richmanRep`, `richmanInvariant`, binomial
   block-lift injectivity, and the modular degree constraint `richman_invariant_ydeg_le_xdeg`.
4. `CslibFrontier/Foundations/Algebra/InvariantTheory/NoetherMolien/RichmanChasm.lean`:
   Richman's (1990/1996) modular Noether chasm (`richman_modular_noether_chasm`), Campbell–Hughes's
   (1997) exact `m = 2` transition identity (`richmanInvariant_two_eq`), and the `(2, 2)` degree
   lower bound (`richman_charTwo_two_not_adjoin_lt_two`).
5. `CslibFrontier/Foundations/Algebra/InvariantTheory/NoetherMolien/Molien.lean`:
   T. Molien's (1897) Hilbert-series theorem (`molien_hilbert_series`) and its `K`-valued
   positive-characteristic trace identity (`molien_hilbert_series_of_card_ne_zero`).
6. `CslibFrontier/Foundations/Algebra/InvariantTheory/NoetherMolien/ClassicalReps.lean`:
   classical `S_n`, `A_n`, and cyclic diagonal `C_m` representations (`permRep`, `altRep`,
   `cyclicDiagRep`) and their exact homogeneous-invariant dimension formulas.

## Main results

See the six submodules above for all definitions and headline theorems in
`Cslib.Algebra.InvariantTheory`.

## Implementation notes

This module is a pure `public import` umbrella; every declaration lives in its corresponding
submodule under `NoetherMolien/` and preserves the `assert_not_exists Real` and
`assert_not_exists Complex` guards.
-/

public section

assert_not_exists Real
assert_not_exists Complex
