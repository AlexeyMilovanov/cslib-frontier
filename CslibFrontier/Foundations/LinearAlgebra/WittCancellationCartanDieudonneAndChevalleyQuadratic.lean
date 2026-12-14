/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.WittQuadratic.Basic
public import CslibFrontier.Foundations.LinearAlgebra.WittQuadratic.CartanDieudonne
public import CslibFrontier.Foundations.LinearAlgebra.WittQuadratic.ChevalleyDickson
public import CslibFrontier.Foundations.LinearAlgebra.WittQuadratic.Hyperbolic
public import CslibFrontier.Foundations.LinearAlgebra.WittQuadratic.SylvesterInertia
public import CslibFrontier.Foundations.LinearAlgebra.WittQuadratic.WittExtension
public import CslibFrontier.Init

/-!
# Witt Cancellation, Cartan–Dieudonné Reflections, Sylvester Inertia, and Chevalley Quadratic Forms

Umbrella re-export module for the pure-Mathlib, strictly zero-`Real` and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) formalization of four foundational pillars
of quadratic-form theory and orthogonal groups over arbitrary fields of characteristic `≠ 2`,
arbitrary linearly ordered fields, and odd finite fields:

1. **Symmetric Pairings, Householder Reflections, & E. Witt's (1937) Theorems:**
   * `CslibFrontier/Foundations/LinearAlgebra/WittQuadratic/Basic.lean`: symmetric pairings
     (`symmPair`), quadratic forms (`symmQuad`), matrix congruence (`IsMatCongruent`),
     block-diagonal direct sums (`matBlockDiag`), orthogonal complements (`orthCompl`),
     Householder reflections (`householderRefl`, `householderRefl_spec`,
     `householderRefl_exchange`), and orthogonal diagonalization (`exists_isMatCongruent_diagonal`).
   * `CslibFrontier/Foundations/LinearAlgebra/WittQuadratic/WittExtension.lean`: block Witt
     cancellation even for singular `C, A, B` (`witt_cancellation`, `witt_cancellation_fromBlocks`)
     and global isometric extension from arbitrary subspaces (`witt_isometric_extension`).
   * `CslibFrontier/Foundations/LinearAlgebra/WittQuadratic/Hyperbolic.lean`: hyperbolic sums
     (`hyperbolicSum`, `hyperbolicSum_spec`), Witt index (`wittIndex`), and unique
     hyperbolic-plane-plus-anisotropic splitting (`witt_hyperbolic_decomposition`,
     `witt_hyperbolic_uniqueness`).
2. **É. Cartan (1938) & J. Dieudonné's (1948) `≤ n` Householder Reflection Theorem:**
   * `CslibFrontier/Foundations/LinearAlgebra/WittQuadratic/CartanDieudonne.lean`: factorization
     of every orthogonal matrix `Gᵀ A G = A` into `k ≤ n` Householder reflections with
     `G.det = (-1)^k` (covering the unipotent Siegel case over `𝔽_3`), plus sharpness at `-1`
     (`cartan_dieudonne_reflections`, `cartan_dieudonne_neg_one_sharp`).
3. **All-Ordered-Field Sylvester (1852) Law of Inertia:**
   * `CslibFrontier/Foundations/LinearAlgebra/WittQuadratic/SylvesterInertia.lean`: matrix inertia
     (`posInertia`, `negInertia`, `sylvester_law_of_inertia`), Euclidean congruence classification
     (`isMatCongruent_iff_inertia_of_pos_isSquare`), and explicit `ℚ` and infinitesimal-hyperbolic
     witnesses (`rat_noncongruent_witness_and_infinitesimal_inertia`).
4. **C. Chevalley (1935) / L. E. Dickson (1901) Odd-Finite-Field Quadratic Forms:**
   * `CslibFrontier/Foundations/LinearAlgebra/WittQuadratic/ChevalleyDickson.lean`: isotropy for
     `n ≥ 3` and binary anisotropy (`chevalley_exists_isotropic_and_binary_anisotropic`),
     determinant-square congruence classification (`chevalley_dickson_isMatCongruent_iff`), and
     exact quadric zero counts and Witt indices (`card_symmQuad_eq_zero_finiteField`).

## Implementation notes

This umbrella module publicly re-exports all six submodules under
`CslibFrontier/Foundations/LinearAlgebra/WittQuadratic/` in the
`Cslib.LinearAlgebra.WittAndCartanDieudonne` namespace so existing callers importing
`CslibFrontier.Foundations.LinearAlgebra.WittCancellationCartanDieudonneAndChevalleyQuadratic`
retain full API compatibility without importing `Real` or `Complex`.
-/

public section

assert_not_exists Real
assert_not_exists Complex
