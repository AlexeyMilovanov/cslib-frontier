/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ResXorSimulation

/-! # Collected results: semantic resolution over parities -/

register_result "semantic-res-xor-simulation" where
  title := "Alekseev et al.: semantic ΣΠΣ polynomial calculus simulates semantic Res(⊕) line by \
    line"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Theorem 2.3",
      locator := "ECCC TR26-316, semantic Res(⊕) in Section 2.2 (pp. 16–17), Theorem 2.3 and its \
        proof (pp. 18–19)" }
  ]
  theorems := [
    Cslib.Logic.PL.ResLin.IsSemanticXorRefutation.exists_sigmaPiSigma
  ]
  corollaries := [
    Cslib.Logic.PL.ResLin.IsSemanticXorRefutation.isSemanticRefutation_toPiSigma,
    Cslib.Logic.PL.ResLin.LinClause.exists_subset_card_le,
    Cslib.Logic.PL.ResLin.IsProof.isSemanticXorRefutation,
    Cslib.Logic.PL.ResLin.RefutableInSize.exists_isSemanticXorRefutation
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by reviewer-jetski-a29a-13429-r2 at \
    22515a9fdc of the 10 November 2026 release of ECCC TR26-316 (SHA-256 \
    22df9fe9576edb899510e109d43515d7b0ff282b8e1c7bd5283c8ed683dcab60), checking Section 2 and \
    Section 2.1 (printed pp. 14–16), Section 2.2 (pp. 16–17) and Theorem 2.3 with its proof \
    (pp. 18–19), and opening IsSemanticXorRefutation, IsSemanticRefutation, LinEq, LinClause, \
    IsProof, SigmaPiSigma and productTerms, in \
    https://github.com/cslib-community/cslib-frontier/pull/13429#issuecomment-7574334028. The \
    source is a preprint that is not peer reviewed."
  scope := "Over ZMod 2. A linear clause is ResLin.LinClause V (ZMod 2), a finite set of equations \
    const + Σ coeff v · x_v = 0 read as a disjunction. A semantic Res(⊕) refutation of a CNF φ \
    with L lines (ResLin.IsSemanticXorRefutation) is an IsSemanticRefutation from the satisfying \
    sets of the clauses of φ whose L lines are the satisfying sets of linear clauses. An axiom \
    line need only have the satisfying assignments of a clause of φ, and a tautology may appear \
    anywhere; both only enlarge the set of refutations. Theorem 2.3: on a finite set of n \
    variables, there is a semantic ΣΠΣ refutation π of the clause polynomials of φ (the zero sets \
    of evalCubeHom applied to CNF.toBoolPolys) with L lines and (productTerms π).ncard ≤ L, every \
    line of which is the empty sum 0 or a single product of at most n affine forms. The source \
    states the size as ΣΠΣ-size O(n L), counting distinct rooted subcircuits; circuits are not \
    modelled, and \
    the per-line shape is what that count rests on. The source assumes n ≥ 1, which is not \
    needed. Corollaries: the plain line-by-line translation (one product per clause, without \
    reducing to n equations), the reduction of a linear clause that is not a tautology to an \
    equivalent subclause of at most n equations, and the passage from syntactic Res(⊕) \
    (ResLin.IsProof over ZMod 2, with syntactic weakening and linear combinations) to semantic \
    Res(⊕) with the same number of lines. Not claimed: Itsykson and Sokolov's simulation of \
    semantic Res(⊕) by syntactic Res(⊕) in size 3 S, and the line lower bound for the bit \
    pigeonhole principle from Theorem 3.2."
