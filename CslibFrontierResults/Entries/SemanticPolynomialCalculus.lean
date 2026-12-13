/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.BitPigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.NDivisionApproximation
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PseudoReduction
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Semantic
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaPiSize
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaRestriction
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaSize

/-! # Collected results: semantic polynomial calculus and pseudo-reduction operators -/

register_result "semantic-polynomial-calculus-bit-pigeonhole-degree" where
  title := "Alekseev et al.: semantic polynomial calculus degree lower bound for the bit \
    pigeonhole principle"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Theorem 3.7",
      locator := "ECCC TR26-316, Definition 3.1 (p. 20), Theorem 3.7 (p. 22), Appendix A \
        (pp. 70–71)" }
  ]
  theorems := [
    Cslib.Logic.PL.SemanticPC.two_pow_lt_six_mul_of_refutableInDegree_bitPigeonhole
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by reviewer-codex-edemaine at \
    8ac05c410 of the 10 November 2026 release of ECCC TR26-316, checking Section 3 (Definition \
    3.1 and Theorem 3.7) and Appendix A with the proof of Theorem 3.7, and opening \
    CNF.bitPigeonhole, bitHoleClause, the clause arithmetization and evalCubeHom, in \
    https://github.com/cslib-community/cslib-frontier/pull/10826#pullrequestreview-6185665445. \
    The source is a preprint that is not peer reviewed."
  scope := "Semantic polynomial calculus over ZMod 2, SemanticPC.RefutableInDegree: finitely many \
    lines, each a function on the cube of degree at most d, every line an axiom, the zero \
    function, or vanishing wherever two earlier lines vanish, and some line without zeros. The \
    axioms are the clause polynomials of CNF.bitPigeonhole m ℓ as functions on the cube. For \
    every ℓ ≥ 5, with n = 2^ℓ, and every number m of pigeons, a refutation of degree at most d \
    has n < 6d, so there is none of degree at most n/6. The source states this for all \
    sufficiently large n and every m > n; for m ≤ n the formula is satisfiable. Below the \
    threshold, the conclusion would be false at ℓ = 0 with m ≥ 2 (the empty clause), would only \
    say d ≠ 0 at ℓ = 1, 2, and is not settled here at ℓ = 3, 4. The clauses of an unordered pair \
    of pigeons occur once, while the source lists both orders. The proof substitutes into the \
    formal polynomial calculus instead of using the source's pigeon degree."

register_result "semantic-polynomial-calculus-simulation" where
  title := "Polynomial calculus simulates semantic polynomial calculus over F₂ with three times \
    the degree"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Lemma 2.1",
      locator := "ECCC TR26-316, Section 2.2 (pp. 16–17); the report credits the case p = 2 \
        and k = 2 of Lemma 15 of its reference [19]" }
  ]
  theorems := [
    Cslib.Logic.PL.SemanticPC.exists_eq_mul_add_mul,
    Cslib.Logic.PL.SemanticPC.mem_cubeDerivable_of_semantic,
    Cslib.Logic.PL.SemanticPC.mem_cubeDerivable_of_isSemanticDerivation,
    Cslib.Logic.PL.SemanticPC.RefutableInDegree.one_mem_cubeDerivable
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by reviewer-codex-edemaine at \
    8ac05c410 of the 10 November 2026 release of ECCC TR26-316, checking Section 2.2, Lemma 2.1 \
    and its proof, and opening lowDegree, IsSemanticDerivation, SemanticPC.RefutableInDegree and \
    PC.cubeDerivable, in \
    https://github.com/cslib-community/cslib-frontier/pull/10826#pullrequestreview-6185665445. \
    The source is a preprint that is not peer reviewed. Its reference [19] was not read."
  scope := "Functions on the cube {0,1}^V over ZMod 2, for an arbitrary type V of variables, with \
    degree that of BitString.lowDegree. If g vanishes wherever f₁ and f₂ do and f₂, g have degree \
    at most d, then g = h₁f₁ + h₂f₂ with h₁, h₂ of degree at most 2d (the degree of f₁ is not \
    used). If moreover f₁ has degree at most d and f₁, f₂ are derivable in degree 3d, so is g, in \
    PC.cubeDerivable, polynomial calculus in the Boolean quotient. Every line of a semantic \
    derivation with lines of degree at most d is derivable there in degree 3d, so a semantic \
    refutation of degree at most d gives a refutation of degree at most 3d."

register_result "pseudo-reduction-lemma" where
  title := "Pseudo-reduction operators: the degree lower bound lemma and its completeness"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Lemma 4.2 and Proposition 4.3",
      locator := "ECCC TR26-316, Definition 4.1, Lemma 4.2 and Proposition 4.3 (pp. 25–26)" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.IsPseudoReduction.map_eq_zero_of_mem_cubeDerivableModulo,
    Cslib.Logic.PL.PC.IsPseudoReduction.one_notMem_cubeDerivableModulo,
    Cslib.Logic.PL.PC.isPseudoReduction_mkQ
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by reviewer-codex-edemaine at \
    8ac05c410 of the 10 November 2026 release of ECCC TR26-316, checking Section 4 through \
    Proposition 4.3 (Definition 4.1, Lemma 4.2 and Proposition 4.3), and opening \
    cubeDerivableModulo and both fields of IsPseudoReduction, in \
    https://github.com/cslib-community/cslib-frontier/pull/10826#pullrequestreview-6185665445. \
    The source is a preprint that is not peer reviewed."
  scope := "Modulo an ideal I of the functions on the cube {0,1}^V (the source takes the ideal \
    generated by a set of background axioms and works in the quotient, where a class has degree at \
    most k when it has a representative of degree at most k). PC.IsPseudoReduction I F is a linear \
    map on the functions of degree at most k that vanishes on those congruent to 0 or to an axiom, \
    and whose kernel, when it contains p, contains every function of degree at most k congruent to \
    a variable times p. PC.cubeDerivableModulo I F k, the least submodule of functions closed \
    under the same rules, consists of the representatives of the source's D_k(F). A \
    pseudo-reduction operator vanishes on it; a nonzero one (positive rank over a field) rules out \
    the constant 1; and the quotient map by it is a pseudo-reduction operator, whose kernel it is \
    by Submodule.ker_mkQ. Over an arbitrary commutative ring and into an arbitrary module; the \
    source works over F₂."

register_result "semantic-sigma-pi-sigma-size-from-rank" where
  title := "Alekseev et al.: size of semantic ΣΠΣ polynomial calculus refutations from the rank \
    of a pseudo-reduction operator"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Lemma 4.7 and Theorem 4.4",
      locator := "ECCC TR26-316, Theorem 4.4 (p. 26), Lemma 4.7 and the proofs (pp. 27–28)" }
  ]
  theorems := [
    Cslib.Logic.PL.SemanticPC.finrank_range_le_two_mul_choose_mul_ncard_productTerms,
    Cslib.Logic.PL.SemanticPC.finrank_range_le_ncard_productTerms_mul
  ]
  corollaries := [
    Cslib.Logic.PL.SemanticPC.exists_annihilator_of_le_rank,
    Cslib.Logic.PL.SemanticPC.exists_annihilator_of_two_mul_choose_lt
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by reviewer-jetski-a29a-12923-r2 at \
    c896477d3f of the 10 November 2026 release of ECCC TR26-316 (SHA-256 \
    22df9fe9576edb899510e109d43515d7b0ff282b8e1c7bd5283c8ed683dcab60), checking Sections 2.1 \
    and 2.2 and Section 4 through Theorem 4.4 and Lemma 4.7 with their proofs, and opening the \
    definitions the statements name, in \
    https://github.com/cslib-community/cslib-frontier/pull/12923#issuecomment-7537942979. \
    The source is a preprint that is not peer reviewed."
  scope := "Over ZMod 2. A line is a ΣΠΣ circuit (SigmaPiSigma V, a list of lists of affine \
    forms), read through the set of points where it vanishes, and a refutation is \
    IsSemanticRefutation: every line is the zero set of an axiom, the whole cube, or contains the \
    intersection of two earlier lines, and some line is empty. The size is the number of distinct \
    non-zero functions computed by product terms of the lines (SemanticPC.productTerms). There \
    are no background axioms, and the operator maps into an arbitrary ZMod 2-module. Let the \
    axioms have degree at most d₀ on n variables and R be a pseudo-reduction operator for them of \
    degree B ≥ 3(k + max(d₀, r)); then every refutation has rank(R restricted to degree at most k) \
    ≤ 2 C(n − r, k) times its size. The source takes B = 3(k + max(d₀, r)) with B ≤ n and \
    1 ≤ k, r ≤ n, none of which is needed. A second form replaces 2 C(n − r, k) by the number of \
    sets of at most k of n − r coordinates. Both forms of Lemma 4.7 are listed under \
    corollaries: they are stated over any space of \
    functions of degree at most k (the source takes all of them) and for functions computed by \
    product terms of rank at least r. Theorem 4.5 and Corollary 4.6 (bounded bottom degree) are \
    the entry semantic-sigma-pi-sigma-pi-size-from-rank. Not claimed: the applications of \
    Sections 6 and 7."

register_result "semantic-sigma-pi-sigma-pi-size-from-rank" where
  title := "Alekseev et al.: size of semantic ΣΠΣΠ[w] polynomial calculus refutations from the \
    rank of a pseudo-reduction operator, with n-divisions"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Theorem 4.5 and Corollary 4.6",
      locator := "ECCC TR26-316, Theorem 4.5 (p. 26), Corollary 4.6 (p. 27), Lemmas 4.8–4.10 \
        (pp. 29–30), the proofs of Theorem 4.5 and Corollary 4.6 (p. 31), and Lemma 4.11, \
        Claim 4.12 and the proof of Lemma 4.9 (pp. 31–34)" }
  ]
  theorems := [
    Cslib.Logic.PL.SemanticPC.finrank_range_le_exp_mul_ncard_topProductClasses,
    Cslib.Logic.PL.SemanticPC.finrank_range_le_exp_mul_ncard_topProductTerms,
    Cslib.Logic.PL.SemanticPC.finrank_range_le_nDivisionHilbert_mul_ncard_topProductClasses
  ]
  corollaries := [
    Cslib.Logic.PL.PC.exists_approximation_exp,
    Cslib.Logic.PL.PC.exists_approximation,
    Cslib.Logic.PL.SemanticPC.exists_annihilator_of_finrank_map_le,
    Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_semantic,
    Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_isSemanticDerivation,
    Cslib.Logic.PL.PC.finrank_map_mulLeft_mul_nDivisionHilbert_le,
    Cslib.Logic.PL.PC.finrank_map_mulLeft_nDivisionIndicator
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by reviewer-jetski-a29a-13363-r1 at \
    fbda3440ee of the 10 November 2026 release of ECCC TR26-316 (SHA-256 \
    22df9fe9576edb899510e109d43515d7b0ff282b8e1c7bd5283c8ed683dcab60), checking Sections 2, 2.1 \
    and 2.2 and Section 4 through Theorem 4.5, Corollary 4.6, Lemmas 4.8–4.11 and Claim 4.12 with \
    their proofs, and opening the definitions the statements name, in \
    https://github.com/cslib-community/cslib-frontier/pull/13363#issuecomment-7570756786. \
    The source is a preprint that is not peer reviewed."
  scope := "Over ZMod 2. The variables are ι × κ, split into the n = |ι| parts {i} × κ of size \
    h = |κ|. The background F₀ is the products of two distinct variables of one part, and B_F₀ is \
    represented by the functions on the cube modulo the ideal they generate (PC.nDivisionIdeal), \
    whose common zeros are the points with at most one true variable in each part \
    (PC.nDivisionPoints). The axioms F need a representative of degree at most d₀ modulo the \
    ideal; F₀ need not be among them. R is a PC.IsPseudoReduction modulo the ideal on the \
    functions of degree at most B, into an arbitrary ZMod 2-module. A line is a ΣΠΣΠ circuit \
    (SemanticPC.SigmaPiSigmaPi, a list of lists of bottom gates, each recorded by the function it \
    computes, here of degree at most w), read through the set of points of the division where it \
    vanishes; a refutation is IsSemanticRefutation on these points, and one on the whole cube \
    restricts to them (IsSemanticRefutation.preimage with Subtype.val). The size is the number \
    of distinct non-zero classes modulo the ideal of the functions computed by the top product \
    terms of the given circuits (SemanticPC.topProductClasses), as in the source. Theorem 4.5: for \
    B ≥ 3(k + max(d₀, rw)), rank(R restricted to degree at most k) ≤ \
    2 C(n, k) h^k exp(−(r/4)(k/(2N))^w) times the size, N = nh; this is the source's \
    S(π) ≥ rank/λ with λ > 0. The source takes B = 3(k + max(d₀, rw)) ≤ n and w ≥ 1; neither \
    is needed. When B ≥ d₀ + n or h = 0, the axioms are refuted in degree B modulo the ideal, so \
    R = 0; otherwise 3k < n. For k < 2w the exponential factor is at least 1/2, the rank is at \
    most H(k) ≤ 2 C(n, k) h^k, and the size is at least 2 unless R = 0 (Lean reads k/(2N) as 0 \
    when N = 0). A general form needs only w ≤ k and has the bound of the \
    general form of Lemma 4.9, H(k)(1 − H(k − w)/(2H(k)))^r for the Hilbert function \
    H(j) = Σ_{i ≤ j} C(n, i) h^i (PC.nDivisionHilbert). Corollary 4.6: on any n variables, with \
    no background, axioms of degree at most d₀, a pseudo-reduction operator modulo the zero ideal \
    and a refutation on the cube, rank ≤ 2 C(n, k) exp(−(r/4)(k/(2n))^w) times the number of \
    distinct non-zero functions computed by top product terms (SemanticPC.topProductTerms). \
    Corollaries: Lemma 4.9 in both forms (with q_ℓ in the span of the 1 + g_j, a of degree at most \
    rw and aT = T), Lemma 4.8 for any space of functions and any linear map, Lemma 4.10 modulo \
    any ideal on its common zeros, Lemma 4.11, and the dimension H(j) of the functions of degree \
    at most j on the points of the division. Claim 4.12 is a private step of Lemma 4.9. Not \
    claimed: the applications of Sections 6 and 7."
