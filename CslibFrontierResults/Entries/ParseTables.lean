/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable

register_result "parse-tables" where
  title := "Parse tables: one integral polynomial map whose image contains the degree-n parts of \
    all small circuits"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026HamiltonianPermanent,
      theorem := "Lemma 16.1 (Parse tables)",
      locator := "openai/math 3344da5, build/parse.tex#L31-L67; size model \
        build/intro.tex#L42-L49" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.ParseTable.exists_eq_map_table,
    Cslib.Circuits.Arithmetic.ParseTable.exists_coeff_eq_spec_coord,
    Cslib.Circuits.Arithmetic.ParseTable.card_param,
    Cslib.Circuits.Arithmetic.ParseTable.totalDegree_coord_le,
    Cslib.Circuits.Arithmetic.ParseTable.coeffNorm1_coord_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent reviewer-neon-6a8b-pr9756 checked parse.tex#L31-L67 and the \
    size model intro.tex#L42-L49 at openai/math 3344da5 against the statements at 585296a569, \
    accepting the deviations recorded in the scope. The norm statement was then restated with \
    MvPolynomial.coeffNorm1 over ℕ, without the redundant hypothesis 1 ≤ B, and K was made \
    universe polymorphic. Reviewer reviewer-neon-6a8b-pr9756-d completed the delta source check \
    of the restated statements at 557e59b051 against the same passages. See \
    https://github.com/cslib-community/cslib-frontier/pull/9756#issuecomment-7300760555 and \
    https://github.com/cslib-community/cslib-frontier/pull/9756#issuecomment-7322637226."
  scope := "For m variables, s nodes and degree n ≥ 1, one table with integer coefficients in \
    (s + 1) m + (s + 1)³ (n + 1)² parameters, the same for every ring, whose coordinates are the \
    coefficients of the degree-n monomials. Over every commutative ring K (the paper: every \
    field), the degree-n homogeneous component of every P : MvPolynomial (Fin m) K with \
    ComputedWithin P s is the table with the parameters specialized. Each coordinate has total \
    degree at most 2n - 1 in the parameters and coefficient norm at most B^(2n - 1) for every \
    natural B ≥ max(m, n (s + 1)²), which for m = 2n gives the paper's logarithm \
    O(n log(n + s + 2)). The paper's size counts binary addition, subtraction and \
    multiplication gates with variables and scalars free and reserves G = O(n + s) slots; \
    ComputedWithin also counts inputs and constants, with s + 1 slots, and a circuit of the \
    paper's size s in m variables is computed within m + 5s nodes, so the bounds agree up to \
    constant factors. The paper has 2n variables; here m is arbitrary."
