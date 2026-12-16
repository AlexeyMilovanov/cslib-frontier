/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification

/-!
# Collected results on finite and unrestricted unifiability of shared terms
-/

register_result "term-dag-finite-unification" where
  title := "Finite unifiability on general and simple term DAGs is P-complete"
  topic := "structural complexity"
  sources := [
    { paper := DworkKanellakisMitchell1984,
      theorem := "Theorems 1 and 2, finite decision parts",
      locator := "Definitions and the P upper bound in §§2.1–2.3, printed pp. 37–40 \
        (PDF pp. 3–6). General and simple DAGs in §§3–4, printed pp. 42 and 45 \
        (PDF pp. 8 and 11)" }
  ]
  theorems := [
    Cslib.Complexity.TermGraphUnification.unifiable_logSpaceComplete,
    Cslib.Complexity.TermGraphUnification.simpleUnifiable_logSpaceComplete
  ]
  corollaries := [
    Cslib.Complexity.TermGraphUnification.equations_unifiable_iff,
    Cslib.Complexity.TermGraphUnification.equations_logSpace,
    Cslib.Complexity.TermGraphUnification.logSpaceReducible,
    Cslib.Complexity.TermGraphUnification.toDAG_spec,
    Cslib.Complexity.TermGraphUnification.toDAG_logSpace,
    Cslib.Complexity.TermGraphQuery.prefixTraversal_eq,
    Cslib.Complexity.TermGraphQuery.prefixTraversal_logSpace,
    Cslib.Complexity.TermGraphQuery.listEncode_length_le,
    Cslib.Complexity.TermGraphUnification.fromDAG_logSpace,
    Cslib.Complexity.TermGraphUnification.fromDAG_eq,
    Cslib.Complexity.TermGraphUnification.fromDAG_toDAG,
    Cslib.Complexity.TermGraphUnification.enc_toDAG_mem_iff
  ]
  scope := "Deterministic logspace many-one P-completeness for one finite substitution on \
    both terms selected by a bit string. The table has unary indices and binary names. \
    A function symbol includes its arity. Both languages reject malformed words, out-of-range \
    indices and invalid DAGs. The simple case also checks that only leaves are shared."
  review := .recorded
  reviewNote := "The reverse translation (§2.1, p. 38) recovers the exact equation bits in \
    logspace on a valid simple DAG when both selected terms use the fixed signature. \
    Each term has at most (rows + argument slots + 1) symbols. \
    We do not prove a linear time bound. \
    DKM use RAM conventions and ask for a most general unifier graph on success. \
    Our proof on multitape machines reduces the rows to one explicit equation and transfers \
    hardness by translating fixed-signature prefix terms to a simple DAG."

register_result "term-dag-unrestricted-unification" where
  title := "Unrestricted unifiability on general and simple term DAGs is P-complete"
  topic := "structural complexity"
  sources := [
    { paper := DworkKanellakisMitchell1984,
      theorem := "Proposition 1 and Theorems 1 and 2, unrestricted decision parts",
      locator := "Definitions and criterion in §§2.1–2.3, printed pp. 37–40 (PDF pp. 3–6). \
        Membership and hardness in §§3–4, printed pp. 42 and 45–46 \
        (PDF pp. 8 and 11–12)" }
  ]
  theorems := [
    Cslib.Complexity.TermGraphUnification.unrestrictedUnifiable_logSpaceComplete,
    Cslib.Complexity.TermGraphUnification.simpleUnrestrictedUnifiable_logSpaceComplete
  ]
  corollaries := [
    Cslib.Complexity.unifiable_subset_unrestrictedUnifiable,
    Cslib.Complexity.mem_unrestrictedUnifiable_iff_finite_support,
    Cslib.TermRewriting.TermGraph.Valid.unrestrictedUnifiable_iff,
    Cslib.Complexity.TermGraphUnification.noClash_iff,
    Cslib.Complexity.TermGraphUnification.computableInPolyTime_noClash,
    Cslib.Complexity.TermGraphUnification.unrestrictedUnifiable_mem_P,
    Cslib.Complexity.TermGraphUnification.simpleUnrestrictedUnifiable_mem_P
  ]
  scope := "Both languages use the same bit strings and validity conditions as their finite \
    counterparts. A single substitution may assign arbitrary infinite trees. Whenever a \
    solution exists, a finitely supported one exists. The input DAG is finite. Its quotient \
    by the least correspondence equivalence may have cycles. Only a clash of ranked function \
    symbols prevents a solution."
  review := .recorded
  reviewNote := "Deterministic logspace many-one reductions on multitape machines. We decide \
    existence without returning a most general unifier. The same simple DAG construction \
    proves both lower bounds because a true circuit forces distinct constants to agree \
    even for infinite images."
