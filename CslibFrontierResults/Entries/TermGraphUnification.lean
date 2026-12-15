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
# Collected results on finite unifiability of shared terms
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
    Cslib.Complexity.TermGraphUnification.enc_toDAG_mem_iff
  ]
  scope := "Deterministic logspace many-one P-completeness for one finite substitution on \
    both terms selected by a bit string. The table has unary indices and binary names. \
    A function symbol includes its arity. Both languages reject malformed words, out-of-range \
    indices and invalid DAGs. The simple case also checks that only leaves are shared."
  review := .recorded
  reviewNote := "DKM use RAM conventions and ask for a most general unifier graph on success. \
    Our proof on multitape machines reduces the rows to one explicit equation and transfers \
    hardness by translating fixed-signature prefix terms to a simple DAG. Unrestricted \
    unification with possibly infinite terms remains open in #16337."
