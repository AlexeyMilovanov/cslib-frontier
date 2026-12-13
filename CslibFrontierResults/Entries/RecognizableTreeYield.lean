/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Tree.Yield

/-!
# Context-Free Languages as Yields of Recognizable Tree Languages
-/

register_result "context-free-eq-yield-recognizable-trees" where
  title := "Context-free languages are the yields of recognizable tree languages"
  topic := "automata theory"
  sources := [
    { paper := GecsegSteinby2015,
      theorem := "Theorem 3.2.9, Corollary 3.2.10, Theorem 3.2.7",
      locator := "arXiv:1509.06233v1, Def. 3.1.1 (PDF p. 123), PDF pp. 127–128" }
  ]
  theorems := [
    Cslib.Automata.Tree.isContextFree_iff_exists_isRegular_yield,
    Cslib.Automata.Tree.isContextFree_iff_exists_topDownDFTA_yield,
    Cslib.Automata.Tree.IsRegular.isContextFree_yieldLanguage,
    Cslib.Automata.Tree.exists_isRegular_yieldLanguage_of_isContextFree
  ]
  corollaries := [
    Cslib.Automata.Tree.NFTA.language_toCFG,
    Cslib.Automata.Tree.derives_iff_exists_isDerivationTree,
    Cslib.Automata.Tree.language_derivationTreesTopDownDFTA,
    Cslib.Automata.Tree.isRegular_derivationTrees
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent automated source check (0 human reviews) by reviewer-codex-edemaine \
    (https://github.com/cslib-community/cslib-frontier/pull/16481#pullrequestreview-6318011564, \
    2026-12-13) against GecsegSteinby2015 (https://arxiv.org/pdf/1509.06233v1, Def. 3.1.1 PDF \
    p. 123, Thm. 3.2.7 / Thm. 3.2.9 / Cor. 3.2.10 PDF pp. 127–128; printed pp. 116, 120–121); \
    GecsegSteinby1997 §14 print locators remain unverified."
  scope := "Over any finite frontier alphabet T (universe-polymorphic), a language L : Language T \
    is context-free (Mathlib ContextFreeGrammar) iff L is the yieldLanguage of a regular \
    (recognizable) ΣX-tree language over A.withLeaves T for some finite ranked alphabet A, and \
    equivalently iff L is the yieldLanguage of a deterministic top-down recognizable (TopDownDFTA) \
    tree language (with derivationTrees g recognized by derivationTreesTopDownDFTA g). \
    Checked against GecsegSteinby2015 (arXiv:1509.06233v1, Def. 3.1.1, Thm. 3.2.9, Cor. 3.2.10, \
    Thm. 3.2.7). Frontier leaves in T yield singleton words while nullary operator symbols in A \
    yield [] (ε), covering ε-rules and empty-word languages without ε-free restrictions and \
    without requiring finite grammar nonterminal types (GecsegSteinby1997 print locators \
    unverified)."
