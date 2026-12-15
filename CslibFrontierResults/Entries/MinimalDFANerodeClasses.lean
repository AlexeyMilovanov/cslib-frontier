/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.MyhillNerode

/-! # Collected results: minimal DFAs and Nerode classes -/

register_result "minimal-dfa-nerode-classes" where
  title := "A DFA is minimum-state iff the words reaching each state form one Nerode class"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Corollary 4.1",
      locator := "Vol. 1, Ch. 2, §4.3, p. 93" }
  ]
  theorems := [
    Cslib.Automata.DA.FinAcc.isMinimalAutomaton_iff
  ]
  scope := "DFAs are CSLib's complete DFAs Cslib.Automata.DA.FinAcc over a finite state type, as \
    in Yu's corollary (complete DFA A). Yu's L(A_q), the words leading from the start state to q, \
    is {y | M.mtr M.start y = q}, and Yu's class [x] of the Nerode relation ≡_L is \
    {y | (language M).NerodeCongruence.r x y}. Minimum-state is CSLib's IsMinimalAutomaton: as \
    many states as Nerode classes, which is the least number of states of a DFA for the language \
    by Language.dfa_num_state_min and Language.nerodeCongruenceDA_language_eq (Yu's Theorem 4.8). \
    The only-if direction uses Cslib.Automata.DA.FinAcc.unique_minimal; the if direction maps \
    each state to the class of its words, which is then a bijection onto the Nerode quotient."
