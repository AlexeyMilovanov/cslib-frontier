/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.SeparatingWords.Horner

/-!
# Collected results: Universal-start DFA word separation and Horner automata
-/

register_result "horner-automaton-evaluation" where
  title := "Horner automaton state evaluation on binary words"
  topic := "automata theory"
  sources := [
    { paper := Tran2023,
      theorem := "Lemma 1",
      locator := "§3.1, p. 247 (arXiv:2309.02766)" }
  ]
  theorems := [Cslib.Automata.evalFrom_hornerDFA]
  corollaries := [
    Cslib.Automata.hornerDFA_evalFrom_eq_iff,
    Cslib.Automata.hornerDFA_existsSeparates_iff,
    Cslib.Automata.hornerDFA_forallSeparates_iff_existsSeparates
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check via edemaine at \
    71d0eff45ac0a5b3f0d04c54aa606467540bdff7 on 2026-12-07: \
    https://github.com/cslib-community/cslib-frontier/pull/11920#pullrequestreview-6214318893. \
    Read Tran (2023), arXiv:2309.02766, §3.1, Lemma 1, p. 247, opening ExistsSeparates, \
    ForallSeparates, DFA.evalFrom, binaryPoly, and hornerDFA. This records source review, not \
    revision approval."
  scope := "Deterministic Horner automaton hornerDFA b m hm on states 0 ≤ i < m reading \
    left-to-right binary input with transition (i * b + a) mod m; final state is \
    (i * b ^ n + (binaryPoly s).eval b) mod m. Lean generalizes Lemma 1 to unrestricted natural b \
    and empty words. The designated DFA start state and acceptance set play no role in \
    end-state separation."

register_result "horner-separation-linear-bound" where
  title := "Equal-length binary word separation by Horner automata with at most 2n states"
  topic := "automata theory"
  sources := [
    { paper := Tran2023,
      theorem := "Lemma 2",
      locator := "§3.1, p. 248 (arXiv:2309.02766); Definitions 2–3" }
  ]
  theorems := [
    Cslib.Automata.horner_separation_tfae,
    Cslib.Automata.hornerDist_le_two_mul,
    Cslib.Automata.hornerSepDist_le_two_mul
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check via edemaine at \
    71d0eff45ac0a5b3f0d04c54aa606467540bdff7 on 2026-12-07: \
    https://github.com/cslib-community/cslib-frontier/pull/11920#pullrequestreview-6214318893. \
    Read Tran (2023), arXiv:2309.02766, §3.1, Lemma 2, p. 248 and Definitions 2–3, opening \
    ExistsSeparates, ForallSeparates, hornerDFA, hornerDist, and hornerSepDist. This records \
    source review, not revision approval."
  scope := "Two distinct equal-length binary words of length n over the exact admissible parameter \
    range 0 ≤ b < m ≤ 2 * n (with hornerDist : ℕ∞ returning ⊤ on equal words). Universal \
    separation requires distinct end states from every common start state (Definition 2), where \
    equal lengths cause the initial-state term i * b ^ n to cancel. The resource is deterministic \
    DFA state count."

register_result "universal-start-separation-alphabet-independence" where
  title := "Alphabet-size independence of universal-start DFA word separation"
  topic := "automata theory"
  sources := [
    { paper := Tran2023,
      theorem := "Alphabet-size independence for universal-start separation",
      locator := "Introduction, p. 243 (arXiv:2309.02766)" }
  ]
  theorems := [Cslib.Automata.maxForallSepDist_eq_bool]
  corollaries := [Cslib.Automata.maxForallSepDist_le_hornerSepDist]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check via edemaine at \
    71d0eff45ac0a5b3f0d04c54aa606467540bdff7 on 2026-12-07: \
    https://github.com/cslib-community/cslib-frontier/pull/11920#pullrequestreview-6214318893. \
    Read Tran (2023), arXiv:2309.02766, Introduction, p. 243, and precedent \
    Demaine–Eisenstat–Shallit–Wilson (2011), §2, Proposition 2, p. 149 (PDF p. 3). This records \
    source review, not revision approval."
  scope := "Direct claim from Tran (2023), Introduction, p. 243: under universal-start end-state \
    inequality from every common start state, the worst-case state count maxForallSepDist α n \
    equals maxForallSepDist Bool n; Lean extends the alphabet parameter to arbitrary nontrivial \
    types (finite or infinite). Distinct from the precedent Demaine–Eisenstat–Shallit–Wilson \
    (2011), §2, Proposition 2, which separates by acceptance from a designated start state. The \
    resource is deterministic DFA state count."

register_result "horner-separation-counting-lower-bound" where
  title := "Counting lower bound Ω(√(n / log₂ n)) on Horner separation distance"
  topic := "automata theory"
  sources := [
    { paper := Tran2023,
      theorem := "Theorem 1",
      locator := "§3.2, p. 249 (arXiv:2309.02766); Definition 3" }
  ]
  theorems := [
    Cslib.Automata.hornerSepDist_isBigOmega,
    Cslib.Automata.hornerSepDist_lower_bound
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check via edemaine at \
    71d0eff45ac0a5b3f0d04c54aa606467540bdff7 on 2026-12-07: \
    https://github.com/cslib-community/cslib-frontier/pull/11920#pullrequestreview-6214318893. \
    Read Tran (2023), arXiv:2309.02766, §3.2, Theorem 1, p. 249 and Definition 3, opening \
    hornerDist and hornerSepDist. This records source review, not revision approval."
  scope := "hornerDist minimizes deterministic state count over Horner automata H_{b,m} \
    (0 ≤ b < m) and hornerSepDist n maximizes over distinct equal-length binary word pairs of \
    length n (Definition 3). hornerSepDist_isBigOmega states the binary-logarithm bound \
    √(n / log₂ n) =O[atTop] hornerSepDist at infinity; hornerSepDist_lower_bound gives the \
    explicit constant √(4 ln 2 / 27) against √(n / ln n) for all n ≥ 2 (avoiding a zero \
    logarithm at n = 1). The resource is deterministic DFA state count."
