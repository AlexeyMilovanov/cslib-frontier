<!-- Authors: Christian Reitwiessner -->

# Handbook of Formal Languages (1997) coverage audit (audited chapters)

Statement-level coverage audit of Grzegorz Rozenberg and Arto Salomaa, eds., *Handbook of Formal
Languages*, first edition, Springer, 1997 (`RozenbergSalomaa1997`), restricted to the chapters
audited item by item. Each audited chapter lists every numbered definition, theorem, lemma,
corollary, fact and example. Chapters not listed here are not audited at the item level; the
[selected-results audit](rozenberg-salomaa-1997.md) maps chosen results from them, and the
[Handbook project issue](https://github.com/cslib-community/cslib-frontier/issues/9974) tracks all
33 chapters.

**Source.** [Volume I, Word, Language, Grammar](https://link.springer.com/book/10.1007/978-3-642-59136-5)
([scan](https://faculty.sist.shanghaitech.edu.cn/faculty/songfu/course/spring2018/CS131/Handbook-Formal-languages/1.pdf),
SHA-256 `10c9ada5ed1f981a5dd3b0ca85f84686d797216ffa54a1b6e1cb3768e2a83bab`). Page locators are the
printed page numbers; in this scan, printed page *p* of Chapter I.2 is PDF page *p* + 20.

**Library snapshot.** Frontier `ed54ef8da9786bf5ee2d339bc802fd1fbe2ae9c1` with the pinned CSLib and
Mathlib revisions in [lake-manifest.json](../lake-manifest.json). Source inspection of the Lean
declarations named below; registry entries cited by name live in `CslibFrontierResults/Entries/`.
`Covered, source corrected` marks items whose printed statement is false in part: the true part is
proved and the false part is refuted by a counterexample in Lean.

## Chapter 2: I.2 Regular Languages

Sheng Yu, *Regular Languages*, Vol. I, pp. 41–110. All 72 numbered items are listed (44 theorems,
4 corollaries, 7 lemmas, 1 fact, 1 definition, 15 examples). §5.1.3 (an open problem) and §5.2
(time and space complexity) contain no numbered items. Progress is tracked in
[#14852](https://github.com/cslib-community/cslib-frontier/issues/14852).

**Coverage.** 44 of the 59 formalizable items are covered (74.6%): 40 directly and 4 with source
corrections. 4 are partial and 11 are not located, mostly in §3.4–3.5 (star height beyond height
zero, extended finite automata, loop-free AFA and density).

**Not reusable (13 items).** Examples 1.1, 2.1–2.4 and 3.1–3.4 work through fixed automata,
morphisms or expressions and state nothing general. Examples 4.4 and 4.5 apply Lemmas 4.3 and 4.4
to `{aⁿbⁿ}`; given those iff-characterizations, their conclusions are just the non-regularity of
the padded languages. Lemma 2.1 completes partial DFAs, but every DFA model in the library (Mathlib
`DFA`, CSLib `DA.FinAcc`) has a total transition function. Fact 5.1 is a step inside the proof of
Theorem 5.1.

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 2 Example 1.1, A morphism and a substitution on fixed words | Example | 45 | **Not reusable.** Evaluates one morphism and one substitution on `baca`. |
| I ch. 2 Example 2.1, A concrete DFA | Example | 47 | **Not reusable.** The four-state DFA of Figure 2. |
| I ch. 2 Lemma 2.1, Every DFA language has a complete DFA | Lemma | 48 | **Not reusable.** The library's DFA models are complete by definition, so there is no partial DFA to complete. |
| I ch. 2 Theorem 2.1, DFA languages are closed under union and intersection | Theorem | 48 | **Covered.** Pinned CSLib's `Cslib.Language.IsRegular.add` and `Cslib.Language.IsRegular.inf` in `Cslib.Computability.Languages.RegularLanguage`. |
| I ch. 2 Theorem 2.2, DFA languages are closed under complementation | Theorem | 49 | **Covered.** Pinned CSLib's `Cslib.Language.IsRegular.compl`. |
| I ch. 2 Lemma 2.2, An n-state NFA has an equivalent DFA with at most 2^n states | Lemma | 50 | **Covered.** `NFA.stateComplexity_accepts_le` in [StateComplexity/Reverse.lean](../CslibFrontier/Computability/Languages/StateComplexity/Reverse.lean), with tightness `Language.exists_nfa_stateComplexity_eq` (registry entry `state-complexity-nfa-determinization`). |
| I ch. 2 Theorem 2.3, Removing λ-transitions | Theorem | 52 | **Covered.** Pinned CSLib's `Cslib.Language.IsRegular.iff_epsilon_nfa` (ε-NFA languages are exactly NFA languages). |
| I ch. 2 Theorem 2.4, An n-state NNFA has an equivalent DFA with at most 2^n states | Theorem | 54 | **Covered.** Mathlib NFAs have a set of start states, so `NFA.stateComplexity_accepts_le` is this bound. |
| I ch. 2 Theorem 2.5, NNFA acceptance as a Boolean matrix product | Theorem | 54 | **Covered.** `NFA.mem_accepts_iff_matrix` in [NFAMatrix.lean](../CslibFrontier/Computability/Automata/NFAMatrix.lean) (registry entry `nfa-matrix-representation`). |
| I ch. 2 Example 2.2, A concrete AFA | Example | 56 | **Not reusable.** Defines one three-state AFA by its table of Boolean functions. |
| I ch. 2 Theorem 2.6, Language equations of AFA form have a unique solution | Theorem | 59 | **Covered.** `AFA.isSolution_iff` in [AFAEquations.lean](../CslibFrontier/Computability/Automata/AFAEquations.lean) (registry entry `afa-language-equations`). |
| I ch. 2 Theorem 2.7, An AFA's languages solve its equational representation | Theorem | 59 | **Covered.** `AFA.eq_accepts_of_isSolution`. |
| I ch. 2 Theorem 2.8, Solutions of such systems are regular | Theorem | 59 | **Covered.** `AFA.eq_accepts_of_isSolution`, applied to the AFA `⟨q₀, accept, g⟩` built from the system's data: the first component `X_{q₀}` of a solution is the language accepted by that AFA. |
| I ch. 2 Theorem 2.9, AFA normal form | Theorem | 59 | **Covered.** `AFA.accepts_normalize` in [AFA.lean](../CslibFrontier/Computability/Automata/AFA.lean) (registry entry `afa-normal-form-nnfa`). |
| I ch. 2 Theorem 2.10, Equivalent AFA without negations | Theorem | 60 | **Covered.** `AFA.exists_isMonotone_accepts_eq` in [AFANegationFree.lean](../CslibFrontier/Computability/Automata/AFANegationFree.lean) (registry entry `afa-without-negations`). |
| I ch. 2 Theorem 2.11, Negation-free AFA with at most one extra state | Theorem | 60 | **Covered.** `AFA.exists_isMonotone_accepts_eq_option`. |
| I ch. 2 Example 2.3, Equational representation of a four-state s-AFA | Example | 60 | **Not reusable.** One fixed system of equations, for the words over {a, b} without six consecutive a's. |
| I ch. 2 Theorem 2.12, An n-state AFA has an equivalent NNFA with at most 2^n states | Theorem | 61 | **Covered.** `AFA.accepts_reverse_toNFA_reverseDFA` (registry entry `afa-normal-form-nnfa`). |
| I ch. 2 Theorem 2.13, The reversal of an n-state AFA language has a 2^n-state DFA | Theorem | 61 | **Covered.** `AFA.stateComplexity_reverse_accepts_le` (registry entry `afa-reversal-dfa`). |
| I ch. 2 Theorem 2.14, 2^k-state DFA and (k+1)-state s-AFA for the reversal | Theorem | 62 | **Covered, source corrected.** The "only if" part is `DFA.exists_isSAFA_accepts_eq_reverse`. The "if" part fails for k = 0: `AFA.two_le_stateComplexity_reverse_startsWith`; Theorem 2.13 gives 2^(k+1) states instead. |
| I ch. 2 Corollary 2.1, An n-state DFA's reversal has an s-AFA with ⌈log₂ n⌉ + 1 states | Corollary | 62 | **Covered.** `DFA.exists_isSAFA_clog`. |
| I ch. 2 Example 2.4, Outputs of a concrete transducer | Example | 68 | **Not reusable.** The transducer of Figure 9 on fixed inputs. |
| I ch. 2 Theorem 2.15, Rational relations as morphic images of regular languages | Theorem | 68 | **Partial.** The "only if" direction is Nivat's theorem, `Cslib.Automata.RationalTransducer.exists_nivat_representation` in [Transducers/Rational.lean](../CslibFrontier/Computability/Automata/Transducers/Rational.lean), stated for the transduction of every language. The converse follows from `ofHom`, `ofPreimage`, `exists_ofInterRegular` and `comp` there, but is not stated. |
| I ch. 2 Theorem 2.16, Inverses of finite transductions | Theorem | 68 | **Covered.** `Cslib.Automata.RationalTransducer.translates_inv_iff`. |
| I ch. 2 Theorem 2.17, Standard form for finite transducers | Theorem | 69 | **Not located.** `RationalTransducer` moves already read and write at most one letter, and there is no word-labelled transducer model to convert from. |
| I ch. 2 Example 3.1, Words containing abcc | Example | 71 | **Not reusable.** A regular expression for one fixed language. |
| I ch. 2 Example 3.2, Words without two consecutive 1's | Example | 71 | **Not reusable.** A regular expression for one fixed language. |
| I ch. 2 Example 3.3, Words with an odd number of b's | Example | 71 | **Not reusable.** A regular expression for one fixed language. |
| I ch. 2 Example 3.4, A λ-NFA for a fixed expression | Example | 72 | **Not reusable.** Applies the construction of §3.2.1 to a(a + b)a*b. |
| I ch. 2 Theorem 3.1, Regular expressions to finite automata | Theorem | 74 | **Covered.** Pinned CSLib's `RegularExpression.language_toEpsilonNA` and `Cslib.Language.IsRegular.regex`; the converse (Kleene's theorem) is `Cslib.Language.IsRegular.iff_regex`. |
| I ch. 2 Definition 3.1, Extended finite automata | Definition | 75 | **Not located.** No automaton model with regular-expression-labelled transitions. |
| I ch. 2 Example 3.5, Star height of two expressions | Example | 77 | **Covered.** Both claims are checked by `example`s in [StarHeight.lean](../CslibFrontier/Computability/Languages/StarHeight.lean), on top of `RegularExpression.starHeight` and `Cslib.Language.IsRegular.starHeight_le_iff`. |
| I ch. 2 Theorem 3.2, Regular languages of every star height | Theorem | 77 | **Not located.** Only height zero is characterized (`Cslib.Language.IsRegular.starHeight_eq_zero_iff`). |
| I ch. 2 Theorem 3.3, Star height is decidable | Theorem | 78 | **Not located.** |
| I ch. 2 Theorem 3.4, Star-free iff aperiodic | Theorem | 79 | **Covered.** `Cslib.Language.isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid` in [WordMSO/Schutzenberger.lean](../CslibFrontier/Logics/SecondOrder/WordMSO/Schutzenberger.lean). |
| I ch. 2 Theorem 3.5, Star-free iff accepted by a loop-free AFA | Theorem | 79 | **Not located.** No loop-free AFA predicate. |
| I ch. 2 Theorem 3.6, Regular languages of polynomial density | Theorem | 80 | **Not located.** No density function for languages. |
| I ch. 2 Theorem 3.7, Polynomial density is O(n^(k-1)) for a k-state DFA | Theorem | 81 | **Not located.** |
| I ch. 2 Theorem 3.8, Density under prefix, infix, suffix, union, intersection, catenation, morphisms and fractional parts | Theorem | 81 | **Not located.** |
| I ch. 2 Theorem 3.9, Star height one as finite-substitution images of polynomial density | Theorem | 82 | **Not located.** |
| I ch. 2 Theorem 3.10, No regular density strictly between n^k and n^(k+1) | Theorem | 82 | **Not located.** |
| I ch. 2 Theorem 3.11, Regular densities are polynomial or exponential | Theorem | 82 | **Not located.** |
| I ch. 2 Lemma 4.1, Pumping lemma | Lemma | 83 | **Covered.** `Cslib.Language.IsRegular.hasPumpingProperty` in [RegularityConditions.lean](../CslibFrontier/Computability/Languages/RegularityConditions.lean); Mathlib's `DFA.pumping_lemma` for automata. |
| I ch. 2 Example 4.1, A nonregular language with the pumping property | Example | 84 | **Covered.** `Language.hasPumpingProperty_hashPad` and `Language.IsRegular.of_hashPad` in [PumpingNotSufficient.lean](../CslibFrontier/Computability/Languages/PumpingNotSufficient.lean) (registry entry `pumping-not-sufficient-hash-pad`). |
| I ch. 2 Example 4.2, Two more nonregular languages with the pumping property | Example | 84 | **Partial.** Language (1) is Example 4.1 over a one-letter alphabet, with the fresh letter as `a`; language (2) is not formalized. |
| I ch. 2 Lemma 4.2, Pumping in context | Lemma | 85 | **Covered.** `Language.IsRegular.hasContextPumpingProperty` in [ContextPumping.lean](../CslibFrontier/Computability/Languages/ContextPumping.lean) (registry entry `regular-pumping-in-context`). |
| I ch. 2 Example 4.3, A nonregular language satisfying Lemma 4.2 | Example | 85 | **Covered, source corrected.** The non-regularity claim holds: `Language.IsRegular.of_dollarPad`. The pumping claim is false: for the nonregular `Language.not_isRegular_nonPrimeLength`, the padded language fails Lemma 4.2 (`Language.not_pumping_in_context_dollarPad_nonPrimeLength`, in [DollarPad.lean](../CslibFrontier/Computability/Languages/DollarPad.lean)). |
| I ch. 2 Lemma 4.3, Jaffe's characterization of regularity | Lemma | 86 | **Covered.** `Cslib.Language.isRegular_iff_hasJaffePumping` and `Cslib.Language.isRegular_iff_hasJaffeCancellation` (registry entry `jaffe-necessary-sufficient-pumping`). |
| I ch. 2 Example 4.4, L# for {aⁿbⁿ} fails Lemma 4.3 | Example | 87 | **Not reusable.** Follows from Lemma 4.3 and the non-regularity of L#. |
| I ch. 2 Lemma 4.4, Block pumping characterization of regularity | Lemma | 87 | **Covered.** `Language.isRegular_iff_hasBlockPumping` and `Language.isRegular_iff_hasBlockCancellation` in [BlockPumping.lean](../CslibFrontier/Computability/Languages/BlockPumping.lean) (registry entry `block-pumping-lemma`). |
| I ch. 2 Example 4.5, The dollar-padded {aⁿbⁿ} fails Lemma 4.4 | Example | 87 | **Not reusable.** Follows from Lemma 4.4 and the non-regularity of the padded language. |
| I ch. 2 Theorem 4.1, Closure properties of regular languages | Theorem | 88 | **Covered.** Pinned CSLib's `Cslib.Language.IsRegular.add`, `Cslib.Language.IsRegular.inf`, `Cslib.Language.IsRegular.compl`, `Cslib.Language.IsRegular.mul`, `Cslib.Language.IsRegular.kstar` and `Cslib.Language.IsRegular.reverse`. |
| I ch. 2 Theorem 4.2, Closure under finite transductions | Theorem | 88 | **Covered.** `Cslib.LanguageFamily.IsCone.closedUnderTransduction` with `Cslib.LanguageFamily.regular_isFullAFL` in [AFL.lean](../CslibFrontier/Computability/Languages/AFL.lean). |
| I ch. 2 Theorem 4.3, Closure under prefix, suffix, infix, morphisms, finite substitution and their inverses | Theorem | 89 | **Covered.** (1)–(3): `Language.IsRegular.prefixes`, `Language.IsRegular.suffixes`, `Language.IsRegular.infixes` in [RegularFactors.lean](../CslibFrontier/Computability/Languages/RegularFactors.lean); (4): `Cslib.Language.IsRegular.image`; (6): `Cslib.Language.IsRegular.preimage`; (5), (7): special cases of `Language.IsRegular.subst` and `Language.IsRegular.substPreimage`. |
| I ch. 2 Theorem 4.4, Closure under regular substitution and its inverse | Theorem | 90 | **Covered.** `Language.IsRegular.subst` and `Language.IsRegular.substPreimage` in [RegularSubstitution.lean](../CslibFrontier/Computability/Languages/RegularSubstitution.lean) (registry entry `regular-closure-substitution`). |
| I ch. 2 Theorem 4.5, Closure under quotients by arbitrary languages, min and max | Theorem | 91 | **Covered.** (1), (2): `Cslib.Language.IsRegular.leftQuotient` and `Cslib.Language.IsRegular.rightQuotient` in [RegularLanguage.lean](../CslibFrontier/Computability/Languages/RegularLanguage.lean); (3), (4): `Language.IsRegular.prefixMinimal` and `Language.IsRegular.prefixMaximal` in [PrefixFractional.lean](../CslibFrontier/Computability/Languages/PrefixFractional.lean). |
| I ch. 2 Theorem 4.6, Closure under fractional parts | Theorem | 92 | **Covered.** `Language.IsRegular.fractionalPart` (registry entry `regular-closure-min-max-fractional`). |
| I ch. 2 Lemma 4.5, Words reaching the same DFA state are Nerode-equivalent | Lemma | 93 | **Covered.** Pinned CSLib's `Cslib.Automata.DA.FinAcc.stateCongruence_le_nerodeCongruence`. |
| I ch. 2 Theorem 4.7, Myhill–Nerode characterization of regularity | Theorem | 93 | **Covered.** Pinned CSLib's `Language.IsRegular.iff_finite_nerodeQuotient` in `Cslib.Computability.Languages.MyhillNerode`. |
| I ch. 2 Theorem 4.8, Minimum number of DFA states | Theorem | 93 | **Covered.** Pinned CSLib's `Language.dfa_num_state_min` (lower bound) and `Language.nerodeCongruenceDA_language_eq` (attained by the Nerode automaton). |
| I ch. 2 Corollary 4.1, Characterization of minimum-state DFA | Corollary | 93 | **Partial.** The "only if" direction is pinned CSLib's `Cslib.Automata.DA.FinAcc.unique_minimal`, which matches each state of a minimal DFA with the Nerode class of the words reaching it. The "if" direction is not stated. |
| I ch. 2 Theorem 4.9, Reversal and subset construction give a minimum DFA for the reversed language | Theorem | 94 | **Covered.** `DFA.toNFA_reverse_toDFA_accepts` (the subset automaton of the reversed DFA accepts the reversed language) and `DFA.stateComplexity_reverse_eq_encard_range` (for a DFA whose states are all reachable, its reachable states are as many as in a minimum DFA; registry entry `brzozowski-minimization`). Double reversal, the resulting minimization algorithm for the original language, applies this twice. |
| I ch. 2 Theorem 4.10, Minimum number of states of an s-AFA | Theorem | 95 | **Covered, source corrected.** The upper bound ⌈log₂ k⌉ + 1 is `Language.exists_isSAFA_clog_of_stateComplexity_reverse_le` (registry entry `safa-min-states`). The printed lower bound fails (`AFA.two_le_stateComplexity_reverse_startsWith`); `AFA.stateComplexity_reverse_accepts_le` gives ⌈log₂ k⌉. |
| I ch. 2 Corollary 4.2, Lower bound on NFA states from the reversal | Corollary | 95 | **Covered, source corrected.** The printed bound ⌈log₂ k⌉ + 1 is off by one: `Language.exists_nfa_four_le_stateComplexity_reverse`. The corrected bound ⌈log₂ k⌉ is `NFA.stateComplexity_reverse_accepts_le` (registry entry `nfa-size-reversal-lower-bound`). |
| I ch. 2 Theorem 4.11, NFA size bounds both the language and its reversal | Theorem | 95 | **Covered.** `NFA.stateComplexity_accepts_le` (bound for L) and `NFA.stateComplexity_reverse_accepts_le` (bound for the reversal) in [StateComplexity/NFAReversal.lean](../CslibFrontier/Computability/Languages/StateComplexity/NFAReversal.lean). |
| I ch. 2 Theorem 5.1, Lower bound for catenation | Theorem | 97 | **Covered.** `Language.exists_stateComplexity_mul_eq` in [StateComplexity/Concat.lean](../CslibFrontier/Computability/Languages/StateComplexity/Concat.lean) (registry entry `state-complexity-catenation`). |
| I ch. 2 Fact 5.1, A step in the proof of Theorem 5.1 | Fact | 98 | **Not reusable.** Proof-local claim about one witness automaton. |
| I ch. 2 Theorem 5.2, Upper bound for catenation | Theorem | 100 | **Covered.** `DFA.stateComplexity_accepts_mul_le_sub`. |
| I ch. 2 Theorem 5.3, Catenation with a one-state DFA language | Theorem | 100 | **Covered.** `DFA.stateComplexity_accepts_mul_le_of_card_eq_one` (upper bound) and `Language.exists_stateComplexity_mul_top_eq` (worst-case witness). |
| I ch. 2 Theorem 5.4, Star bound in the number of accepting non-start states | Theorem | 100 | **Partial.** Only the case giving Corollary 5.1's bound is stated (`DFA.stateComplexity_accepts_kstar_le`). The finer bound 2^(n-1) + 2^(n-k-1) is not stated separately. |
| I ch. 2 Corollary 5.1, Upper bound for star | Corollary | 101 | **Covered.** `DFA.stateComplexity_accepts_kstar_le` and `Language.stateComplexity_kstar_le` in [StateComplexity/Star.lean](../CslibFrontier/Computability/Languages/StateComplexity/Star.lean) (registry entry `state-complexity-kleene-star`). |
| I ch. 2 Theorem 5.5, Lower bound for star | Theorem | 101 | **Covered.** `Language.exists_stateComplexity_kstar_eq`. |
