<!-- Keep the description proportional to the change. See AGENTS.md#writing-in-issues-and-prs.
Start directly with prose or choose headings that help explain this particular change. -->

<!-- What changes, why, and which issue does it address?
Use Closes #N only when this PR completes the issue's full scope. Link partial work without a closing keyword.
Write for a contributor who has not followed the task: introduce the setting, central idea and
what the result enables before relying on specialized terms or Lean names. For a substantial
development, explain how the main steps connect and why consequential choices are needed.
Use an example, equation or before/after comparison when it helps the reader.
For mathematical changes, state the claim and important assumptions. Where relevant, explain
the source-to-Lean mapping or why existing definitions could not be reused.
For API/reuse refactors, identify a representative caller and what it no longer repeats;
follow AGENTS.md#check-the-api-through-its-callers.
For long-proof refactors, state why the proof was long, before/after proof-body lines for both the
target and every touched or added file (`python3 scripts/proof_lengths.py --file-totals origin/main`),
elaboration cost and what remains long (policy/workflow.md#targeting-long-proofs).
New or changed statements follow AGENTS.md#encodings-in-statements; explain any exception.
Running-time claims are Word-RAM or Turing-machine theorems, never `TimeM`
(policy/statements.md#running-time-claims, #7636).
For each headline (AGENTS.md#faithful-headlines), say whether it states the cited result or is
original; a conditional or restricted stand-in is named and documented as a step or helper, leaves
the cited objective open, and is never presented as the cited result in the title, description or
inventory (a "Limitations" list does not substitute for this). Name any stand-in this change
supersedes and removes.
For a headline presented as a cited result, name its `register_result` entry and link the
independent source check once it is recorded. A citation that credits a proof technique can
stay on the named step that uses it.
Computational security theorems follow AGENTS.md#security-theorems: they assume only named
hardness assumptions, the adversary's class and properties of components the cited result takes as
given, never anything about a reduction, simulator or extractor that the proof constructs, and
each reduction has an efficiency witness (`isPPT_…`, `isOraclePPT_…` or a circuit-size bound).
Each named assumption is listed in manual/programs-crypto-and-probability/assumptions.md and cites
its source definition, or says that it is novel to this library; a theorem that claims a cited
result rests on the source's assumption, on one that review accepts as the same assumption in a
different formal setting, or on one that the source's assumption implies. A row drops "locator not
verified" only when this description records the source check (version or URL, what was read). -->

Authors of new files: <!-- the issue's originator(s) (its "Originated by" field, else its
author) and the person whose agents did the work, as in AGENTS.md#file-rules. Delete if no file is
added. -->

Procedure or registry pages changed: <!-- optional; see CONTRIBUTING.md#maintaining-the-manuals.
Delete if none. -->

<!-- Before requesting review on a library PR, replace each `…` below with `changed`, `checked`,
`declined`, or `n/a`, a dash, and a 1–2 sentence note (a skipped check is `declined — not run`;
non-library PRs may delete this block or answer `n/a`). Agents using `gh pr create --body` copy the
`Quality pass:` block in, or post/update it in a PR comment. -->

Quality pass:
- Q1 Reuse (Mathlib / CSLib / CslibFrontier defs, theorems, private siblings, open PRs): …
- Q2 Shipped tactics & combinators (check `CslibFrontier/Tactic/` and module docstrings for this area; explain any bypass): …
- Q3 Hypotheses, generality & boundary values (statement counterexamples—not helper preconditions—derived vs junk guards, `Nat.sInf` → `ℕ∞` unless nonemptiness is proved, scope, `=` vs `≤`, non-vacuous predicates/bounds, concrete regime check (error/union bound < 1) & generality per `policy/taste.md` and `policy/statements.md`): …
- Q4 Proof structure, symmetry, length & imports (`proof_lengths.py --base`/`--file-totals`, `;`-packing & long `example`s; splits; no `def := by`/avoidable `import all`; prune dead `private`s & unused/proof-only/heavy-leaf `public import`s across lib/tests per `policy/build-and-files.md`): …
- Q5 Public surface, callers & faithfulness (callers, placement & deleting old names/wrappers on moves per `policy/taste.md`; opaque `public` `def` API; admitted-class & non-vacuity witnesses per `policy/statements.md`; headlines, cost & `noncomputable`): …

## Validation

<!-- Give checks and outcomes, or link existing CI/review evidence. State material limitations.
For library changes, link the duplication notices for the reviewed revision and record resolutions
of relevant candidates (or link the existing explanation), including skipped/incomplete coverage.
For changes to procedure or registry pages, include the relevant excerpt/link checks and Lean
example checks.
Omit items that do not apply; do not claim review that has not happened. -->

## AI assistance

<!-- Name the tools and how they were used, or say none. -->
