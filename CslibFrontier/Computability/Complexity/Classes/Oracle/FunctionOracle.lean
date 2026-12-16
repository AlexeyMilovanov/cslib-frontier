/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution

/-!
# Polynomial time with a function oracle

Library infrastructure generalizing `Cslib.Complexity.PWithOracle` and
`Cslib.Complexity.NPWithOracle` from one-bit language oracles to function oracles: oracle access
to a function `V : List Bool → List Bool`, answering a query `q` with the word `V q`, which may be
an arbitrary bit string.

When `V` is computable in polynomial time relative to an oracle language `A`, stateless open
substitution (`Cslib.Probability.IsOraclePPTOn.interpret_preprocess_open`) replaces each call to
`V` by the `A`-oracle program computing `V`, without needing a separate reply-length cap. Hence
`PWithFunctionOracle V enc ⊆ PWithOracle A enc` and
`NPWithFunctionOracle V enc ⊆ NPWithOracle A enc`.

## Main definitions

* `Cslib.Complexity.PWithFunctionOracle`: polynomial time with replies that are words.
* `Cslib.Complexity.NPWithFunctionOracle`: nondeterministic polynomial time with replies that are
  words.

## Main results

* `Cslib.Complexity.ComputableInPolyTimeWithOracle.of_functionOracle`: a function oracle
  computable in polynomial time relative to an oracle language can be replaced by that language.
* `Cslib.Complexity.PWithFunctionOracle_subset_PWithOracle`,
  `Cslib.Complexity.NPWithFunctionOracle_subset_NPWithOracle`: `P` and `NP` with a function oracle
  computable in polynomial time relative to `A` lie inside `P^A` and `NP^A`.
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

/-- **Replacing a function oracle by an oracle language.** Let the function `V` on words be
computable in polynomial time relative to the oracle language `A`. Then what a strict oracle-PPT
program computes with its requests answered by `V` is computable in polynomial time relative to
`A`: each request is answered by running the program for `V` against `A`. The replies of `V` may be
long words; `Cslib.Complexity.ComputableInPolyTimeWithOracle.of_mem_PWithOracle` is the case of
one-bit replies for Boolean outputs. -/
theorem ComputableInPolyTimeWithOracle.of_functionOracle {α β : Type} {A : Set (List Bool)}
    {V : List Bool → List Bool} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hV : ComputableInPolyTimeWithOracle A V encBits encBits)
    {program : α → WordQueryComp Unit β}
    (hprogram : IsOraclePPTOn input output
      fun a => OracleComp.interpret ProbOracleComp.query (program a)) :
    ComputableInPolyTimeWithOracle A
      (fun a => OracleComp.interpret (m := Id) (fun q => V q.2) (program a)) input output := by
  obtain ⟨inner, hinner, hinner_eq⟩ := hV
  refine ⟨fun a => OracleComp.interpret (fun q => inner q.2) (program a), ?_, fun a => ?_⟩
  · have hhandler : IsOraclePPTOn (encStatelessHandlerCall input encUnit) encBits
        fun p : α × (Unit × List Bool) =>
          OracleComp.interpret ProbOracleComp.query (inner p.2.2) :=
      hinner.isOraclePPTOn.preprocess
        ((ComputableInPolyTime.snd encUnit encBits).comp (.snd input _))
    refine IsOraclePPTOn.isOraclePolyTimeOn ?_
    simpa only [id, OracleComp.interpret_interpret, ProbOracleComp.interpret_query] using
      hprogram.interpret_preprocess_open (operationEncoding := encUnit)
        (handler := fun _ q => OracleComp.interpret ProbOracleComp.query (inner q.2))
        (prepare := id) .id' hhandler
  · simp only [OracleComp.interpret_interpret, hinner_eq]

/-- The problems decidable in polynomial time when each request is answered by the word that the
function `V` assigns to the requested word: `Cslib.Complexity.PWithOracle` with replies that are
words rather than single bits. -/
@[expose]
def PWithFunctionOracle {α : Type} (V : List Bool → List Bool) (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ program : α → WordQueryComp Unit Bool,
    IsOraclePPTOn enc encBool (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
      ∀ a, a ∈ L ↔ OracleComp.interpret (m := Id) (fun q => V q.2) (program a) = true}

/-- A function oracle that is computable in polynomial time relative to the oracle language `A`
gives nothing beyond polynomial time relative to `A`. -/
theorem PWithFunctionOracle_subset_PWithOracle {α : Type} {A : Set (List Bool)}
    {V : List Bool → List Bool} (hV : ComputableInPolyTimeWithOracle A V encBits encBits)
    (enc : α ↪ List Bool) : PWithFunctionOracle V enc ⊆ PWithOracle A enc := by
  rintro L ⟨program, hprogram, hL⟩
  exact ⟨_, .of_functionOracle hV hprogram, hL⟩

/-- The projections of polynomially balanced witness sets decidable in polynomial time when each
request is answered by the word that the function `V` assigns to the requested word:
`Cslib.Complexity.NPWithOracle` with replies that are words rather than single bits. -/
@[expose]
def NPWithFunctionOracle {α : Type} (V : List Bool → List Bool) (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ W : Set (α × List Bool), PolyBalanced enc W ∧
    W ∈ PWithFunctionOracle V (encProd enc encBits) ∧ Prod.fst '' W = L}

/-- A function oracle that is computable in polynomial time relative to the oracle language `A`
gives nothing beyond nondeterministic polynomial time relative to `A`. -/
theorem NPWithFunctionOracle_subset_NPWithOracle {α : Type} {A : Set (List Bool)}
    {V : List Bool → List Bool} (hV : ComputableInPolyTimeWithOracle A V encBits encBits)
    (enc : α ↪ List Bool) : NPWithFunctionOracle V enc ⊆ NPWithOracle A enc :=
  fun _ ⟨W, hW, hWP, hL⟩ => ⟨W, hW, PWithFunctionOracle_subset_PWithOracle hV _ hWP, hL⟩

end Cslib.Complexity
