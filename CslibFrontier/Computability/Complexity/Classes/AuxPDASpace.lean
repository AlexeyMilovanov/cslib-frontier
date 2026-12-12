/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module -- shake: keep-all
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.AuxPDASpace.Basic
public import CslibFrontier.Computability.Complexity.Classes.AuxPDASpace.Cook
public import CslibFrontier.Computability.Complexity.Classes.AuxPDASpace.UpperBound

/-!
# Cook's theorem (1971): `P = DetAuxPDASpace(O(log n)) = AuxPDASpace(O(log n))`

Umbrella module re-exporting Cook's classical characterization of deterministic polynomial time by
unbounded-time logarithmic-space auxiliary pushdown automata [Cook1971]:

$$\mathsf{P} = \mathsf{DetAuxPDASpace}(\log_2 n) = \mathsf{AuxPDASpace}(\log_2 n)$$

for every injective binary encoding `enc : α ↪ List Bool`, on canonical native `Turing.AuxPDA`
machines (stack uncharged, no explicit time bound beyond halting) and `Cslib.Complexity.P`.

## Module layout

* `AuxPDASpace.Basic`: `Turing.AuxPDA.IsDeterministic`, `RecognizesInSpace`, `DecidesInSpace`,
  determinism path lemmas, `AuxPDASpace`, `DetAuxPDASpace`, and the basic inclusions
  `DetAuxPDASpace s ⊆ AuxPDASpace s` and `LogCFL ⊆ AuxPDASpace(log₂ n)`.
* `AuxPDASpace.UpperBound`: finite realizability closure and the alternating logspace game proving
  `mem_AL_of_auxPDA_recognizesInSpace` (`AuxPDASpace(log₂ n) ⊆ AL ⊆ P`, valid even for non-halting
  recognizers).
* `AuxPDASpace.DetPdaCompiler`: generic compiler from abstract deterministic pushdown query
  machines (`DetPushdownQueryMachine`) into native deterministic `Turing.AuxPDA`.
* `AuxPDASpace.Cook`: deterministic tableau-game DFS lower bound (`P ⊆ DetAuxPDASpace(log₂ n)`)
  and Cook's three characterization equalities.

## Main definitions

* `Turing.AuxPDA.IsDeterministic`: right-unique transition relation on `Turing.AuxPDA`.
* `Turing.AuxPDA.RecognizesInSpace`, `Turing.AuxPDA.DecidesInSpace`: space-only `AuxPDA`
  recognition and halting decision (stack uncharged, unbounded time).
* `Cslib.Complexity.AuxPDASpace`, `Cslib.Complexity.DetAuxPDASpace`: unbounded-time space-bounded
  nondeterministic and deterministic auxiliary pushdown complexity classes.

## Main results

* `Cslib.Complexity.DetAuxPDASpace_subset_AuxPDASpace`: deterministic `AuxPDA` space lies in
  nondeterministic `AuxPDA` space.
* `Cslib.Complexity.LogCFL_subset_AuxPDASpace_log`: polynomial-clock `LogCFL` lies in
  unbounded-time `AuxPDASpace(log₂ n)`.
* `Cslib.Complexity.mem_AL_of_auxPDA_recognizesInSpace`: every logspace `AuxPDA` recognizer
  (halting not required) lies in `AL`.
* `Cslib.Complexity.DetAuxPDASpace_log_eq_P`: **`DetAuxPDASpace(log₂ n) = P`** [Cook1971].
* `Cslib.Complexity.AuxPDASpace_log_eq_P`: **`AuxPDASpace(log₂ n) = P`** [Cook1971].
* `Cslib.Complexity.DetAuxPDASpace_log_eq_AuxPDASpace_log`:
  **`DetAuxPDASpace(log₂ n) = AuxPDASpace(log₂ n)`** [Cook1971].

## Implementation notes

This umbrella re-exports the public complexity-class definitions and theorems from `Basic`,
`UpperBound`, and `Cook` while keeping the internal deterministic pushdown query machine compiler
in `AuxPDASpace.DetPdaCompiler` modularly separated.

## References

* [S. A. Cook, *Characterizations of Pushdown Machines in Terms of Time-Bounded Computers*,
  JACM 18(1), 1971][Cook1971]
* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
* [I. H. Sudborough, *On the tape complexity of deterministic context-free languages*]
  [Sudborough1978]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/
