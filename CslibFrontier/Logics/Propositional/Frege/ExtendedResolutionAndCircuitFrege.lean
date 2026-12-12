/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module  -- shake: keep-all
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.Basic
public import CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.EFToCF
public import CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.CFToER
public import CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.ERToEF

/-!
# Zero-`Real` Tseitin Extended Resolution, Circuit Frege, and Three-Way `EF ↔ CF ↔ ER` Equivalence

Strictly zero-`Real`, zero-`Complex`, zero-`noncomputable` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of Tseitin's Extended Resolution (`ER`) [Tseitin1983]
and extension-free DAG Circuit Frege (`CF`) [Krajicek1995, Jerabek2004], establishing soundness,
completeness, and the complete width-independent quantitative simulation cycle
`EF ≤_p CF ≤_p ER ≤_p EF` (`80 (s + 1)²`, `100 (s + 1)²`, `10^7 (s + 1)^4`) [CookReckhow1979].

## Submodules

* `CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.Basic`:
  `ER` and `CF` definitions, soundness, inclusion `Resolution ≤ ER`, and completeness of `ER`.
* `CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.EFToCF`:
  internal DAG compilation, factor-`1` inclusion `Frege ≤ CF`, and quadratic simulation `EF → CF`.
* `CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.CFToER`:
  quadratic simulation `CF → ER`.
* `CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.ERToEF`:
  width-free quartic simulation `ER → EF`.

## Main definitions

* `Cslib.Logic.PL.ER.ExtDef`, `Cslib.Logic.PL.ER.ExtDef.clauses`, `Cslib.Logic.PL.ER.ValidExtSeq`,
  `Cslib.Logic.PL.ER.RefutableInSize`: Tseitin Extended Resolution.
* `Cslib.Logic.PL.CF.PropGate`, `Cslib.Logic.PL.CF.PropCircuit`,
  `Cslib.Logic.PL.CF.PropCircuit.gateCount`, `Cslib.Logic.PL.CF.PropCircuit.wireFormula`,
  `Cslib.Logic.PL.CF.PropCircuit.toFormula`, `Cslib.Logic.PL.CF.dagSize`,
  `Cslib.Logic.PL.CF.IsProof`, `Cslib.Logic.PL.CF.RefutableInSize`: extension-free DAG Circuit
  Frege.

## Main results

* `Cslib.Logic.PL.ER.RefutableInSize.not_satisfiable`,
  `Cslib.Logic.PL.ER.RefutableInSize.of_resolution`,
  `Cslib.Logic.PL.ER.exists_refutableInSize_iff_not_satisfiable`: soundness, factor-`1` inclusion
  `Resolution ≤ ER`, and refutational completeness of Extended Resolution.
* `Cslib.Logic.PL.CF.RefutableInSize.not_exists_eval`,
  `Cslib.Logic.PL.CF.RefutableInSize.of_frege`: soundness of Circuit Frege and factor-`1` inclusion
  from `Frege.proofSize`-measured Frege derivations.
* `Cslib.Logic.PL.EF.RefutableInSize.toCF`: quadratic simulation `EF → CF` (`80 * (s + 1) ^ 2`).
* `Cslib.Logic.PL.CF.RefutableInSize.toER`: quadratic simulation `CF → ER` (`100 * (s + 1) ^ 2`).
* `Cslib.Logic.PL.ER.RefutableInSize.toEF`: width-free quartic simulation `ER → EF`
  (`10 ^ 7 * (s + 1) ^ 4`).

## Implementation notes

This umbrella module re-exports the four cohesive submodules above while preserving the zero-`Real`
and zero-`Complex` import invariant (`assert_not_exists Real`, `assert_not_exists Complex`).

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*, Section 4][CookReckhow1979]
* [E. Jeřábek, *Dual weak pigeonhole principle, Boolean complexity, and derandomization*,
  Section 2][Jerabek2004]
* [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*,
  Section 4.5][Krajicek1995]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

assert_not_exists Real
assert_not_exists Complex
