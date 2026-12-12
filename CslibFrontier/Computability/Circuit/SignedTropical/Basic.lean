/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SignedTropical.Defs
public import CslibFrontier.Computability.Circuit.SignedTropical.Limits
public import CslibFrontier.Computability.Circuit.SignedTropical.Transforms
public import CslibFrontier.Computability.Circuit.SignedTropical.ICNN

/-!
# Signed-input extended scalar tropical circuits, homogenization, face restriction, and ICNNs

Umbrella module re-exporting **signed-input extended scalar tropical circuits** over
`(min, max, +, ·_{≥ 0}, ±x, ℝ)` in the `Cslib.Circuits` straight-line program framework:

* `CslibFrontier.Computability.Circuit.SignedTropical.Defs`: circuit operations `Op`, signature
  `signature`, real semantics `interpretation` / `evalWire` / `evalCircuit`, the seven complexity
  counts `(s_+, s_max, W_max, s_min, W_min, q_min, q_max)`, comparison structures `StatsLe` /
  `StatsEq` / `StatsSwapped`, and structural predicates `IsBiasFree`, `IsNoZeroScale`, and
  `IsMonotoneSingleVar`.
* `CslibFrontier.Computability.Circuit.SignedTropical.Limits`: recession homogenization and
  `0 · g` elimination (`homogenizeCircuit`, `homogenize_recession_tendsto`,
  `homogenize_eq_target`), together with exact finite-real directional-derivative face restriction
  (`faceRestrictDir`, `faceRestrictDir_tendsto`).
* `CslibFrontier.Computability.Circuit.SignedTropical.Transforms`: input pullback / zero-padding
  (`mapInputsOpt`), negation involutions (`negateCircuit`, `negateCircuitNegInput`), and affine
  leaf translation (`addAffineLeaf`).
* `CslibFrontier.Computability.Circuit.SignedTropical.ICNN`: exact embeddings of unrestricted
  signed-input Amos–Xu–Kolter ReLU-ICNNs (`ReLUICNN`) and input-convex maxout networks
  (`MaxoutICNN`) into pure `max`-circuits (`G_min = ∅`).

## Main definitions

* `Cslib.Circuits.SignedTropical.Op`, `Cslib.Circuits.SignedTropical.signature`,
  `Cslib.Circuits.SignedTropical.interpretation`, `Cslib.Circuits.SignedTropical.evalCircuit`
* `Cslib.Circuits.SignedTropical.circuitAddGates`, `Cslib.Circuits.SignedTropical.circuitMaxGates`,
  `Cslib.Circuits.SignedTropical.circuitMaxWires`, `Cslib.Circuits.SignedTropical.circuitMinGates`,
  `Cslib.Circuits.SignedTropical.circuitMinWires`,
  `Cslib.Circuits.SignedTropical.circuitMinFanInProd`,
  `Cslib.Circuits.SignedTropical.circuitMaxFanInProd`
* `Cslib.Circuits.SignedTropical.StatsLe`, `Cslib.Circuits.SignedTropical.StatsEq`,
  `Cslib.Circuits.SignedTropical.StatsSwapped`, `Cslib.Circuits.SignedTropical.IsBiasFree`,
  `Cslib.Circuits.SignedTropical.IsNoZeroScale`,
  `Cslib.Circuits.SignedTropical.IsMonotoneSingleVar`
* `Cslib.Circuits.SignedTropical.homogenizeCircuit`, `Cslib.Circuits.SignedTropical.faceRestrictDir`
* `Cslib.Circuits.SignedTropical.mapInputsOpt`, `Cslib.Circuits.SignedTropical.negateCircuit`,
  `Cslib.Circuits.SignedTropical.negateCircuitNegInput`,
  `Cslib.Circuits.SignedTropical.addAffineLeaf`
* `Cslib.Circuits.SignedTropical.ReLUICNN`, `Cslib.Circuits.SignedTropical.MaxoutICNN`

## Main results

* `Cslib.Circuits.SignedTropical.homogenize_recession_tendsto`
* `Cslib.Circuits.SignedTropical.homogenize_eq_target`
* `Cslib.Circuits.SignedTropical.faceRestrictDir_tendsto`
* `Cslib.Circuits.SignedTropical.ReLUICNN.eval_toCircuit`
* `Cslib.Circuits.SignedTropical.ReLUICNN.toCircuit_complexity_le`
* `Cslib.Circuits.SignedTropical.MaxoutICNN.eval_toCircuit`
* `Cslib.Circuits.SignedTropical.MaxoutICNN.toCircuit_complexity_le`

## References

* [B. Amos, L. Xu, and J. Z. Kolter, *Input Convex Neural Networks*][AmosXuKolter2017]
* [C. Hertrich and M. Stargalla, *Tropical Circuits with Scalar Multiplication
  Gates*][HertrichStargalla2026]
* [S. Jukna and H. Seiwert, *Sorting Can Exponentially Speed Up Pure Dynamic
  Programming*][JuknaSeiwert2020]
-/
