/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.VMWSimulation.PairChannel
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.VMWSimulation.Correctness

/-!
# van Melkebeek–Watson pair-of-paths simulation (`BQTISP_RAM ⊆ PrTISP_RAM`)

Umbrella module re-exporting the abstract pair-of-paths channel simulation
(`VMWSimulation.PairChannel`) and the end-to-end Word-RAM inclusion theorems
(`VMWSimulation.Correctness`) following [vanMelkebeekWatson2012]; internal compiler and
execution helpers (`RandBlock`, `Compiler`, `GateExec`) stay out of the public surface.

## Proof overview

1. **Exact pair-of-paths channel identity (`VMWSimulation.PairChannel`):**
   Maintaining two classical `q`-bit basis configurations `(x, x')`, a parity sign bit `σ`, and an
   active flag, every well-formed `ChannelOp` updates `(x, x', σ)` via at most two fair coins:
   classical gates act deterministically on both paths, Hadamard gates branch both paths with
   phase `(-1)^(x_t b + x'_t b')`, mid-circuit measurements and resets abort cross-terms with
   `x_t ≠ x'_t` (contributing zero bias), and classically controlled Hadamards draw a balancing
   coin on the `0`-branch so that every branching operation multiplies the tracked signed
   expectation matrix by `1 / 2` uniformly. Combining this trace with an equal-weight `-1 / 2`
   threshold-shift branch yields exact acceptance probability
   `1 / 2 + (acceptProb q ops - 1 / 2) / 2 ^ (branchCount ops + 2)` with zero amplitude rounding
   and zero deferred-measurement ancilla blowup.
2. **Machine-checked Word-RAM compiler (`VMWSimulation.Compiler`, `GateExec`, `Correctness`):**
   At word size `w ≥ logWidth (k + 2) n`, the simulator executes the classical controller at
   effective width `w - 2` (so all controller addresses and qubit indices lie below `2 ^ (w - 2)`)
   and stores the two qubit registers `x` and `x'` in the disjoint high memory blocks starting at
   `2 ^ (w - 1)` and `2 ^ (w - 1) + 2 ^ (w - 2)`, maintaining `diffCount = |{j < q | x_j ≠ x'_j}|`
   in `O(1)` time per operation. Within the random-access Word-RAM model (unit-cost indirect
   addressing on `O(log n)`-bit words), this achieves `O(t)` instructions and `O(s)` written words
   on `Basis.standard` (`BQTISP_RAM_subset_PrTISP_RAM`).

## Model scope

Relative to [vanMelkebeekWatson2012] (which simulates general multi-tape quantum
Turing machines with algebraic/approximable transition amplitudes in
`PrTISP(O(t log t), O(s + log t))` bit-space), the formalized word-RAM theorem
`BQTISP_RAM_subset_PrTISP_RAM` has three explicit scope differences:

1. **Measurement-oblivious classical controller:** `BQTISP_RAM`'s classical word-RAM controller is
   deterministic and cannot branch on or store mid-circuit measurement outcomes; feedback is
   restricted to local `condNot` and `condHadamard` operations on the qubit register.
   In particular, Branch 1 replays the controller deterministically to match `branchCount` without
   requiring a separate step/branch counter or constructibility hypotheses.
2. **Restricted real dyadic gate basis:** quantum operations use `{H, NOT, CNOT, Toffoli}` plus
   mid-circuit `measure`, `reset`, `condNot`, and `condHadamard`, whose amplitudes lie in
   `ℤ[1/√2]` with exact dyadic path-sum weights (no amplitude rounding).
3. **Word-RAM word-space vs. Turing-machine bit-space:** space counts distinct written memory words
   plus active qubits (`W.card + q`) at logarithmic word width `w ≥ logWidth k n`, so within the
   word-RAM model the simulation directly achieves `O(t)` instructions and `O(s)` words.

## Main definitions

* `Cslib.Quantum.PairState`, `Cslib.Quantum.pairStepPMF`, `Cslib.Quantum.pairRunPMF`,
  `Cslib.Quantum.pairReadoutPMF`, `Cslib.Quantum.shiftBranchPMF`, `Cslib.Quantum.vmwAcceptPMF`:
  abstract pair-of-paths channel simulator.
* `Cslib.Quantum.signedExpectMat`: signed expectation matrix of a `PairState` distribution.

## Main results

* `Cslib.Quantum.signedExpectMat_bind_pairStepPMF`, `Cslib.Quantum.signedExpectMat_pairRunPMF`:
  exact single-step and multi-step matrix invariants
  `signedExpectMat (pairRunPMF q ops (pairInit q)) = (2 ^ ops.branchCount)⁻¹ • evalDM q ops`.
* `Cslib.Quantum.vmwAcceptProb_eq`, `Cslib.Quantum.half_lt_vmwAcceptProb_iff`: exact acceptance
  bias identity and strict-majority threshold preservation.
* `Cslib.Complexity.BQTISP_RAM_subset_FairPrTISP_RAM`,
  `Cslib.Complexity.BQTISP_RAM_subset_PrTISP_RAM`: tight fair-coin word-RAM inclusions
  `BQTISP_RAM .standard enc t s ⊆ FairPrTISP_RAM .standard enc t s ⊆ PrTISP_RAM .standard enc t s`.

## Implementation notes

* The formalization is organized into five cohesive submodules under `VMWSimulation/`:
  `PairChannel` (abstract density-matrix path sum), `RandBlock` (loop-free randomized Word-RAM
  Hoare rules), `Compiler` (fixed-stride gadgets, `compileVMW`, and simulation invariants),
  `GateExec` (Branch-0 quantum gadget proofs), and `Correctness` (two-branch simulation and
  headline complexity inclusions).

## References

* [D. van Melkebeek, T. Watson, *Time-Space Efficient Simulations of Quantum
  Computations*][vanMelkebeekWatson2012]
* [L. Fortnow, J. Rogers, *Complexity limitations on quantum computation*][FortnowRogers1999]
* [J. Watrous, *On the complexity of simulating space-bounded quantum computations*][Watrous2003]
-/
