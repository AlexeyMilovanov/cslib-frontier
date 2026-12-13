/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Sampler
import CslibFrontier.Computability.WordRAM.Randomized.Threshold
meta import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Sampler
meta import CslibFrontier.Languages.Probabilistic.Rational

/-!
# Concrete tests for `#NFA` sampling and Word RAM threshold draws

Checks the ambiguous-word count, single- and two-label independent thinning, median-based rate
updates, length-zero live paths, empty-slice and cap-breach guard paths, the one-replica
adaptive-rate counterexample, and a concrete Word RAM threshold draw.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace Cslib.Complexity.SharpNFA

-- The word 00 reaches the accepting state via either 1 or 2.
private def ambiguous : Instance where
  states := 4
  length := 2
  start := 0
  accept := 3
  transition i b j :=
    !b && ((i == 0 && (j == 1 || j == 2)) || ((i == 1 || i == 2) && j == 3))

example : acceptedWordCount ambiguous = 1 := by decide +kernel

example : acceptedWordCount { ambiguous with length := 1 } = 0 := by decide +kernel

example :
    ProbComp.evalRat (normalize (1 / 2) [([false], 1)]) [[false]] = 1 / 2 := by decide +kernel

-- This uses the same normalization as the layer sampler. In the paper's shared-draw version
-- both extensions would be retained with probability 1/2.
example :
    ProbComp.evalRat (normalize (1 / 2) [([false, false], 1), ([false, true], 1)])
      [[false, false], [false, true]] = 1 / 4 := by
  rw [normalize_two]
  decide +kernel

example : rateOfSamples ⟨2, 3, 8⟩ 1 (fun r => if r < 2 then 0 else 2) = 1 / 2 := by
  have htotals : batchTotals ⟨2, 3, 8⟩ (fun r => if r < 2 then 0 else 2) = [0, 4, 4] := rfl
  have hsort : ([0, 4, 4].mergeSort fun a b => decide (a ≤ b)) = [0, 4, 4] :=
    List.mergeSort_eq_self (· ≤ ·) (by decide)
  rw [rateOfSamples, htotals, median, hsort, rateOfCount]
  norm_num

example :
    ProbComp.evalRat (runCore { ambiguous with length := 0, accept := ambiguous.start } ⟨1, 1, 8⟩)
      1 = 1 := by
  decide +kernel

example :
    ProbComp.evalRat
      (runClippedCore { ambiguous with length := 0, accept := ambiguous.start } ⟨1, 1, 8⟩) 1 =
      1 := by
  decide +kernel

#guard ProbComp.evalRat (runCore ambiguous ⟨1, 1, 8⟩) 1 == 1

example : ProbComp.evalRat (runCore ambiguous ⟨1, 1, 1⟩) 0 = 1 := by
  rw [runCore_eq_pure_zero (Or.inl (by decide))]
  rfl

example : ProbComp.evalRat (runCore { ambiguous with length := 1 } ⟨1, 1, 8⟩) 0 = 1 := by
  rw [runCore_eq_pure_zero (Or.inr (by decide))]
  rfl

example : ProbComp.evalRat (runClippedCore ambiguous ⟨1, 1, 1⟩) 0 = 1 := by
  rw [runClippedCore_eq_pure_zero (Or.inl le_rfl)]
  rfl

example : ProbComp.evalRat (runClippedCore { ambiguous with length := 1 } ⟨1, 1, 8⟩) 0 = 1 := by
  rw [runClippedCore_eq_pure_zero (Or.inr (by decide))]
  rfl

#guard ProbComp.evalRat (runClippedCore ambiguous ⟨1, 1, 8⟩) 1 == 1

-- Each replica exceeds its budget before reaching the final layer.
#guard ProbComp.evalRat (runClippedCore ambiguous ⟨1, 1, 2⟩) 1 == 1

private def twoWords : Instance where
  states := 3
  length := 2
  start := 0
  accept := 2
  transition i b j := (i == 0 && j == 1) || (i == 1 && j == 2 && !b)

-- With one replica, observing the rate 1/4 at the last state tells us that both words arrived
-- at that state before the final thinning. A separately generated sample of rate 1/4 does not
-- encode this observation.
private def adaptiveTrial : ProbComp (Bool × Bool) := do
  let first ← sampleState twoWords ⟨1, 1, 8⟩ #[⟨1, #[[[]]]⟩] ⟨1, by decide +kernel⟩
  let last ← sampleState twoWords ⟨1, 1, 8⟩ #[⟨1, #[]⟩, first] ⟨2, by decide +kernel⟩
  pure (last.rate == 1 / 4, (last.replicas[0]?.getD []).length == 2)

#guard ProbComp.evalRat (Prod.fst <$> adaptiveTrial) true == 1 / 4
#guard ProbComp.evalRat adaptiveTrial (true, true) == 1 / 16

end Cslib.Complexity.SharpNFA

namespace Cslib.WordRAM

open scoped ENNReal

private def oneThirdInput : Data 4 := ⟨![2, 1, 0, 0], fun _ => 0⟩

example :
    ((evalRand 2 ((thresholdSample (B := .standard) 0 1 2 3).program 3)
      5 ⟨0, oneThirdInput⟩).map RandCfg.accepts) true = (1 : ℝ≥0∞) / 3 := by
  have h := (thresholdSample_program (B := .standard) (w := 2) (x := oneThirdInput)
    (bound := 0) (threshold := 1) (scratch := 2) (out := 3)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)).2.2
  rw [h, show oneThirdInput.regs 1 = 1 from rfl,
    show oneThirdInput.regs 0 + 1 = 3 from rfl]
  norm_num

end Cslib.WordRAM
