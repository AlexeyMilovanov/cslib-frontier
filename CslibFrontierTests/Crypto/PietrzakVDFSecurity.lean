/-
Copyright (c) 2026 Contributors to the cslib-frontier Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.PietrzakVDF.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level Pietrzak VDF over `(ZMod N)ˣ ⧸ {±1}`: unit, boundary, and soundness tests

Client and regression checks for
[Scheme.lean](../../CslibFrontier/Crypto/Computational/PietrzakVDF/Scheme.lean),
[Security.lean](../../CslibFrontier/Crypto/Computational/PietrzakVDF/Security.lean), and
[Concrete.lean](../../CslibFrontier/Crypto/Computational/PietrzakVDF/Concrete.lean):

* Signed-unit quotient (`SignedUnit N := (ZMod N)ˣ ⧸ {±1}`) arithmetic, `wordProve`, and
  `wordVerify` on `N = 15, 21`.
* Concrete Fiat–Shamir dishonest-round localization (`findDishonestRound`) and fork extraction
  (`vdfForkExtract`) extracting order-4 element `(2, 4)` modulo `15` from valid proofs on
  challenges `0` and `4` for the false claim `(1, 4)`.
* Concrete instantiation of `SignedLowOrderHard.pietrzakFSSoundness_step_of_signedLowOrderHard` with
  `rounds := fun _ => 2`, `challengeBits := id`, and an adaptive PPT adversary, plus the
  unconditional degenerate instantiation at `setup := fun _ => PMF.pure 3` (`N ≤ 3`).
* Concrete `< 1` Fiat–Shamir error regime (`pietrzakFSConcreteError_lt_one`), concrete
  `WithinSignedLowOrderControl` witness/refutation instantiation
  (`not_signedLowOrder_succWithin_of_witness`), and `0`-query modulus-`15` sharpness
  (`pietrzakZeroQueryMod15Forger`, `not_pietrzakFSSoundness_const_15`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PietrzakVDFSecurity

open Cslib Cslib.Crypto Cslib.Crypto.PietrzakVDF Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Signed-unit arithmetic and VDF completeness checks -/

example : absMod 15 14 = 1 ∧ absMod 15 11 = 4 ∧
    isSignedUnit 15 14 = false ∧ isSignedUnit 15 4 = true := by
  decide

example : signedMul 15 4 4 = 1 ∧ signedPow 15 2 4 = 1 ∧
    signedPow 15 2 2 = 4 ∧ wordEval 15 2 2 = 1 := by
  decide

example : wordProve 15 2 2 [1, 1] = [1, 4] ∧
    wordVerify 2 ⟨15, 2, 1⟩ ⟨[1, 4]⟩ [1, 1] = true := by
  decide

example : wordVerify 2 ⟨21, 2, wordEval 21 2 2⟩ ⟨wordProve 21 2 2 [3, 5]⟩ [3, 5] = true := by
  decide

/-! ### Concrete dishonest-round localization and fork extraction -/

-- On `N = 15, k = 1, x = 1`, the true VDF output is `wordEval 15 1 1 = 1`. The false claim
-- `(1, 4)` with midpoint `μ = 2` passes verification on both `r₁ = 0` and `r₂ = 4`.
example : wordEval 15 1 1 = 1 ∧
    wordVerify 1 ⟨15, 1, 4⟩ ⟨[2]⟩ [0] = true ∧
    wordVerify 1 ⟨15, 1, 4⟩ ⟨[2]⟩ [4] = true := by
  decide

private theorem signedInv_15_one : signedInv 15 1 = 1 := by
  have h1 : isSignedUnit 15 1 = true := by decide
  have hi := signedUnitOf_signedInv h1
  rw [signedUnitOf_one (by decide : 1 < 15), inv_one] at hi
  exact signedUnitOf_inj (isSignedUnit_signedInv h1) h1
    (hi.trans (signedUnitOf_one (by decide)).symm)

example :
    let w := findDishonestRound 15 1 1 4 [2] [0]
    w.found = true ∧ w.round = 0 ∧ w.curX = 1 ∧ w.curY = 4 ∧ w.midpoint = 2 := by
  decide

example :
    let p₁ : VdfForkPassOut := ⟨1, 0, 1, 4, 2, 0⟩
    let p₂ : VdfForkPassOut := ⟨1, 0, 1, 4, 2, 4⟩
    vdfForkExtract 0 15 (fun _ => 1) p₁ p₂ = (2, 4) ∧
      isSignedLowOrderSolution 15 (2, 4) = true := by
  refine ⟨?_, by decide⟩
  simp only [vdfForkExtract,
    show wordIterSquare 15 1 (2 ^ ((fun _ : ℕ => 1) 0 - (0 + 1))) = 1 from by decide,
    signedInv_15_one]
  decide

-- Mismatched pass tags or equal challenges yield no extracted witness (`(0, 0)`).
example :
    vdfForkExtract 0 15 (fun _ => 1) ⟨0, 0, 1, 4, 2, 0⟩ ⟨1, 0, 1, 4, 2, 4⟩ = (0, 0) ∧
    vdfForkExtract 0 15 (fun _ => 1) ⟨1, 0, 1, 4, 2, 0⟩ ⟨2, 0, 1, 4, 2, 4⟩ = (0, 0) ∧
    vdfForkExtract 0 15 (fun _ => 1) ⟨1, 0, 1, 4, 2, 4⟩ ⟨1, 0, 1, 4, 2, 4⟩ = (0, 0) := by
  decide

/-! ### Concrete soundness instantiation and adaptive adversary client -/

/-- Adaptive PPT adversary that queries the Fiat–Shamir oracle at round `0` on claim `(1, 4)` with
midpoint `2` and outputs `[2, ofBits ans]` as a candidate 2-round proof. -/
private def adaptivePietrzakAdv : PietrzakFSAdversary := fun n N => do
  let q := encVdfChallengeQuery ⟨N, 0, 1, 4, 2⟩
  let ans ← List.take n <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)
  return (1, 4, ⟨[2, ofBits ans]⟩)

private theorem adaptivePietrzakAdv_ppt : adaptivePietrzakAdv.IsOraclePPT := by
  realize_ppt [PietrzakFSAdversary.IsOraclePPT, adaptivePietrzakAdv]

/-- Concrete soundness theorem for 2-round word Pietrzak VDF with `n`-bit challenges under
`SignedLowOrderHard`. -/
private theorem pietrzakFSSoundness_twoRounds (setup : ℕ → PMF ℕ)
    (hHard : SignedLowOrderHard setup)
    (hsetup : ∃ cN dN : ℕ, ∀ n, ∀ N ∈ (setup n).support,
      (encNat N).length ≤ cN * (n + 1) ^ dN) :
    PietrzakFSSoundness setup (fun _ => 2) id :=
  hHard.pietrzakFSSoundness_step_of_signedLowOrderHard hsetup
    (ComputableInPolyTime.const 2)
    (PolyBounded.of_forall_le 4 0 fun _ => by simp)
    ComputableInPolyTime.id'
    negligible_one_div_two_pow

example (setup : ℕ → PMF ℕ) (hHard : SignedLowOrderHard setup)
    (hsetup : ∃ cN dN : ℕ, ∀ n, ∀ N ∈ (setup n).support,
      (encNat N).length ≤ cN * (n + 1) ^ dN) :
    Negligible fun n =>
      Game.succProbability (pietrzakFSGame setup (fun _ => 2) id adaptivePietrzakAdv n) :=
  pietrzakFSSoundness_twoRounds setup hHard hsetup adaptivePietrzakAdv adaptivePietrzakAdv_ppt

-- Unconditional degenerate instantiation on `N = 3` (`SignedLowOrderHard` holds vacuously).
example : PietrzakFSSoundness (fun _ => PMF.pure 3) (fun _ => 2) id := by
  refine pietrzakFSSoundness_twoRounds (fun _ => PMF.pure 3)
    (signedLowOrderHard_const_le_three (by decide)) ⟨(encNat 3).length, 0, ?_⟩
  intro n N hN
  obtain rfl : N = 3 := by simpa using hN
  simp

/-! ### Concrete regimes, finite-control witness refutations, and modulus-15 sharpness -/

example : pietrzakFSConcreteError 3 4 (1 / 16 : ℝ≥0) < 1 :=
  pietrzakFSConcreteError_lt_one (by norm_num) (by norm_num)

example :
    ∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ n, WithinSignedLowOrderControl n B (fun _ _ => pure (4, 2))) ∧
      ¬ Game.SuccWithin (signedLowOrderGame (fun _ => PMF.pure 15))
          WithinSignedLowOrderControl (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨B, hBpoly, hB⟩ := Probability.ControlTime.exists_withinControlProfile_of_isPPTOn
    ((ComputableInPolyTime.const (4, 2) :
      ComputableInPolyTime _ (encProd encUnary encNat) (encProd encNat encNat)).isPPTOn)
  exact ⟨B, hBpoly, hB, not_signedLowOrder_succWithin_of_witness (fun _ => PMF.pure 15)
    (by decide : isSignedLowOrderSolution 15 (4, 2) = true) (hB 0) (by norm_num)⟩

example (n : ℕ) :
    (1 / 2 : ℝ≥0) ≤
      Game.succProbability (pietrzakFSGame (fun _ => PMF.pure 15) (fun _ => 2) (fun _ => 1)
        (pietrzakZeroQueryMod15Forger (fun _ => 2)) n) ∧
    (∀ N, (pietrzakZeroQueryMod15Forger (fun _ => 2) n N).IsQueryBounded 0) ∧
    (pietrzakZeroQueryMod15Forger (fun _ => 2)).IsOraclePPT ∧
    ¬ PietrzakFSSoundness (fun _ => PMF.pure 15) (fun _ => 2) (fun _ => 1) := by
  refine ⟨?_, isQueryBounded_pietrzakZeroQueryMod15Forger _ n,
    isPPT_pietrzakZeroQueryMod15Forger (ComputableInPolyTime.const 2),
    not_pietrzakFSSoundness_const_15 (ComputableInPolyTime.const 2)
      (Filter.Eventually.of_forall fun _ => ⟨by decide, by decide⟩)⟩
  simpa using succProbability_pietrzakFSGame_zeroQueryMod15_ge
    (fun _ => PMF.pure 15) (fun _ => 2) (fun _ => 1) n (by decide) (by decide)

end CslibFrontierTests.Crypto.PietrzakVDFSecurity
