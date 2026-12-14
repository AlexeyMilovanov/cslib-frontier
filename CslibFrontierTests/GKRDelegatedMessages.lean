/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

-- This execution test unfolds the implementation of the framed message handler.
import all CslibFrontier.Computability.Interactive.GKR.DelegatedMessages
meta import CslibFrontier.Computability.Interactive.GKR.DelegatedMessages
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

/-! # Truncation and prover state at a delegated GKR query -/

set_option linter.privateModule false

namespace CslibFrontierTests.GKRDelegatedMessages

open Cslib Cslib.Complexity Cslib.Probability Cslib.Interactive.GKR Turing.MultiTapeTM

/-- Each reply increments the state and supplies two message bits. -/
noncomputable abbrev ticking : Prover Unit where
  State := Nat
  init := 0
  respond _ s := PMF.pure ([true, false], s + 1)

/-- Both overlong replies advance the prover. Only the endorsement bit and the empty
child prefix reach the verifier. -/
theorem zero_reply_limit (q : LineEquation Unit) :
    ticking.run (LineEquation.withMessages (encFinEnum Unit)
      (fun _ => List.isEmpty <$> ProbOracleComp.query ((), [])) (fun _ => 0) q) 0 =
      PMF.pure (true, 2) := by
  simp [LineEquation.withMessages, LineEquation.queryMsg, Prover.run, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ticking, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]

private def sampleEq : LineEquation ℕ :=
  ⟨2, 1, 7, [3], [4], [5], 6, 1, 2⟩

run_cmd do
  let sameEq (a b : LineEquation ℕ) : Bool :=
    a.index == b.index && a.layer == b.layer && a.modulus == b.modulus &&
      a.point == b.point && a.left == b.left && a.right == b.right &&
      a.claim == b.claim && a.atZero == b.atZero && a.atOne == b.atOne
  let wNone := LineEquation.requestWord encNat sampleEq none
  let wSome := LineEquation.requestWord encNat sampleEq (some [true, false, true])
  match LineEquation.decodeRequestWord Decoder.nat wNone with
  | some (q, none) =>
    unless sameEq q sampleEq do throwError "decoded equation mismatch (none)"
  | _ => throwError "expected some (sampleEq, none)"
  match LineEquation.decodeRequestWord Decoder.nat wSome with
  | some (q, some msg) =>
    unless sameEq q sampleEq && msg == [true, false, true] do
      throwError "decoded equation/message mismatch (some)"
  | _ => throwError "expected some (sampleEq, some [true, false, true])"
  for bad in [encNat 0, encNat 42, encNatList [1, 2, 3], [], wNone.dropLast] do
    unless (LineEquation.decodeRequestWord Decoder.nat bad).isNone do
      throwError "expected none on non-request word {bad}"

end CslibFrontierTests.GKRDelegatedMessages
