/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Encryption.CCA.NonAdaptive
import CslibFrontierTests.Crypto.AssumptionNonvacuity

/-! Nonvacuity and Phase-2 query-budget boundary checks for non-adaptive 1CCA security
(`Encryption.INDCCA1On`): sending the plaintext is not non-adaptive 1CCA secure, a Phase-1
decryption query does not violate the Phase-2 zero-budget condition, and a Phase-2 decryption query
does. The file is not a `module` because it imports the non-module `AssumptionNonvacuity`. -/

namespace CslibFrontierTests.Crypto.NonAdaptiveCCA

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Turing.MultiTapeTM
open CslibFrontierTests.Crypto.AssumptionNonvacuity

/-- **Sending the plaintext bit is not non-adaptive 1CCA secure**, for any decryption, since
non-adaptive 1CCA security implies IND-CPA. -/
theorem not_indcca1On_plaintext (decrypt : ℕ → List Bool → List Bool → Option Bool) :
    ¬ INDCCA1On (fun _ _ _ _ => true) encBool encBool emptyKeys plaintext decrypt :=
  fun h => not_indcpa_plaintext h.indcpaOn

-- The budget condition constrains only the guessing stage: a first stage that asks for a
-- decryption, followed by a guessing stage that never queries the oracle, meets it.
example (c : List Bool) (g : ℕ → List Bool → List Bool → ProbComp Bool) (n : ℕ)
    (state ct : List Bool) :
    (({ choose := fun _ _ => do
          let reply ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), c)
          return { msg₀ := false, msg₁ := true, state := reply }
        guess := fun n state ct => ProbOracleComp.sample (g n state ct) } :
      CCA2AdversaryOf Bool).guess n state ct).IsQueryBounded 0 :=
  ProbOracleComp.IsQueryBounded.sample _

-- Decryption after the challenge is excluded: a guessing stage that asks for one decryption does
-- not have budget `0`.
example (ct : List Bool) :
    ¬ ((do
      let reply ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), ct)
      return reply.isEmpty) : FunctionOracleComp Unit Bool).IsQueryBounded 0 := by
  intro h
  have := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
  simp at this

end CslibFrontierTests.Crypto.NonAdaptiveCCA
