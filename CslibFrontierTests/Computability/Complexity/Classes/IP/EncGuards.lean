/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance
-- of private `enc_structure` declarations against their former tuple layouts.
import all CslibFrontier.Computability.Complexity.Classes.IP.AdviceProver
import all CslibFrontier.Computability.Complexity.Classes.IP.BestReply
import all CslibFrontier.Computability.Complexity.Classes.IP.Simulation
import all CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredChecker
import all CslibFrontier.Computability.Complexity.Classes.IP.TQBF.Verifier

/-!
# Encoding-word regression tests for `IP` and `IP.TQBF` internal records

Checked `rfl` equalities verifying that private `enc_structure` encodings agree bit-for-bit
with their former nested `encProd` tuple encodings.
-/

set_option linter.privateModule false
namespace Cslib.Complexity.Interaction

open _root_.Turing _root_.Turing.MultiTapeTM

example {k : ℕ} {Control : Type} [Finite Control] (s : AdviceState k Control) :
    encAdviceState s =
      encProd (encFiniteConfig (k := k) (State := Control) (Oracle := Unit)) encHistory
        (s.config, s.history) := rfl

example (steps : ℕ) (advice : List Bool) (replyBound : ℕ) :
    encDirectParams ⟨steps, advice, replyBound⟩ =
      encProd encUnary (encProd encBits encUnary) (steps, (advice, replyBound)) := rfl

example {k : ℕ} {Control : Type} [Finite Control]
    (steps : ℕ) (advice : List Bool) (replyBound : ℕ) (s : AdviceState k Control) :
    encDirectStepCtx ⟨⟨steps, advice, replyBound⟩, s⟩ =
      encProd (encProd encUnary (encProd encBits encUnary))
        (encProd encFiniteConfig encHistory)
        ((steps, (advice, replyBound)), (s.config, s.history)) := rfl

example {k : ℕ} {Control : Type} [Finite Control]
    (steps : ℕ) (advice : List Bool) (replyBound : ℕ) (s : AdviceState k Control) (coin : Bool) :
    encDirectStepInput ⟨⟨⟨steps, advice, replyBound⟩, s⟩, coin⟩ =
      encProd (encProd (encProd encUnary (encProd encBits encUnary))
        (encProd encFiniteConfig encHistory)) encBool
        (((steps, (advice, replyBound)), (s.config, s.history)), coin) := rfl

example (input coins advice : List Bool) :
    encReplayInput ⟨input, coins, advice⟩ =
      encProd encBits (encProd encBits encBits) (input, (coins, advice)) := rfl

end Cslib.Complexity.Interaction

namespace CslibFrontierTests.IPBestReplyState

open Cslib.Complexity.Interaction Turing.MultiTapeTM

-- `encBestState` agrees bit-for-bit with the former right-nested tuple encoding.
example {α : Type} (enc : α ↪ List Bool) (s : BestState α) :
    encBestState enc s =
      encProd (encReplyInput enc) (encProd encBits (encProd encBits encNat))
        (s.query, s.code, s.bestCode, s.bestValue) := rfl

end CslibFrontierTests.IPBestReplyState

namespace CslibFrontierTests.Computability.Complexity.Classes.IP.SimulationEnc

open Cslib.Complexity.Interaction Turing.MultiTapeTM

example {k : ℕ} {Control Operation : Type} [Finite Control] [Fintype Operation]
    (st : Option Control) (inp : Option Bool) (work : Fin k → Option Bool)
    (ans : Operation → Option Bool) (coin : Bool) :
    encInstructionObs (k := k) (Control := Control) (Operation := Operation)
        ⟨st, inp, work, ans, coin⟩ =
      encProd (encFinite (Option Control)) (encProd (encFinEnum (Option Bool))
        (encProd (encFinEnum (Fin k → Option Bool)) (encProd (encFinite (Operation → Option Bool))
          encBool))) (st, (inp, (work, (ans, coin)))) :=
  rfl

example {k : ℕ} {Control Operation Entry : Type} [Finite Control] [Fintype Operation]
    (encEntry : Entry ↪ List Bool) (fuel : ℕ)
    (state : AliveState k Control Operation Entry) (coin : Bool) :
    encAliveStepIn (k := k) (Control := Control) (Operation := Operation) encEntry
        ⟨fuel, state, coin⟩ =
      encProd encUnary (encProd (encAliveState encEntry) encBool) (fuel, (state, coin)) :=
  rfl

example {Entry : Type} (encEntry : Entry ↪ List Bool)
    (input coins : List Bool) (history : List Entry) :
    encAliveRunIn encEntry ⟨input, coins, history⟩ =
      encProd encBits (encProd encBits (encList encEntry)) (input, (coins, history)) :=
  rfl

end CslibFrontierTests.Computability.Complexity.Classes.IP.SimulationEnc

namespace CslibFrontierTests.IPTQBFAnchoredCheckerEnc

open Cslib.Complexity.QBFProtocol Turing.MultiTapeTM

-- `encChkArgs` agrees bit-for-bit with the former right-nested triple encoding.
example (x : ChkArgs) :
    encChkArgs x = encProd encBits (encProd encBits encBits) (x.word, x.code, x.coins) := rfl

-- `encChkIn` agrees bit-for-bit with the former pair encoding.
example (p : ChkIn) :
    encChkIn p = encProd encChkArgs encAnchoredUnary (p.args, p.inst) := rfl

end CslibFrontierTests.IPTQBFAnchoredCheckerEnc

namespace CslibFrontierTests.IPTQBFStepDataEnc

open Cslib.Complexity.QBFProtocol.Machine Turing.MultiTapeTM

-- `encStepData` agrees bit-for-bit with the former pair encoding.
example (a : StepData) :
    encStepData a = encProd encLoopInput encVState (a.input, a.state) := rfl

end CslibFrontierTests.IPTQBFStepDataEnc
