/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of private
-- `enc_structure` migrations without exposing private declarations.
import all CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable.Concrete
import all CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Adversary
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.ProtocolPPT
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Reduction
import CslibFrontier.Crypto.Protocols.UC.PPT.WordCodec

set_option linter.privateModule false

/-!
# Encoding-word regression tests for `enc_structure` migrations

Checked `rfl` equalities verifying that `enc_structure` encodings match their former
nested `encProd` / `encHandlerCall` tuple encodings bit-for-bit.
-/

namespace CslibFrontierTests.Crypto.EncodingLayout

namespace ReusableFuzzyExtractor

open Cslib.Crypto.FuzzyExtractor Turing.MultiTapeTM

example (κ : ℕ) (state keyWord : List Bool) :
    encZeroGuessInput ⟨κ, state, keyWord⟩ =
      encProd encUnary (encProd encBits encBits) (κ, (state, keyWord)) := rfl

end ReusableFuzzyExtractor

namespace SchnorrConcretePassInput

open Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM

example (inp : SchnorrConcretePassInput) :
    encSchnorrConcretePassInput inp =
      encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encBits (encProd encBits encSchnorrForkBanks)))))
        (inp.security, inp.clock, inp.queryBound, inp.pkLen, inp.pk, inp.tape, inp.banks) := rfl

end SchnorrConcretePassInput

namespace UCPKEAdversary

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.UCPKEInternal
open Cslib.Probability Turing.MultiTapeTM

example (secParam : ℕ) (pk : List Bool) (split : ℕ) :
    encP1SplitInput ⟨secParam, pk, split⟩ =
      encProd encUnary (encProd encBits encUnary) (secParam, pk, split) :=
  rfl

example (secParam : ℕ) (pk : List Bool) (split : ℕ) (aux coins : List Bool) :
    encP1Caller ⟨⟨secParam, pk, split⟩, aux, coins⟩ =
      encProd (encProd encUnary (encProd encBits encUnary)) (encProd encBits encBits)
        ((secParam, pk, split), aux, coins) :=
  rfl

example (secParam : ℕ) (saved : PKESavedState) (ciphertext : List Bool) :
    encP2Caller ⟨secParam, saved, ciphertext⟩ =
      encProd encUnary (encProd encPKESavedActive encBits) (secParam, saved, ciphertext) :=
  rfl

example (caller : P2Caller) (req : pkeExecWire.Channel × List Bool) (state : PKEP2State) :
    encP2StepCall ⟨caller, req, state⟩ =
      encHandlerCall encP2Caller encPKEChan encPKEP2State (caller, (req, state)) :=
  rfl

end UCPKEAdversary

namespace UCSymmetricAEProtoCall

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

example (x : ProtoCall) :
    encProtoCall x =
      encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.protocol aePartyPort aeNetPort).Channel) encBits
        (x.param, x.request, x.state) := rfl

end UCSymmetricAEProtoCall

namespace UCSymmetricAEReduction

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

example (secParam : ℕ) (ch : aeExecWire.Channel) (payload : List Bool) (st : AERedState) :
    encRedCall ⟨secParam, ch, payload, st⟩ =
      encProd encUnary (encProd (encFinite aeExecWire.Channel) (encProd encBits encAERedState))
        (secParam, ch, payload, st) :=
  rfl

end UCSymmetricAEReduction

namespace UCPPTComposition

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

variable {Ch : Type} [Finite Ch]

example (ch : Ch) (payload : List Bool) :
    WordCodec.callRequestEnc ⟨ch, payload⟩ = encProd (encFinite Ch) encBits (ch, payload) :=
  rfl

example {n : ℕ} (p : PPTParam n) (ch : Ch) (payload stateWord : List Bool) :
    WordCodec.callEnc n ⟨p, ⟨ch, payload⟩, stateWord⟩ =
      encHandlerCall (encPPTParam n) (encFinite Ch) encBits (p, ((ch, payload), stateWord)) :=
  rfl

end UCPPTComposition

end CslibFrontierTests.Crypto.EncodingLayout
