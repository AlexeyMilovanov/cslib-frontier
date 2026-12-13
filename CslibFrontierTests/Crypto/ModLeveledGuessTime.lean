/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Runtime

/-!
# Resource witnesses, framing guards, and participating-law checks for modular leveled games
-/

namespace Cslib.Crypto.Homomorphic.Leveled

open ModLeveledGuessInput ModLeveledGameParameters Cslib.Probability Turing.MultiTapeTM

-- Named records retain the former right-nested tuple encodings bit-for-bit.
example (x : ModLeveledGameParameters.ChoiceInput) : encModLeveledChoiceReplay x =
    encProd encModLeveledGameParameters (encProd encBits encBits)
      (x.parameters, x.targetKey, x.tape) := rfl

example (x : ModLeveledGuessInput) : encModLeveledGuessReplay x =
    encProd encModLeveledGameParameters (encProd encBits (encProd encBits encBits))
      (x.parameters, x.state, x.challenge, x.tape) := rfl

example (x : ModLeveledSelectorInput) : encModLeveledSelectorInput x =
    encProd encModLeveledPrimitiveParameters (encProd encBits (encProd encBits encBits))
      (x.primitive, x.hopBits, x.reverseBits, x.bitBits) := rfl

example (p : ModLeveledGuessTestInput) : encModLeveledGuessTestInput p =
    encProd (encProd encUnary encPublicKey) (encProd encUnary (encProd encUnary encBits))
      (p.instanceArg, p.chooseCoins, p.encCoins, p.tape) := rfl

private def parameters := ModLeveledGameParameters.prepare ⟨1, 1, 1, 2, 1, 1⟩ 1 1

private def input (state : List Bool) : ModLeveledGuessInput :=
  ⟨parameters, state, [true], [true, false, true, false]⟩

private def probeEncrypt (_ : ℕ × List Bool × Bool) (_ : List Bool) := [false]

private def excess (x : ModLeveledGuessInput) : ℕ :=
  cost (fun _ => 2) (fun _ => 5) (fun p => 10 + p.2.length)
    (fun bit p => (if bit then 20 else 30) + p.tape.length) probeEncrypt x -
      (encModLeveledGuessReplay x).length

-- With a padding tag the saved word is never decoded. The zero-link case passes one guess bit.
example : excess (input [true, true, false]) = 0 ∧
    excess (input [true, false, false]) = 11 := by decide +kernel

-- A rejected encrypted-link coordinate pays for decoding, then omits both splice and callback.
example : excess (input (false :: true :: Scheme.rejectLinkState)) = 2 := by decide +kernel

-- Two allocated positions and a one-bit primitive leave three bits for the matching game.
example :
    let saved := Scheme.activeLinkState [] ([false], [true, true]) [true] [] 0
    excess (input (false :: false :: saved)) = 40 ∧
      excess (input (false :: true :: saved)) = 30 := by decide +kernel

private def probeChoose (_ : ℕ × List Bool) (seed : List Bool) : Encryption.ChoiceOut Bool :=
  { msg₀ := false, msg₁ := true, state := seed }

-- Only the next-key suffix bit is encrypted while constructing the splice. The signed
-- adaptive game then chooses on the actual artifact and guesses on its own saved state.
example (signed : Bool) :
    let saved := Scheme.activeLinkState [] ([false], [true, true]) [true] [] 0
    let artifact := ([[false], [true]], [[[true], [false]]])
    guessCalls probeEncrypt probeChoose (input (false :: signed :: saved)) =
      [.encrypt ((1, [true], true), [true]), .choose ((1, encPublicKey artifact), [false]),
        .encrypt ((1, [false], signed), [true]),
        .guess ((1, [false], [false, false]), [false])] := by
  cases signed <;> decide +kernel

-- A failed link coordinate has no primitive, choice, or guess callback after decoding.
example : guessCalls probeEncrypt probeChoose (input (false :: true :: Scheme.rejectLinkState)) =
    [] := by decide +kernel

-- Over all tapes and both worlds, the exact peak excludes an arbitrarily expensive
-- unreachable guess tag, even when the modular parameters and native evaluators vary.
example (key : ℕ → List Bool → List Bool × List Bool)
    (enc : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (ch : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (p : ModLeveledGameParameters) (width : ℕ) :
    let penalty := fun ((n, _, ct), _) => if ct.headD true then 2^n else 0
    ModLeveledGameParameters.peakCharge key enc ch p width (GameCall.charge 0 0 0 penalty) = 0 := by
  intro penalty
  apply Nat.eq_zero_of_le_zero
  apply (ModLeveledGameParameters.peakCharge_le_iff key enc ch p width _ 0).mpr
  intro world tape _ call h
  cases call with
  | key a | encrypt a | choose a => exact le_rfl
  | guess a =>
    obtain ⟨ct, hct⟩ := ModLeveledGameParameters.guess_tag_of_mem_replayCalls
      key enc ch world (p, tape) h
    change (if a.1.2.2.headD true then 2^a.1.1 else 0) ≤ 0
    simp [hct]

/-! ### Active encrypted link with arbitrary unused sampler distributions -/

private def pKey (_ : ℕ) (_ : List Bool) : List Bool × List Bool := ([false], [true])
private def pEncrypt (a : ℕ × List Bool × Bool) (_ : List Bool) : List Bool := [a.2.2]
private def pChoose (_ : ℕ × List Bool) (_ : List Bool) : Encryption.ChoiceOut Bool :=
  { msg₀ := true, msg₁ := false, state := [true] }
private def pGuess (_ : ℕ × List Bool × List Bool) (_ : List Bool) : Bool := true

private def encodedArtifact : List Bool := encPublicKey ([[false], [false]], [[[true]]])

private def pScheme (other : ProbComp (List Bool)) : Scheme where
  keyGen n := pure (pKey n [])
  encrypt _ pk b := if pk = [false] ∧ b = true then pure [true] else other
  decrypt _ _ _ := false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

private def pAdversary (otherChoice : ProbComp (Encryption.ChoiceOut Bool))
    (otherGuess : ProbComp Bool) : Encryption.Adversary where
  choose _ word :=
    if word = encodedArtifact then pure { msg₀ := true, msg₁ := false, state := [true] }
    else otherChoice
  guess _ state ct := if state = [true] ∧ ct = [false, true] then pure true else otherGuess

private theorem active_calls : replayCalls pKey pEncrypt pChoose false
    ((sampleInput 0 1 1 0 0 0 0 2).1, []) =
      [.key (2, []), .key (2, []), .encrypt ((2, [false], true), []),
       .choose ((2, encodedArtifact), []), .encrypt ((2, [false], true), []),
       .guess ((2, [true], [false, true]), [])] := by decide +kernel

example (otherEncryption : ProbComp (List Bool))
    (otherChoice : ProbComp (Encryption.ChoiceOut Bool)) (otherGuess : ProbComp Bool) :
    let E := pScheme otherEncryption
    let adv := pAdversary otherChoice otherGuess
    ProbComp.eval (Encryption.game E.keyGen E.encrypt (modLeveledAdversary E 0 1 1 adv) false 2) =
      PMF.pure true := by
  dsimp only
  rw [eval_game_eq_map_of_participating _ _ pKey pEncrypt pChoose pGuess 0 1 1 0 0 0 0 false 2]
  · change (BitString.uniformList 0).map _ = _
    rw [BitString.uniformList_zero, PMF.pure_map]
    rfl
  · exact fun _ _ => Nat.le_refl 1
  · intro tape ht
    change tape.length = 0 at ht
    obtain rfl : tape = [] := List.length_eq_zero_iff.mp ht
    rw [active_calls]
    simp [GameCall.samplerLaw, pScheme, pAdversary, pKey, pEncrypt, pChoose, pGuess,
      BitString.uniformList_zero]

end Cslib.Crypto.Homomorphic.Leveled
