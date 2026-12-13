/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.Nonuniform.Advice
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Chosen-message security against adversaries with advice

Nonuniform chosen-message security lets message selection read, besides the unary parameter `n`
and the public key, an advice word `advice n` from an arbitrary family whose lengths are
polynomially bounded. Both stages are still single uniform strict PPT programs, clocked on their
whole input, including the advice; guessing reads only what message selection saved, which may
include the advice. This relativizes `Encryption.INDCPAOn` to the advice class of
`Cslib.Crypto.NonuniformlyIndistinguishable`.

`INDCPAOnWithAdvice advice` fixes one advice family. With empty advice it is exactly
`INDCPAOn` (`indcpaOn_iff_indcpaOnWithAdvice_nil`), so nonuniform security implies uniform security
(`NonuniformINDCPAOn.toINDCPAOn`).

These are definitions, not assertions that secure schemes exist.

## Main definitions

* `Cslib.Crypto.Encryption.AdvisedAdversaryOf`: a chosen-message adversary whose message
  selection reads an advice word.
* `Cslib.Crypto.Encryption.AdvisedAdversaryOf.IsPPT`: uniform strict PPT admissibility of both
  stages.
* `Cslib.Crypto.Encryption.AdvisedAdversaryOf.withAdvice`: the adversary run on a fixed advice
  family.
* `Cslib.Crypto.Encryption.INDCPAOnWithAdvice`: `INDCPAOn` against advised adversaries for one
  advice family.
* `Cslib.Crypto.Encryption.NonuniformINDCPAOn`, `Cslib.Crypto.Encryption.NonuniformINDCPA`,
  `Cslib.Crypto.Encryption.NonuniformWordINDCPA`:
  security with every polynomially bounded advice family.

## Main results

* `Cslib.Crypto.Encryption.indcpaOn_iff_indcpaOnWithAdvice_nil`: uniform security is the
  empty-advice case.
* `Cslib.Crypto.Encryption.NonuniformINDCPAOn.toINDCPAOn`,
  `Cslib.Crypto.Encryption.NonuniformINDCPA.toINDCPA`,
  `Cslib.Crypto.Encryption.NonuniformWordINDCPA.toWordINDCPA`: nonuniform security implies uniform
  security.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 11.2 (Attack Game 11.1, p. 436).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

/-- A chosen-message adversary with advice over message space `Msg`. Message selection reads the
unary parameter `n` paired with an advice word, then the public key; guessing reads only the saved
state and the challenge ciphertext, as for `AdversaryOf`. Selection may save the advice. -/
structure AdvisedAdversaryOf (Msg : Type) where
  /-- Receive `((n, advice), pk)`, choose the two challenge messages, and save a state. -/
  choose : (ℕ × List Bool) × List Bool → ProbComp (ChoiceOut Msg)
  /-- Receive the saved state and challenge ciphertext, then return a distinguishing bit. -/
  guess : ℕ → List Bool → List Bool → ProbComp Bool

namespace AdvisedAdversaryOf

variable {Msg : Type}

/-- Uniform strict PPT admissibility of both stages over message encoding `encMsg`: message
selection on its advised input `((1ⁿ, advice), pk)`, guessing as for `AdversaryOf.IsPPT`. -/
structure IsPPT (encMsg : Msg ↪ List Bool) (adversary : AdvisedAdversaryOf Msg) : Prop where
  /-- Message selection is uniform strict PPT on the parameter, advice and public key. -/
  choose : IsPPTOn encAdvisedInput (encChoiceOut encMsg) adversary.choose
  /-- Guessing is uniform strict PPT on the parameter, saved state, and challenge ciphertext. -/
  guess : IsPPTOn encGuessInput encBool
    (fun ⟨n, state, ciphertext⟩ => adversary.guess n state ciphertext)

/-- The chosen-message adversary that runs `adversary` on the advice family `advice`. -/
@[expose] def withAdvice (advice : ℕ → List Bool) (adversary : AdvisedAdversaryOf Msg) :
    AdversaryOf Msg where
  choose n pk := adversary.choose ((n, advice n), pk)
  guess := adversary.guess

/-- An admissible advised adversary run on empty advice is an admissible uniform adversary. -/
theorem IsPPT.nilAdvice {encMsg : Msg ↪ List Bool} {adversary : AdvisedAdversaryOf Msg}
    (h : adversary.IsPPT encMsg) : (adversary.withAdvice fun _ => []).IsPPT encMsg :=
  ⟨h.choose.nilAdvice, h.guess⟩

end AdvisedAdversaryOf

/-- The advised adversary that ignores its advice and runs `adversary`. -/
@[expose] def AdversaryOf.dropAdvice {Msg : Type} (adversary : AdversaryOf Msg) :
    AdvisedAdversaryOf Msg where
  choose := fun ⟨⟨n, _⟩, pk⟩ => adversary.choose n pk
  guess := adversary.guess

/-- Running an adversary that ignores its advice on any advice family gives back the adversary. -/
@[simp] theorem AdversaryOf.withAdvice_dropAdvice {Msg : Type} (adversary : AdversaryOf Msg)
    (advice : ℕ → List Bool) : adversary.dropAdvice.withAdvice advice = adversary :=
  rfl

/-- An admissible uniform adversary is an admissible advised adversary that ignores its advice. -/
theorem AdversaryOf.IsPPT.dropAdvice {Msg : Type} {encMsg : Msg ↪ List Bool}
    {adversary : AdversaryOf Msg} (h : adversary.IsPPT encMsg) :
    adversary.dropAdvice.IsPPT encMsg :=
  ⟨h.choose.dropAdvice, h.guess⟩

/-- Single-challenge IND-CPA with challenge-pair admissibility predicate `valid` against every
uniform strict PPT adversary whose message selection reads the advice word `advice n`. The advice
family is not bounded here; its length is charged to the adversary's clock. With empty advice this
is `INDCPAOn` (`indcpaOn_iff_indcpaOnWithAdvice_nil`). -/
@[expose] def INDCPAOnWithAdvice {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) (advice : ℕ → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) : Prop :=
  Game.Indistinguishable
    (fun (adversary : AdvisedAdversaryOf Msg) n =>
      ProbComp.eval (gameOn valid keyGen encrypt (adversary.withAdvice advice) false n))
    (fun adversary n =>
      ProbComp.eval (gameOn valid keyGen encrypt (adversary.withAdvice advice) true n))
    (AdvisedAdversaryOf.IsPPT encMsg)

/-- **Nonuniform single-challenge IND-CPA**, novel to this library: `INDCPAOnWithAdvice` for every
polynomially bounded advice family. [BonehShoup2023], Attack Game 11.1 and Definition 11.2
(pp. 436–437), is the closest source: this is `INDCPAOn` with message selection also reading a
polynomially bounded advice word, as for `Cslib.Crypto.NonuniformlyIndistinguishable`, so the
advice may hard-wire information about every parameter separately. Admitting these adversaries
strengthens the uniform notion, which it implies (`NonuniformINDCPAOn.toINDCPAOn`); the converse
is not claimed. Plausible: it is the nonuniform form of chosen-plaintext security, met by a
constant ciphertext and failed by a scheme that leaks its plaintext (the inline examples below). -/
@[expose] def NonuniformINDCPAOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) : Prop :=
  ∀ advice : ℕ → List Bool, PolynomiallyBounded (fun n => (advice n).length) →
    INDCPAOnWithAdvice valid encMsg advice keyGen encrypt

/-- Nonuniform single-challenge IND-CPA for single-bit encryption, novel to this library:
`NonuniformINDCPAOn` with unrestricted bit challenges ([BonehShoup2023], Section 11.2, p. 436, the
closest source). Admitting adversaries with polynomially bounded advice strengthens `INDCPA`,
which it implies (`NonuniformINDCPA.toINDCPA`); the converse is not claimed. Plausible: met by a
constant ciphertext and failed by sending the plaintext bit (the inline examples below). -/
abbrev NonuniformINDCPA (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)) : Prop :=
  NonuniformINDCPAOn (fun _ _ _ _ => true) encBool keyGen encrypt

/-- Nonuniform single-challenge IND-CPA for bit-word encryption, novel to this library:
`NonuniformINDCPAOn` under Attack Game 11.1's equal-length rule ([BonehShoup2023], Section 11.2,
p. 436, the closest source). It implies `WordINDCPA` (`NonuniformWordINDCPA.toWordINDCPA`). -/
abbrev NonuniformWordINDCPA (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  NonuniformINDCPAOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits keyGen encrypt

/-- **Uniform IND-CPA is the empty-advice case.** A uniform adversary is an advised adversary
that ignores its advice, and an advised adversary run on empty advice is a uniform adversary. -/
theorem indcpaOn_iff_indcpaOnWithAdvice_nil {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} :
    INDCPAOn valid encMsg keyGen encrypt ↔
      INDCPAOnWithAdvice valid encMsg (fun _ => []) keyGen encrypt :=
  ⟨fun h adversary hadversary => h (adversary.withAdvice fun _ => []) hadversary.nilAdvice,
   fun h adversary hadversary => by
    simpa only [AdversaryOf.withAdvice_dropAdvice] using
      h adversary.dropAdvice hadversary.dropAdvice⟩

/-- Nonuniform IND-CPA implies uniform IND-CPA: a uniform adversary ignores empty advice. -/
theorem NonuniformINDCPAOn.toINDCPAOn {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (h : NonuniformINDCPAOn valid encMsg keyGen encrypt) :
    INDCPAOn valid encMsg keyGen encrypt :=
  indcpaOn_iff_indcpaOnWithAdvice_nil.mpr (h _ (PolynomiallyBounded.const 0))

/-- Nonuniform single-bit IND-CPA implies uniform single-bit IND-CPA. -/
theorem NonuniformINDCPA.toINDCPA {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (h : NonuniformINDCPA keyGen encrypt) : INDCPA keyGen encrypt :=
  NonuniformINDCPAOn.toINDCPAOn h

/-- Nonuniform word IND-CPA implies uniform word IND-CPA. -/
theorem NonuniformWordINDCPA.toWordINDCPA {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (h : NonuniformWordINDCPA keyGen encrypt) : WordINDCPA keyGen encrypt :=
  NonuniformINDCPAOn.toINDCPAOn h

/- A constant ciphertext is nonuniformly single-bit IND-CPA, while sending the plaintext bit
fails it against an advised adversary that challenges with its advice bit against `false`. -/
private example : NonuniformINDCPA (fun _ => pure ([], [])) (fun _ _ _ => pure []) :=
  fun _ _ _ _ => negligible_zero.congr fun n => by
    simp [gameOn, Game.advantage]

private example : ¬ NonuniformINDCPA (fun _ => pure ([], [])) (fun _ _ b => pure [b]) := by
  intro h
  let A : AdvisedAdversaryOf Bool :=
    { choose := fun ⟨⟨_, advice⟩, _⟩ =>
        pure { msg₀ := advice.headD false, msg₁ := false, state := [] }
      guess := fun _ _ ct => pure (ct.headD false) }
  have hA : A.IsPPT encBool := by
    refine ⟨?_, ?_⟩
    · unfold encAdvisedInput encAdvisedInputWith
      dsimp only [A]
      realize_ppt
    · unfold encGuessInput
      dsimp only [A]
      realize_ppt
  refine not_negligible_const one_ne_zero
    ((h (fun _ => [true]) (PolynomiallyBounded.const 1) A hA).congr fun n => ?_)
  simp [A, eval_gameOn, AdvisedAdversaryOf.withAdvice, Game.succProbability]

/- A constant ciphertext is nonuniformly word IND-CPA: every advised adversary sees the same
ciphertext on both sides. -/
private example : NonuniformWordINDCPA (fun _ => pure ([], [])) (fun _ _ _ => pure []) :=
  fun _ _ _ _ => negligible_zero.congr fun n => by
    simp [gameOn, Game.advantage]

/- Sending the plaintext is not nonuniformly word IND-CPA: an advised adversary that challenges
with its advice word `[true]` against `[false]` reads the bit back with advantage `1`. -/
private example : ¬ NonuniformWordINDCPA (fun _ => pure ([], [])) (fun _ _ m => pure m) := by
  intro h
  let A : AdvisedAdversaryOf (List Bool) :=
    { choose := fun ⟨⟨_, advice⟩, _⟩ => pure { msg₀ := advice, msg₁ := [false], state := [] }
      guess := fun _ _ ct => pure (ct.headD false) }
  have hA : A.IsPPT encBits := by
    refine ⟨?_, ?_⟩
    · unfold encAdvisedInput encAdvisedInputWith
      dsimp only [A]
      realize_ppt
    · unfold encGuessInput
      dsimp only [A]
      realize_ppt
  refine not_negligible_const one_ne_zero
    ((h (fun _ => [true]) (PolynomiallyBounded.const 1) A hA).congr fun n => ?_)
  simp [A, eval_gameOn, AdvisedAdversaryOf.withAdvice, Game.succProbability]

end Cslib.Crypto.Encryption
