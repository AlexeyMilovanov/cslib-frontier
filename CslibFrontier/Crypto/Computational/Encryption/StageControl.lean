/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Encryption.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Finite-control two-stage adversary budgets and generic reduction timing

Defines concrete finite-control resource predicates `WithinStageControl` and
`WithinStageControlUpTo` on two-stage `Encryption.AdversaryOf` attackers, together with a
machine-dimension-preserving wrapper theorem (`exists_twoStageWrapper_controlTime`) for
reductions of the form

  `(prepChoose x) -> adversary.choose -> glue -> (prepGuess) -> adversary.guess -> post`.

Each `StageControlProfile` tracks finite work-tape counts and control-state cardinalities for
`choose` and `guess` alongside their halting step profiles (`#5285`). All glue overheads
`(kGlue, sGlue, c, d)` depend only on the reduction components (`prepChoose`, `glue`, `prepGuess`,
`post`) and are independent of both the adversary and the security parameter.

## Main definitions

* `Cslib.Crypto.Encryption.StageControlProfile`: separate `(choose, guess)` finite-control
  profiles.
* `Cslib.Crypto.Encryption.StageControlBudgets`: separate `(choose, guess)` finite-control scalar
  budgets (`StageControlBudget`).
* `Cslib.Crypto.Encryption.twoStageStep1`, `Cslib.Crypto.Encryption.twoStageWrapperSteps`,
  `Cslib.Crypto.Encryption.twoStageWrapperControlProfile`,
  `Cslib.Crypto.Encryption.twoStageWrapperControlBudget`,
  `Cslib.Crypto.Encryption.stageGuessControlLen`: explicit wrapper step schedule, control
  profiles/budgets, and guess input-length threshold.
* `Cslib.Crypto.Encryption.WithinStageControl`,
  `Cslib.Crypto.Encryption.WithinStageControlUpTo`: concrete two-stage finite-control predicates.

## Main results

* `Cslib.Crypto.Encryption.polynomiallyBounded_twoStageStep1`,
  `Cslib.Crypto.Encryption.polynomiallyBounded_twoStageWrapperSteps`: polynomial closure of the
  wrapper step schedules.
* `Cslib.Crypto.Encryption.exists_keep_prep_controlTime`: finite-control `keep`-and-prepare stage
  composition.
* `Cslib.Crypto.Encryption.exists_twoStageWrapper_controlTime`,
  `Cslib.Crypto.Encryption.exists_twoStageWrapper_bool_controlTime`: generic finite-control wrapper
  bounds independent of the adversary (and uniform across challenge bits).
* `Cslib.Crypto.Encryption.withinControlProfileUpTo_of_twoStageWrapperControl`: scalar length-capped
  reduction lift with explicit `gluePoly` and `stageGuessControlLen` thresholds.
* `Cslib.Crypto.Encryption.AdversaryOf.IsPPT.exists_withinStageControl`: uniform strict-PPT
  extraction into `WithinStageControl`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.11
  and 11.2.
-/

namespace Cslib.Crypto.Encryption

open Probability Probability.ControlTime Turing.MultiTapeTM

section PublicDefs

public section

/-- Two-stage finite-control profile for an `Encryption.AdversaryOf` attacker. -/
structure StageControlProfile where
  /-- Finite-control profile for message selection `choose`. -/
  choose : ControlProfile
  /-- Finite-control profile for guessing `guess`. -/
  guess : ControlProfile

/-- Separate scalar finite-control budgets for `choose` and `guess`. -/
structure StageControlBudgets where
  /-- Scalar finite-control budget for message selection `choose`. -/
  choose : StageControlBudget
  /-- Scalar finite-control budget for guessing `guess`. -/
  guess : StageControlBudget
  deriving DecidableEq

/-- Step charge of preprocessing an input of length `m` within `gluePoly c d m` steps, calling
a stage with step schedule `t`, and keeping the original input. -/
@[expose] def twoStageStep1 (c d : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Explicit step schedule of a two-stage wrapper calling `choose` with schedule `tChoose` and
`guess` with schedule `tGuess`. -/
@[expose] def twoStageWrapperSteps (c d : ℕ) (tChoose tGuess : ℕ → ℕ) : ℕ → ℕ :=
  seqTime
    (seqTime
      (seqTime (twoStageStep1 c d tChoose) (fun k => 2 * gluePoly c d k))
      (twoStageStep1 c d tGuess))
    (gluePoly c d)

/-- Finite-control resource profile achieved by the two-stage wrapper for reduction overheads
`(kGlue, sGlue, c, d)` and adversary profile `B`. -/
@[expose] def twoStageWrapperControlProfile (kGlue sGlue c d : ℕ)
    (B : StageControlProfile) : ControlProfile where
  tapes := B.choose.tapes + B.guess.tapes + kGlue
  states := B.choose.states + B.guess.states + sGlue
  profile := twoStageWrapperSteps c d B.choose.profile B.guess.profile

/-- Scalar finite-control resource budget achieved by the two-stage wrapper at input length `m`. -/
@[expose] def twoStageWrapperControlBudget (kGlue sGlue c d : ℕ)
    (B : StageControlBudgets) (m : ℕ) : StageControlBudget where
  tapes := B.choose.tapes + B.guess.tapes + kGlue
  states := B.choose.states + B.guess.states + sGlue
  steps := twoStageWrapperSteps c d (fun _ => B.choose.steps) (fun _ => B.guess.steps) m

/-- Encoded input-length threshold enforced on `adversary.guess` to cover wrapper inputs up to
length `maxLen` when `adversary.choose` obeys step cap `tChooseMax`. -/
@[expose] def stageGuessControlLen (c d tChooseMax maxLen : ℕ) : ℕ :=
  gluePoly c d
    (seqTime (twoStageStep1 c d (fun _ => tChooseMax)) (fun k => 2 * gluePoly c d k) maxLen)

/-- A two-stage adversary satisfies `StageControlProfile` `B` at security parameter `n`. -/
@[expose] def WithinStageControl {Msg : Type} (encMsg : Msg ↪ List Bool) (n : ℕ)
    (B : StageControlProfile) (adversary : AdversaryOf Msg) : Prop :=
  WithinControlProfile (encProd encUnary encBits) (encChoiceOut encMsg) n B.choose
      (fun x => adversary.choose x.1 x.2) ∧
    WithinControlProfile encGuessInput encBool n B.guess
      (fun ⟨k, state, ct⟩ => adversary.guess k state ct)

/-- A two-stage adversary satisfies scalar finite-control budget `B` up to length thresholds
`chooseLen n` and `guessLen n B.choose.steps`. -/
@[expose] def WithinStageControlUpTo {Msg : Type} (encMsg : Msg ↪ List Bool)
    (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (n : ℕ) (B : StageControlBudgets)
    (adversary : AdversaryOf Msg) : Prop :=
  WithinControlProfileUpTo (encProd encUnary encBits) (encChoiceOut encMsg) chooseLen n B.choose
      (fun x => adversary.choose x.1 x.2) ∧
    WithinControlProfileUpTo encGuessInput encBool (fun k => guessLen k B.choose.steps) n B.guess
      (fun ⟨k, state, ct⟩ => adversary.guess k state ct)

end

end PublicDefs

public section

theorem twoStageStep1_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (twoStageStep1 c d t) :=
  fun _ _ h => by
    have h₁ := gluePoly_mono_right c d h
    have h₂ := stepEnvelope_mono t h₁
    simp only [twoStageStep1]
    omega

theorem twoStageStep1_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) : twoStageStep1 c d t m ≤ twoStageStep1 c' d' t' m := by
  have h₁ : gluePoly c d m ≤ gluePoly c' d' m := gluePoly_mono hc hd le_rfl
  have h₂ : stepEnvelope t (gluePoly c d m) ≤ stepEnvelope t' (gluePoly c' d' m) := by
    refine stepEnvelope_le fun k hk => ?_
    exact (ht k).trans (le_stepEnvelope t' (hk.trans h₁))
  simp only [twoStageStep1]
  omega

theorem twoStageWrapperSteps_le {c d c' d' : ℕ} {t₁ t₂ t₁' t₂' : ℕ → ℕ}
    (hc : c ≤ c') (hd : d ≤ d') (h₁ : ∀ m, t₁ m ≤ t₁' m) (h₂ : ∀ m, t₂ m ≤ t₂' m) (m : ℕ) :
    twoStageWrapperSteps c d t₁ t₂ m ≤ twoStageWrapperSteps c' d' t₁' t₂' m := by
  refine seqTime_le ?_ (fun k => gluePoly_mono hc hd le_rfl) (gluePoly_mono_right c' d') m
  intro k
  refine seqTime_le ?_ (fun r => twoStageStep1_le hc hd h₂ r) (twoStageStep1_mono c' d' t₂') k
  intro r
  exact seqTime_le (fun s => twoStageStep1_le hc hd h₁ s)
    (fun s => Nat.mul_le_mul_left 2 (gluePoly_mono hc hd le_rfl))
    (fun _ _ h => Nat.mul_le_mul_left 2 (gluePoly_mono_right c' d' h)) r

/-- Polynomial closure of `twoStageStep1`. -/
theorem polynomiallyBounded_twoStageStep1 {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (twoStageStep1 c d t) :=
  (((PolynomiallyBounded.const 3).mul (polynomiallyBounded_gluePoly c d)).add
    ((polynomiallyBounded_stepEnvelope ht).comp (polynomiallyBounded_gluePoly c d))).add (.const 4)

/-- Polynomial closure of the two-stage wrapper step schedule. -/
theorem polynomiallyBounded_twoStageWrapperSteps {c d : ℕ} {t₁ t₂ : ℕ → ℕ}
    (h₁ : PolynomiallyBounded t₁) (h₂ : PolynomiallyBounded t₂) :
    PolynomiallyBounded (twoStageWrapperSteps c d t₁ t₂) :=
  let hg := polynomiallyBounded_gluePoly c d
  polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime
      (polynomiallyBounded_seqTime (polynomiallyBounded_twoStageStep1 h₁)
        ((PolynomiallyBounded.const 2).mul hg))
      (polynomiallyBounded_twoStageStep1 h₂))
    hg

/-- Finite-control `keep`-and-prepare lifting: prepends deterministic `prepare` while preserving
the original input alongside the output at step budget `twoStageStep1 c d T`. -/
theorem exists_keep_prep_controlTime {α β : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {prepare : α → β}
    (hprep : ComputableInPolyTime prepare input middle) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool}
      {program : β → ProbComp γ} {tp sp : ℕ} {T : ℕ → ℕ},
      ComputesInControlTimeOn middle output tp sp (fun b => T (middle b).length) program →
      ComputesInControlTimeOn input (encProd input output) (tp + t₀) (sp + s₀)
        (fun a => twoStageStep1 c d T (input a).length)
        (fun a => (fun b => (a, b)) <$> program (prepare a)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_prepare_controlTime hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := input) fun _ => rfl)
  refine ⟨t₂ + t₁ + 2, s₂ + s₁ + compOverheadStates, c₁ + c₂, d₁ + d₂, by omega, by omega,
    fun {γ} {output} {program} {tp} {sp} {T} hprog => ?_⟩
  have hc := h2 (h1 hprog)
  refine hc.mono (by omega) (by omega) fun a => ?_
  have h₁_le : gluePoly c₁ d₁ (input a).length ≤ gluePoly (c₁ + c₂) (d₁ + d₂) (input a).length :=
    gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂) le_rfl
  have h₂_le : gluePoly c₂ d₂ (input a).length ≤ gluePoly (c₁ + c₂) (d₁ + d₂) (input a).length :=
    gluePoly_mono (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁) le_rfl
  have hstep : stepEnvelope T (gluePoly c₁ d₁ (input a).length) ≤
      stepEnvelope T (gluePoly (c₁ + c₂) (d₁ + d₂) (input a).length) :=
    stepEnvelope_mono T h₁_le
  simp only [twoStageStep1]
  omega

/-- **Finite-control two-stage wrapper bound.** For any polynomial-time input/post glue and
strict-PPT intermediate stage `glue`, fixed constants `(kGlue, sGlue, c, d)` (independent of
the adversary and parameter `n`) lift every `WithinStageControl` adversary to a
`WithinControlProfile` realization of the composed distinguisher. -/
theorem exists_twoStageWrapper_controlTime
    {α Γ Out Msg : Type} {encX : α ↪ List Bool} {encΓ : Γ ↪ List Bool}
    {encOut : Out ↪ List Bool} {encMsg : Msg ↪ List Bool}
    {prepChoose : α → ℕ × List Bool}
    {glue : α × ChoiceOut Msg → ProbComp Γ}
    {prepGuess : (α × ChoiceOut Msg) × Γ → ℕ × List Bool × List Bool}
    {post : ((α × ChoiceOut Msg) × Γ) × Bool → Out}
    (hprepChoose : ComputableInPolyTime prepChoose encX (encProd encUnary encBits))
    (hglue : IsPPTOn (encProd encX (encChoiceOut encMsg)) encΓ glue)
    (hprepGuess : ComputableInPolyTime prepGuess
      (encProd (encProd encX (encChoiceOut encMsg)) encΓ) encGuessInput)
    (hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encX (encChoiceOut encMsg)) encΓ) encBool) encOut) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (adversary : AdversaryOf Msg)
      (B : StageControlProfile),
      WithinStageControl encMsg n B adversary →
      WithinControlProfile encX encOut n (twoStageWrapperControlProfile kGlue sGlue c d B)
        (fun x => do
          let choice ← adversary.choose (prepChoose x).1 (prepChoose x).2
          let g ← glue (x, choice)
          let ⟨n', state, ct⟩ := prepGuess ((x, choice), g)
          let b ← adversary.guess n' state ct
          return post (((x, choice), g), b)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_keep_prep_controlTime hprepChoose
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_ppt_controlTime hglue
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_keep_prep_controlTime hprepGuess
  obtain ⟨t₄, s₄, c₄, d₄, hc₄, hd₄, h4⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂ + c₃ + c₄
  let d := d₁ + d₂ + d₃ + d₄
  refine ⟨t₄ + (t₃ + (t₂ + t₁ + 2) + 2) + 2,
    s₁ + s₂ + compOverheadStates + s₃ + compOverheadStates + s₄ + compOverheadStates,
    c, d, by omega, by omega, fun n adversary B ⟨hchoose, hguess⟩ => ?_⟩
  have hs1 := (h1 hchoose).mono le_rfl le_rfl fun x =>
    twoStageStep1_le (c' := c) (d' := d) (by omega) (by omega) (fun _ => le_rfl) _
  have hs2 := h2.mono le_rfl le_rfl fun z =>
    Nat.mul_le_mul_left 2 (gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl)
  have hs12 := (hs1.bind_seqTime (fun _ _ h =>
    Nat.mul_le_mul_left 2 (gluePoly_mono_right c d h)) hs2)
  have hs3 := (h3 hguess).mono le_rfl le_rfl fun z =>
    twoStageStep1_le (c' := c) (d' := d) (by omega) (by omega) (fun _ => le_rfl) _
  have hs123 := hs12.bind_seqTime (twoStageStep1_mono c d B.guess.profile) hs3
  have hs4 := h4.mono le_rfl le_rfl fun w =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  have hcomb := hs123.bind_seqTime (gluePoly_mono_right c d) hs4
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun x => ?_
  · dsimp only [twoStageWrapperControlProfile]; omega
  · dsimp only [twoStageWrapperControlProfile]; omega
  simp only [pmf_norm, Function.comp_def]

/-- **Challenge-bit-uniform finite-control two-stage wrapper bound.** Merges the `false` and `true`
instances of `exists_twoStageWrapper_controlTime` into common overheads `(kGlue, sGlue, c, d)`
independent of `adversary`, `n`, and `bit : Bool`. -/
theorem exists_twoStageWrapper_bool_controlTime
    {α Γ Out Msg : Type} {encX : α ↪ List Bool} {encΓ : Γ ↪ List Bool}
    {encOut : Out ↪ List Bool} {encMsg : Msg ↪ List Bool}
    {prepChoose : α → ℕ × List Bool}
    {glue : Bool → α × ChoiceOut Msg → ProbComp Γ}
    {prepGuess : Bool → (α × ChoiceOut Msg) × Γ → ℕ × List Bool × List Bool}
    {post : ((α × ChoiceOut Msg) × Γ) × Bool → Out}
    (hprepChoose : ComputableInPolyTime prepChoose encX (encProd encUnary encBits))
    (hglue : ∀ bit : Bool, IsPPTOn (encProd encX (encChoiceOut encMsg)) encΓ (glue bit))
    (hprepGuess : ∀ bit : Bool, ComputableInPolyTime (prepGuess bit)
      (encProd (encProd encX (encChoiceOut encMsg)) encΓ) encGuessInput)
    (hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encX (encChoiceOut encMsg)) encΓ) encBool) encOut) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (adversary : AdversaryOf Msg)
      (B : StageControlProfile) (bit : Bool),
      WithinStageControl encMsg n B adversary →
      WithinControlProfile encX encOut n (twoStageWrapperControlProfile kGlue sGlue c d B)
        (fun x => do
          let choice ← adversary.choose (prepChoose x).1 (prepChoose x).2
          let g ← glue bit (x, choice)
          let ⟨n', state, ct⟩ := prepGuess bit ((x, choice), g)
          let b ← adversary.guess n' state ct
          return post (((x, choice), g), b)) := by
  have hwrap (bit : Bool) :=
    exists_twoStageWrapper_controlTime hprepChoose (hglue bit) (hprepGuess bit) hpost
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, h₀⟩ := hwrap false
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h₁⟩ := hwrap true
  refine ⟨k₀ + k₁, s₀ + s₁, c₀ + c₁, d₀ + d₁, by omega, by omega,
    fun n adversary B bit hA => ?_⟩
  cases bit
  · exact (h₀ n adversary B hA).mono
      (by dsimp only [twoStageWrapperControlProfile]; omega)
      (by dsimp only [twoStageWrapperControlProfile]; omega) fun _ =>
      twoStageWrapperSteps_le (by omega) (by omega) (fun _ => le_rfl) (fun _ => le_rfl) _
  · exact (h₁ n adversary B hA).mono
      (by dsimp only [twoStageWrapperControlProfile]; omega)
      (by dsimp only [twoStageWrapperControlProfile]; omega) fun _ =>
      twoStageWrapperSteps_le (by omega) (by omega) (fun _ => le_rfl) (fun _ => le_rfl) _

/-- Lift a scalar length-capped `WithinStageControlUpTo` bound through a `ControlProfile` wrapper
reduction. -/
theorem withinControlProfileUpTo_of_twoStageWrapperControl
    {α Out Msg : Type} {encX : α ↪ List Bool} {encOut : Out ↪ List Bool} {encMsg : Msg ↪ List Bool}
    {maxLen : ℕ → ℕ} {n kGlue sGlue c d : ℕ} {B : StageControlBudgets}
    {adversary : AdversaryOf Msg} {red : α → ProbComp Out}
    (hwrap : ∀ B' : StageControlProfile,
      WithinStageControl encMsg n B' adversary →
      WithinControlProfile encX encOut n
        (twoStageWrapperControlProfile kGlue sGlue c d B') red)
    (hA : WithinStageControlUpTo encMsg (fun k => gluePoly c d (maxLen k))
      (fun k tChooseMax => stageGuessControlLen c d tChooseMax (maxLen k)) n B adversary) :
    WithinControlProfileUpTo encX encOut maxLen n
      (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) red := by
  rcases hA with ⟨⟨T₁, hT₁, hc₁⟩, ⟨T₂, hT₂, hc₂⟩⟩
  refine ⟨twoStageWrapperSteps c d T₁ T₂, fun m hm => ?_,
    hwrap ⟨⟨B.choose.tapes, B.choose.states, T₁⟩, ⟨B.guess.tapes, B.guess.states, T₂⟩⟩
      ⟨hc₁, hc₂⟩⟩
  have hmon2 : Monotone (fun k => 2 * gluePoly c d k) :=
    fun _ _ h => Nat.mul_le_mul_left 2 (gluePoly_mono_right c d h)
  have hm₁ : twoStageStep1 c d T₁ m ≤ twoStageStep1 c d (fun _ => B.choose.steps) (maxLen n) := by
    have hgm := gluePoly_mono_right c d hm
    have hstep1 := stepEnvelope_le fun j hj => hT₁ j (hj.trans hgm)
    simp only [twoStageStep1, stepEnvelope_const]
    omega
  have h12 :
      seqTime (twoStageStep1 c d T₁) (fun k => 2 * gluePoly c d k) m ≤
        seqTime (twoStageStep1 c d (fun _ => B.choose.steps)) (fun k => 2 * gluePoly c d k)
          (maxLen n) := by
    have hg : 2 * gluePoly c d (twoStageStep1 c d T₁ m) ≤
        2 * gluePoly c d (twoStageStep1 c d (fun _ => B.choose.steps) (maxLen n)) :=
      hmon2 hm₁
    simp only [seqTime] at hg ⊢
    omega
  have hm₂ :
      twoStageStep1 c d T₂ (seqTime (twoStageStep1 c d T₁) (fun k => 2 * gluePoly c d k) m) ≤
        twoStageStep1 c d (fun _ => B.guess.steps)
          (seqTime (twoStageStep1 c d (fun _ => B.choose.steps)) (fun k => 2 * gluePoly c d k)
            (maxLen n)) := by
    have hgm := gluePoly_mono_right c d h12
    have hstep2 : stepEnvelope T₂ (gluePoly c d
        (seqTime (twoStageStep1 c d T₁) (fun k => 2 * gluePoly c d k) m)) ≤ B.guess.steps :=
      stepEnvelope_le fun j hj => hT₂ j (hj.trans hgm)
    simp only [twoStageStep1, stepEnvelope_const]
    omega
  have h123 :
      2 * seqTime (twoStageStep1 c d T₁) (fun k => 2 * gluePoly c d k) m +
        twoStageStep1 c d T₂ (seqTime (twoStageStep1 c d T₁) (fun k => 2 * gluePoly c d k) m) + 4 ≤
      2 * seqTime (twoStageStep1 c d (fun _ => B.choose.steps)) (fun k => 2 * gluePoly c d k)
          (maxLen n) +
        twoStageStep1 c d (fun _ => B.guess.steps)
          (seqTime (twoStageStep1 c d (fun _ => B.choose.steps)) (fun k => 2 * gluePoly c d k)
            (maxLen n)) + 4 := by
    omega
  have hg := gluePoly_mono_right c d h123
  dsimp only [twoStageWrapperControlBudget, twoStageWrapperSteps]
  change 2 * (2 * _ + twoStageStep1 c d T₂ _ + 4) +
      gluePoly c d (2 * _ + twoStageStep1 c d T₂ _ + 4) + 4 ≤
    2 * (2 * _ + twoStageStep1 c d (fun _ => B.guess.steps) _ + 4) +
      gluePoly c d (2 * _ + twoStageStep1 c d (fun _ => B.guess.steps) _ + 4) + 4
  omega

/-- Extract uniform `ControlProfile` realizations for both stages of a strict-PPT adversary. -/
theorem AdversaryOf.IsPPT.exists_withinStageControl {Msg : Type} {encMsg : Msg ↪ List Bool}
    {adversary : AdversaryOf Msg} (hA : adversary.IsPPT encMsg) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧ ∀ n, WithinStageControl encMsg n B adversary := by
  obtain ⟨bChoose, hcChoose, hwChoose⟩ := exists_withinControlProfile_of_isPPTOn hA.choose.on
  obtain ⟨bGuess, hcGuess, hwGuess⟩ := exists_withinControlProfile_of_isPPTOn hA.guess
  refine ⟨⟨bChoose, bGuess⟩, hcChoose, hcGuess, fun n => ⟨hwChoose n, hwGuess n⟩⟩

end

end Cslib.Crypto.Encryption
