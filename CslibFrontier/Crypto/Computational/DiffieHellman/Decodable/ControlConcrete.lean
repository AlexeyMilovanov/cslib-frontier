/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.WordControlConcrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PolyTime

/-!
# Finite-control concrete CDH bounds and word-to-typed CDH reduction

Provides finite-control `ControlProfile` admissibility `PrimeOrderGroupFamily.WithinCDHControl`
for typed CDH adversaries, asymptotic recovery `PrimeOrderGroupFamily.cdh_of_controlWithin`, and
adversary-independent finite-control overhead certificates lifting `WithinWordCDHControl` to
`WithinCDHControl` for `DecodablePrimeOrderGroupFamily.wordToTypedCDHAdversary` (both
`ControlProfile` and length-capped scalar `StageControlBudget` forms).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinCDHControl`: finite-control `ControlProfile`
  admissibility predicate for typed CDH adversaries.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.wordToTypedSteps`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.wordToTypedControlProfile`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.wordToTypedControlBudget`: explicit wrapper step
  schedule, `ControlProfile`, and scalar `StageControlBudget` for `wordToTypedCDHAdversary`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.cdh_of_controlWithin`: asymptotic recovery of
  `PrimeOrderGroupFamily.CDH` from `WithinCDHControl` bounds negligible on polynomial step
  profiles.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.polynomiallyBounded_wordToTypedSteps`: polynomial
  closure of `wordToTypedSteps`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.exists_withinCDHControl_wordToTypedCDHAdversary`:
  adversary-independent `(kGlue, sGlue, c, d)` finite-control lift for `wordToTypedCDHAdversary`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.withinCDHControlUpTo_wordToTypedCDHAdversary`:
  scalar length-capped finite-control lift for `wordToTypedCDHAdversary`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.wordCDH_succWithin_of_cdh`: concrete finite-control
  `SuccWithin` reduction from `WithinWordCDHControl` to `WithinCDHControl`.
-/

public section

namespace Cslib.Crypto

open Cslib.Crypto.Encryption Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

namespace PrimeOrderGroupFamily

/-- A typed CDH adversary over `F` runs within `ControlProfile` `B` on `F.encCDHInput`. -/
abbrev WithinCDHControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : F.CDHAdversary) : Prop :=
  WithinControlProfile F.encCDHInput encBits n B fun x =>
    F.encode x.groupParameters <$> adversary x.secParam x.groupParameters x.leftPublic x.rightPublic

/-- Recover asymptotic `PrimeOrderGroupFamily.CDH` from finite-control `WithinCDHControl` bounds
that are negligible on every polynomially bounded step profile. -/
theorem cdh_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcdh : Game.SuccWithin (F.cdhGame setup) (WithinCDHControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.CDH setup := by
  intro A hA
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg b hb) fun n => hcdh n b A (hw n)

-- Checked input-reading non-vacuity witness for `WithinCDHControl`: encodes
-- `leftPublic + rightPublic` under `groupParameters`, reading `F.encCDHInput` across every `n`.
private example (F : PrimeOrderGroupFamily) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinCDHControl F n B fun _ _ u v => pure (u + v) := by
  have hd : ComputableInPolyTime (fun x : F.CDHInput => x.groupParameters)
      F.encCDHInput F.encDesc := F.encCDHInput_groupParameters_polyTime .id'
  have hu : ComputableInPolyTime (fun x : F.CDHInput => F.encode x.groupParameters x.leftPublic)
      F.encCDHInput encBits := F.encCDHInput_leftPublic_polyTime .id'
  have hv : ComputableInPolyTime (fun x : F.CDHInput => F.encode x.groupParameters x.rightPublic)
      F.encCDHInput encBits := F.encCDHInput_rightPublic_polyTime .id'
  have hadd : IsPPTOn F.encCDHInput encBits fun x : F.CDHInput =>
      F.encode x.groupParameters <$> (pure (x.leftPublic + x.rightPublic) : ProbComp _) :=
    (F.computableInPolyTime_add_comp hd hu hv).isPPTOn.congr fun x => by
      simp [PrimeOrderGroupFamily.add_encode]
  exact exists_withinControlProfile_of_isPPTOn hadd

end PrimeOrderGroupFamily

namespace DecodablePrimeOrderGroupFamily

attribute [local fun_prop]
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_secParam_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_groupParameters_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_leftPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encCDHInput_rightPublic_polyTime

/-- Step schedule achieved by wrapping a word-level CDH solver inside
`DecodablePrimeOrderGroupFamily.wordToTypedCDHAdversary`. -/
@[expose] def wordToTypedSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (twoStageStep1 c d t) (gluePoly c d)

/-- Finite-control profile achieved by `DecodablePrimeOrderGroupFamily.wordToTypedCDHAdversary`. -/
@[expose] def wordToTypedControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := wordToTypedSteps c d B.profile

/-- Scalar finite-control budget achieved by `wordToTypedCDHAdversary` at input length `m`. -/
@[expose] def wordToTypedControlBudget (kGlue sGlue c d : ℕ) (B : StageControlBudget)
    (m : ℕ) : StageControlBudget where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  steps := wordToTypedSteps c d (fun _ => B.steps) m

/-- `wordToTypedSteps` preserves `PolynomiallyBounded` schedules. -/
theorem polynomiallyBounded_wordToTypedSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (wordToTypedSteps c d t) :=
  polynomiallyBounded_seqTime (polynomiallyBounded_twoStageStep1 ht)
    (polynomiallyBounded_gluePoly c d)

/-- **Adversary-independent finite-control overhead for `wordToTypedCDHAdversary`:** fixed
overheads `(kGlue, sGlue, c, d)` lift `WithinWordCDHControl` to `WithinCDHControl`. -/
theorem exists_withinCDHControl_wordToTypedCDHAdversary (F : DecodablePrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (B : ControlProfile)
      (adversary : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)),
      PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily n B adversary →
      PrimeOrderGroupFamily.WithinCDHControl F.toPrimeOrderGroupFamily n
        (wordToTypedControlProfile kGlue sGlue c d B)
        (F.wordToTypedCDHAdversary adversary) := by
  let prep (x : F.toPrimeOrderGroupFamily.CDHInput) : ℕ × F.Desc × List Bool × List Bool :=
    (x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic,
      F.encode x.groupParameters x.rightPublic)
  let post (w : F.toPrimeOrderGroupFamily.CDHInput × List Bool) : List Bool :=
    if F.isElem (w.1.groupParameters, w.2) then w.2 else F.encode w.1.groupParameters 0
  have hprep : ComputableInPolyTime prep F.toPrimeOrderGroupFamily.encCDHInput
      F.toPrimeOrderGroupFamily.encWordCDHInput := by
    polytime [prep]
  have hpost : ComputableInPolyTime post
      (encProd F.toPrimeOrderGroupFamily.encCDHInput encBits) encBits := by
    polytime [post]
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_keep_prep_controlTime hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨t₂ + t₁ + 2, s₁ + s₂ + compOverheadStates, c, d, by omega, by omega,
    fun n B adversary hA => ?_⟩
  have hs1 := (h1 hA).mono (t₂ := fun a =>
      twoStageStep1 c d B.profile (F.toPrimeOrderGroupFamily.encCDHInput a).length)
      le_rfl le_rfl fun _ =>
    twoStageStep1_le (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂) (fun _ => le_rfl) _
  have hs2 := h2.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁) le_rfl
  have hcomb := hs1.bind_seqTime (gluePoly_mono_right c d) hs2
  refine (hcomb.mono (by dsimp only [wordToTypedControlProfile]; omega)
    (by dsimp only [wordToTypedControlProfile]; omega) fun _ => le_rfl).congr fun x => ?_
  simp only [DecodablePrimeOrderGroupFamily.wordToTypedCDHAdversary, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, pmf_norm, Function.comp_def, prep, post]
  refine congrArg (PMF.map · _) (funext fun guess => ?_)
  exact (F.encode_decode_getD x.groupParameters guess 0).symm

/-- Scalar length-capped lift for `wordToTypedCDHAdversary`. -/
theorem withinCDHControlUpTo_wordToTypedCDHAdversary
    {F : DecodablePrimeOrderGroupFamily} {maxLen : ℕ → ℕ} {n kGlue sGlue c d : ℕ}
    {B : StageControlBudget}
    {adversary : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)}
    (hwrap : ∀ B' : ControlProfile,
      PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily n B' adversary →
      PrimeOrderGroupFamily.WithinCDHControl F.toPrimeOrderGroupFamily n
        (wordToTypedControlProfile kGlue sGlue c d B')
        (F.wordToTypedCDHAdversary adversary))
    (hA : WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun k => gluePoly c d (maxLen k)) n B fun x => adversary x.1 x.2) :
    WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encCDHInput encBits maxLen n
      (wordToTypedControlBudget kGlue sGlue c d B (maxLen n))
      (fun x => F.encode x.groupParameters <$>
        F.wordToTypedCDHAdversary adversary x.secParam x.groupParameters x.leftPublic
          x.rightPublic) := by
  rcases hA with ⟨T, hT, hc⟩
  refine ⟨wordToTypedSteps c d T, fun m hm => ?_, hwrap ⟨B.tapes, B.states, T⟩ hc⟩
  have h1 := twoStageStep1_le_const hm hT
  have hg := gluePoly_mono_right c d h1
  dsimp only [wordToTypedControlBudget, wordToTypedSteps, seqTime]
  omega

/-- Concrete finite-control `SuccWithin` reduction from `WithinWordCDHControl` to `WithinCDHControl`
for every `DecodablePrimeOrderGroupFamily`. -/
theorem wordCDH_succWithin_of_cdh (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hcdh : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhGame setup)
      (PrimeOrderGroupFamily.WithinCDHControl F.toPrimeOrderGroupFamily) ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.SuccWithin
      (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily)
      fun n B => ε n (wordToTypedControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinCDHControl_wordToTypedCDHAdversary F
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  simpa using Game.SuccWithin.of_reduction hcdh
    F.wordToTypedCDHAdversary
    (fun _ B => wordToTypedControlProfile kGlue sGlue c d B)
    (fun _ _ => 1) (fun _ _ => 0)
    hmap
    (fun n _ A _ => by
      simpa using F.succProbability_cdhWordGame_le_cdhGame setup A n)

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
