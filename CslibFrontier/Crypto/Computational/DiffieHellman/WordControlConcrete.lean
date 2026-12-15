/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.SquareDH
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Finite-control concrete bounds for word-level CDH and Square-DH

Provides finite-control `ControlProfile` admissibility predicates (`WithinWordSqDHControl` and
`WithinWordCDHControl`) over `PrimeOrderGroupFamily`, an existential finite-control certificate and
`(M : ℝ≥0)⁻¹` win-probability lower bound for `PrimeOrderGroupFamily.wordZeroCDHSolver`, and
asymptotic recovery of `PrimeOrderGroupFamily.WordCDH` and `PrimeOrderGroupFamily.CDH`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinWordSqDHControl`: finite-control `ControlProfile`
  admissibility predicate for word-level Square-DH solvers.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinWordCDHControl`: finite-control `ControlProfile`
  admissibility predicate for word-level CDH solvers.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinWordCDHControl_wordZeroCDHSolver`: existential
  finite-control `ControlProfile` certificate for `F.wordZeroCDHSolver`.
* `Cslib.Crypto.PrimeOrderGroupFamily.inv_le_succProbability_cdhWordGame_wordZeroCDHSolver`:
  `(M : ℝ≥0)⁻¹` win-probability lower bound for `F.wordZeroCDHSolver` on groups of order `≤ M`.
* `Cslib.Crypto.PrimeOrderGroupFamily.wordCDH_of_controlWithin`: asymptotic recovery of
  `PrimeOrderGroupFamily.WordCDH` from `WithinWordCDHControl` bounds negligible on polynomial step
  profiles.
* `Cslib.Crypto.PrimeOrderGroupFamily.cdh_of_wordControlWithin`: asymptotic recovery of
  `PrimeOrderGroupFamily.CDH` from `WithinWordCDHControl` bounds negligible on polynomial step
  profiles.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- Finite-control `ControlProfile` admissibility predicate for word-level Square-DH solvers. -/
abbrev WithinWordSqDHControl (n : ℕ) (B : ControlProfile)
    (sqAdv : ℕ → F.Desc → List Bool → ProbComp (List Bool)) : Prop :=
  WithinControlProfile F.encWordSqDHInput encBits n B fun (m, d, pkWord) => sqAdv m d pkWord

/-- Finite-control `ControlProfile` admissibility predicate for word-level CDH solvers. -/
abbrev WithinWordCDHControl (n : ℕ) (B : ControlProfile)
    (adv : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)) : Prop :=
  WithinControlProfile F.encWordCDHInput encBits n B fun x => adv x.1 x.2

/-- Existential finite-control `ControlProfile` certificate for `F.wordZeroCDHSolver`. -/
theorem exists_withinWordCDHControl_wordZeroCDHSolver :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, F.WithinWordCDHControl n B F.wordZeroCDHSolver :=
  exists_withinControlProfile_of_isPPTOn F.isPPTOn_wordZeroCDHSolver

/-- Whenever every supported group in `(setup n).support` has order at most `M`,
`F.wordZeroCDHSolver` wins `F.cdhWordGame setup` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem inv_le_succProbability_cdhWordGame_wordZeroCDHSolver (setup : ℕ → PMF F.Desc)
    {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (F.cdhWordGame setup F.wordZeroCDHSolver n) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [cdhWordGame, wordZeroCDHSolver, Game.withSetup, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm, ENNReal.coe_natCast]
  refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
  rw [PMF.bind_apply]
  refine le_trans (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd)))
    (le_trans ?_ (le_tsum _ (0 : ZMod (F.order d))))
  simp [PMF.bind_const, PMF.uniformOfFintype_apply, PMF.pure_apply, ZMod.card]

/-- Recover asymptotic `PrimeOrderGroupFamily.WordCDH` from finite-control `WithinWordCDHControl`
bounds that are negligible along every polynomially bounded step profile. -/
theorem wordCDH_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.cdhWordGame setup) (WithinWordCDHControl F) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    F.WordCDH setup := by
  intro adv hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hCDH n B adv (hw n)

/-- Recover asymptotic `PrimeOrderGroupFamily.CDH` from finite-control `WithinWordCDHControl`
bounds that are negligible along every polynomially bounded step profile. -/
theorem cdh_of_wordControlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.cdhWordGame setup) (WithinWordCDHControl F) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    F.CDH setup :=
  (wordCDH_of_controlWithin hCDH hneg).cdh

-- Checked input-reading non-vacuity witnesses for `WithinWordSqDHControl` and
-- `WithinWordCDHControl`: both compute group addition on `d` and the input word(s), reading the
-- full encoded parameters and elements across every `n`.
private example :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.WithinWordSqDHControl n B fun _ d pkWord =>
        pure (F.add (d, pkWord, pkWord))) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.WithinWordCDHControl n B fun _ input =>
        pure (F.add (input.1, input.2.1, input.2.2))) := by
  refine ⟨exists_withinControlProfile_of_isPPTOn ?_,
    exists_withinControlProfile_of_isPPTOn ?_⟩
  · have h : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool => x.2)
        F.encWordSqDHInput (encProd F.encDesc encBits) := by fun_prop
    have hadd := F.computableInPolyTime_add_comp h.fst' h.snd' h.snd'
    exact hadd.isPPTOn
  · have h : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool × List Bool => x.2)
        F.encWordCDHInput (encProd F.encDesc (encProd encBits encBits)) := by fun_prop
    have hadd := F.computableInPolyTime_add_comp h.fst' h.snd'.fst' h.snd'.snd'
    exact hadd.isPPTOn

end Cslib.Crypto.PrimeOrderGroupFamily
