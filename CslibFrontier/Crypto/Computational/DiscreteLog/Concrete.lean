/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen

/-!
# Concrete Attacks and Finite-Control Bounds for Discrete Logarithms

Explicit zero-guessing attack `PrimeOrderGroupFamily.dlogZeroGuesser` and finite-control
`ControlProfile` admissibility `PrimeOrderGroupFamily.WithinDiscreteLogControl` for
`CslibFrontier/Crypto/Computational/DiscreteLog.lean`:

* `dlogZeroGuesser` is uniform strict PPT (`isPPTOn_dlogZeroGuesser`) and succeeds in
  `F.discreteLogGame setup` with probability at least `(M : ℝ≥0)⁻¹` whenever every group in
  `(setup n).support` has order at most `M` (`inv_le_succProbability_discreteLogGame_zeroGuesser`).
* `WithinDiscreteLogControl` bounds `discreteLogGame` solvers by finite-control
  `ControlTime.ControlProfile` (`WithinControlProfile F.encDiscreteLogInput encBits`) and
  recovers asymptotic `PrimeOrderGroupFamily.DiscreteLog` when the error surface is negligible for
  every polynomially bounded step profile (`discreteLog_of_controlWithin`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.dlogZeroGuesser`: constant discrete-logarithm guesser
  outputting `[]` (`0 : ZMod q`).
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDiscreteLogControl`: finite-control `ControlProfile`
  admissibility predicate for word-level discrete-logarithm solvers.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dlogZeroGuesser`: uniform strict PPT certificate.
* `Cslib.Crypto.PrimeOrderGroupFamily.inv_le_succProbability_discreteLogGame_zeroGuesser`:
  `(M : ℝ≥0)⁻¹` guessing lower bound on `discreteLogGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.discreteLog_of_controlWithin`: asymptotic recovery of
  `PrimeOrderGroupFamily.DiscreteLog` from finite-control `WithinDiscreteLogControl` bounds.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- Constant discrete-logarithm guesser outputting `[]` (representing `0 : ZMod q`). -/
@[expose] def dlogZeroGuesser (_ : ℕ) (_ : F.Desc × List Bool) : ProbComp (List Bool) :=
  pure []

/-- `F.dlogZeroGuesser` is uniform strict PPT. -/
theorem isPPTOn_dlogZeroGuesser :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.dlogZeroGuesser input.1 input.2) :=
  (ComputableInPolyTime.const ([] : List Bool)).isPPTOn

/-- Across any setup producing groups of order at most `M`, `F.dlogZeroGuesser` wins
`F.discreteLogGame setup` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem inv_le_succProbability_discreteLogGame_zeroGuesser (setup : ℕ → PMF F.Desc)
    {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) := by
  classical
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [discreteLogGame, dlogZeroGuesser, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_pure, PMF.pure_bind, ENNReal.coe_natCast]
  refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
  simp only [show (ofBits [] : ZMod (F.order d)) = 0 from Nat.cast_zero, PMF.bind_apply]
  rw [tsum_eq_single (0 : ZMod (F.order d)) fun α hα => by simp [Ne.symm hα]]
  simpa [PMF.uniformOfFintype_apply, ZMod.card] using
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))

/-- A discrete-logarithm solver over `F` runs within finite-control profile `B` on
`F.encDiscreteLogInput`. -/
abbrev WithinDiscreteLogControl (n : ℕ) (B : ControlProfile)
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) : Prop :=
  WithinControlProfile F.encDiscreteLogInput encBits n B fun p => adversary p.1 p.2

/-- Recover asymptotic `PrimeOrderGroupFamily.DiscreteLog` from finite-control
`WithinDiscreteLogControl` bounds that are negligible for every polynomially bounded step
profile. -/
theorem discreteLog_of_controlWithin {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.DiscreteLog setup := by
  intro adv hA
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg b hb) fun n => hdlog n b adv (hw n)

/-- Lift a uniform strict-PPT `(clock, queryBound, pkLen)`-parameterized discrete-logarithm solver
to uniform `ComputesInTimeOn` with parameter-independent polynomial constants `(C, D)`. -/
theorem exists_computesInTimeOn_of_isPPTOn_tripleUnary
    (core : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) → ProbComp (List Bool))
    (hcore : IsPPTOn (encProd (encProd encUnary (encProd encUnary encUnary)) F.encDiscreteLogInput)
      encBits core) :
    ∃ C D : ℕ, ∀ clock queryBound pkLen : ℕ,
      ComputesInTimeOn F.encDiscreteLogInput encBits
        (fun (n, d, pk) =>
          C * (n + (F.encDesc d).length + pk.length + clock + queryBound + pkLen + 1) ^ D)
        (fun (n, d, pk) => core ((clock, queryBound, pkLen), (n, d, pk))) := by
  obtain ⟨Tcore, hTcore, hcore_time⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hcore
  obtain ⟨c₀, d₀, hle₀⟩ := hTcore.exists_le
  let D := max 1 d₀
  let C := 60 * (c₀ * 10 ^ D + 1)
  refine ⟨C, D, fun clock queryBound pkLen => ?_⟩
  let encP := encProd encUnary (encProd encUnary encUnary)
  let params := (clock, queryBound, pkLen)
  have hcomp := (ComputesInTimeOn.prependConst encP F.encDiscreteLogInput params).bind hcore_time
    fun _ _ hb => by
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
      subst hb
      exact le_rfl
  refine (hcomp.congr fun (_, _, _) => rfl).mono fun (n, d, pk) => ?_
  let L := n + (F.encDesc d).length + pk.length + clock + queryBound + pkLen + 1
  have hfull : (encProd encP F.encDiscreteLogInput (params, (n, d, pk))).length + 1 ≤ 10 * L := by
    enc_len [encP, params, encDiscreteLogInput]
  have henc_p : (encP params).length = 2 * clock + 2 * queryBound + pkLen + 2 := by
    enc_len [encP, params]
  have henc_b : (F.encDiscreteLogInput (n, d, pk)).length =
      2 * n + 2 * (F.encDesc d).length + pk.length + 2 := by enc_len [encDiscreteLogInput]
  have hcore_le : Tcore (params, (n, d, pk)) ≤ c₀ * 10 ^ D * L ^ D := by
    refine (hle₀ (params, (n, d, pk))).trans ?_
    calc c₀ * ((encProd encP F.encDiscreteLogInput (params, (n, d, pk))).length + 1) ^ d₀
        ≤ c₀ * ((encProd encP F.encDiscreteLogInput (params, (n, d, pk))).length + 1) ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right 1 d₀))
      _ ≤ c₀ * (10 * L) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfull D)
      _ = c₀ * 10 ^ D * L ^ D := by rw [mul_pow, mul_assoc]
  have h1L : 1 ≤ L ^ D := Nat.one_le_pow _ _ (by omega)
  have hLpow : L ≤ L ^ D := Nat.le_self_pow (by omega) L
  have hprep_le : 2 * (2 * (encP params).length + 3) + 2 +
      (2 * (F.encDiscreteLogInput (n, d, pk)).length + 4) ≤ 25 * L := by
    rw [henc_p, henc_b]; omega
  have h1 : 50 * L ≤ 50 * (c₀ * 10 ^ D + 1) * L ^ D := by nlinarith
  have h2 : 4 ≤ 4 * (c₀ * 10 ^ D + 1) * L ^ D := by nlinarith
  have h3 : c₀ * 10 ^ D * L ^ D ≤ (c₀ * 10 ^ D + 1) * L ^ D :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  calc 2 * (2 * (2 * (encP params).length + 3) + 2 +
        (2 * (F.encDiscreteLogInput (n, d, pk)).length + 4)) + Tcore (params, (n, d, pk)) + 4
      ≤ 50 * L + c₀ * 10 ^ D * L ^ D + 4 := by omega
    _ ≤ C * L ^ D := by simp only [C]; linarith

-- Checked input-reading non-vacuity witness for `WithinDiscreteLogControl`: doubling the
-- encoded group element `w` under group parameters `d` reads both `d` and `w` across all `n`.
private example :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.WithinDiscreteLogControl n B fun _ input =>
        pure (F.add (input.1, input.2, input.2)) := by
  have hsnd : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool => p.2)
      F.encDiscreteLogInput (encProd F.encDesc encBits) :=
    ComputableInPolyTime.snd encUnary (encProd F.encDesc encBits)
  exact exists_withinControlProfile_of_isPPTOn
    (F.computableInPolyTime_add_comp hsnd.fst' hsnd.snd' hsnd.snd').isPPTOn

end Cslib.Crypto.PrimeOrderGroupFamily
