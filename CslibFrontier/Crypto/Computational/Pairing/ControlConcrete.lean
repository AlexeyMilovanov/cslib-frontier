/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Finite-control concrete co-CDH and Decision BDH predicates and recovery

Provides finite-control concrete predicates over fixed work-tape, control-state, and
encoded-input-length step schedules (`ControlProfile`, `#4088`, `#5285`), asymptotic recovery, and
`0`-query co-CDH lower bounds over pairing groups ([BonehShoup2023]):

* **Co-CDH (`WithinCoCDHControl`, `cocdh_of_controlWithin`, `coCdhZeroSolver`):** bounds co-CDH
  adversaries over `P.G₀.encCoCDHInput P.G₁`, recovers asymptotic `PrimeOrderGroupFamily.CoCDH`
  ([BonehShoup2023], Section 15.5.1, Attack Game 15.1 and Definition 15.3, p. 628), and proves
  the exact `(2 * q - 1) / q ^ 2` win probability (`succProbability_coCdhGame_zeroSolver_eq`) and
  `(M : ℝ≥0)⁻¹` `0`-query guessing lower bound (`inv_le_succProbability_coCdhGame_zeroSolver`,
  `not_cocdh_succWithin_of_zeroSolver`) for `coCdhZeroSolver`.
* **Decision BDH (`WithinDBDHControl`, `dbdh_of_controlWithin`):** bounds Decision BDH
  distinguishers over `P.encDBDHInput` and recovers `PairingGroupFamily.DecisionBDH`
  ([BonehShoup2023], Section 15.6.3.2, Attack Game 15.8 and Definition 15.12, pp. 649–650).

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.WithinCoCDHControl`: finite-control concrete predicate on
  co-CDH adversaries over `P.G₀.encCoCDHInput P.G₁`.
* `Cslib.Crypto.PairingGroupFamily.coCdhZeroSolver`: `0`-query co-CDH solver outputting `0`.
* `Cslib.Crypto.PairingGroupFamily.WithinDBDHControl`: finite-control concrete predicate on
  Decision BDH distinguishers over `P.encDBDHInput`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.cocdh_of_controlWithin`: asymptotic recovery of
  `PrimeOrderGroupFamily.CoCDH` when the concrete error surface is negligible on every
  polynomially bounded step profile.
* `Cslib.Crypto.PairingGroupFamily.isPPT_coCdhZeroSolver`,
  `Cslib.Crypto.PairingGroupFamily.exists_withinCoCDHControl_coCdhZeroSolver`,
  `Cslib.Crypto.PairingGroupFamily.succProbability_coCdhGame_zeroSolver_eq`,
  `Cslib.Crypto.PairingGroupFamily.inv_le_succProbability_coCdhGame_zeroSolver`,
  `Cslib.Crypto.PairingGroupFamily.not_cocdh_succWithin_of_zeroSolver`: uniform strict PPT and
  `WithinCoCDHControl` certificates, exact `(2 * q - 1) / q ^ 2` win probability, and `(M : ℝ≥0)⁻¹`
  guessing lower-bound refutation for `coCdhZeroSolver`.
* `Cslib.Crypto.PairingGroupFamily.dbdh_of_controlWithin`: asymptotic recovery of
  `PairingGroupFamily.DecisionBDH` when the concrete error surface is negligible on every
  polynomially bounded step profile.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.5.1 and 15.6.3.2 (Attack Games 15.1 and 15.8,
  Definitions 15.3 and 15.12, pp. 628 and 649–650).
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control co-CDH predicate, recovery, and zero-guessing refutation -/

/-- Finite-control `ControlProfile` admissibility predicate for co-CDH adversaries over
`P.G₀.encCoCDHInput P.G₁`. -/
abbrev WithinCoCDHControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : P.G₀.CoCDHAdversary P.G₁) : Prop :=
  WithinControlProfile (P.G₀.encCoCDHInput P.G₁) encBits n B fun x =>
    P.G₀.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.leftZero x.leftOne x.rightZero

/-- Recover asymptotic `PrimeOrderGroupFamily.CoCDH` from concrete `WithinCoCDHControl` bounds
that are negligible along every polynomially bounded step profile. -/
theorem cocdh_of_controlWithin (P : PairingGroupFamily) {setup : ℕ → PMF P.G₀.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) (WithinCoCDHControl P) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    P.G₀.CoCDH P.G₁ setup := by
  intro adversary hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hCoCDH n B adversary (hw n)

/-- Trivial `0`-query co-CDH adversary outputting `0 : G₀`. -/
@[expose] def coCdhZeroSolver (P : PairingGroupFamily) : P.G₀.CoCDHAdversary P.G₁ :=
  fun _ _ _ _ _ => pure 0

attribute [local fun_prop] PrimeOrderGroupFamily.encCoCDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_leftZero_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_rightZero_polyTime

/-- `coCdhZeroSolver` is uniform strict PPT. -/
theorem isPPT_coCdhZeroSolver (P : PairingGroupFamily) : (coCdhZeroSolver P).IsPPT := by
  have hd : ComputableInPolyTime (fun x : P.G₀.CoCDHInput P.G₁ => x.groupParameters)
      (P.G₀.encCoCDHInput P.G₁) P.G₀.encDesc := by fun_prop
  exact (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd).isPPTOn.congr fun _ => by
    simp [coCdhZeroSolver, pmf_norm]

/-- `coCdhZeroSolver` runs within a single polynomially bounded finite-control `ControlProfile`
across all `n`. -/
theorem exists_withinCoCDHControl_coCdhZeroSolver (P : PairingGroupFamily) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinCoCDHControl P n B (coCdhZeroSolver P) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_coCdhZeroSolver P)

/-- On fixed group description `d` of prime order `q`, `coCdhZeroSolver` succeeds in `coCdhGame`
with exact probability `(2 * q - 1) / q ^ 2` (matching `α = 0 ∨ β = 0`). -/
theorem succProbability_coCdhGame_zeroSolver_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability (P.G₀.coCdhGame P.G₁ (fun _ => PMF.pure d) (coCdhZeroSolver P) n) =
      ((2 * P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hiff (α β : ZMod (P.G₀.order d)) :
      decide ((0 : P.G₀.Carrier d) = (α * β) • P.G₀.generator d) = decide (α = 0 ∨ β = 0) :=
    decide_eq_decide.mpr (by
      rw [eq_comm, ← zero_smul (ZMod (P.G₀.order d)) (P.G₀.generator d),
        (P.G₀.smul_generator_injective d).eq_iff, mul_eq_zero])
  have hgame : P.G₀.coCdhGame P.G₁ (fun _ => PMF.pure d) (coCdhZeroSolver P) n =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          PMF.pure (decide (α = 0 ∨ β = 0)) := by
    simp only [PrimeOrderGroupFamily.coCdhGame, Game.withSetup, coCdhExperiment, coCdhZeroSolver,
      Cslib.ProbComp.eval_uniform, pmf_norm, hiff]
  rw [Game.succProbability, hgame,
    Probability.PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal
      (0 : ZMod (P.G₀.order d)) 0,
    ZMod.card]
  have hle : 1 ≤ 2 * P.G₀.order d := by have := (P.G₀.prime_order d).two_le; omega
  congr 1
  symm
  apply NNReal.coe_injective
  rw [NNReal.coe_natCast, Nat.cast_sub hle, NNReal.coe_sub (by exact_mod_cast hle)]
  push_cast
  rfl

/-- Across any setup producing groups of order at most `M`, `coCdhZeroSolver` succeeds in
`coCdhGame` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem inv_le_succProbability_coCdhGame_zeroSolver (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {n M : ℕ} (hM : ∀ d ∈ (setup n).support, P.G₀.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (P.G₀.coCdhGame P.G₁ setup (coCdhZeroSolver P) n) := by
  classical
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [PrimeOrderGroupFamily.coCdhGame, Game.withSetup, coCdhExperiment, coCdhZeroSolver,
    pmf_norm, ENNReal.coe_natCast]
  refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have h0 : (M : ℝ≥0∞)⁻¹ ≤ (P.G₀.order d : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))
  refine h0.trans ?_
  simp only [Cslib.ProbComp.eval_uniform, pmf_norm]
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (0 : ZMod (P.G₀.order d)))
  simp [PMF.bind_const, PMF.uniformOfFintype_apply, PMF.pure_apply, ZMod.card]

/-- Any `Within` predicate admitting `coCdhZeroSolver P` at `(n, r)` cannot satisfy
`Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) Within ε` below `(M : ℝ≥0)⁻¹` when every group in
`(setup n).support` has order at most `M`. -/
theorem not_cocdh_succWithin_of_zeroSolver (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {Resource : Type*} {Within : ℕ → Resource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n M : ℕ} {r : Resource}
    (hw : Within n r (coCdhZeroSolver P))
    (hM : ∀ d ∈ (setup n).support, P.G₀.order d ≤ M)
    (hε : ε n r < (M : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) Within ε :=
  Game.SuccWithin.not_of_lt n r (coCdhZeroSolver P) hw
    (hε.trans_le (inv_le_succProbability_coCdhGame_zeroSolver P setup hM))

/-! ### Finite-control Decision BDH predicate and recovery -/

/-- Finite-control concrete predicate on Decision BDH distinguishers over `P.encDBDHInput`. -/
abbrev WithinDBDHControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (distinguisher : P.DBDHDistinguisher) : Prop :=
  WithinControlProfile P.encDBDHInput encBool n B fun x =>
    distinguisher x.secParam x.groupParameters x.leftZero x.leftOne x.rightZero x.thirdOne
      x.candidateTarget

/-- Recover asymptotic `PairingGroupFamily.DecisionBDH` from finite-control `WithinDBDHControl`
bounds that are negligible for every polynomially bounded step profile (`#4088`, `#5285`). -/
theorem dbdh_of_controlWithin {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin (P.dbdhRealGame setup) (P.dbdhRandomGame setup)
      (WithinDBDHControl P) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    P.DecisionBDH setup := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hDBDH n b D (hw n)

-- Checked input-reading non-vacuity witness for `WithinCoCDHControl`: adds `leftZero` and
-- `rightZero` in `G₀` under `groupParameters`, reading the encoded group parameters and elements
-- across all `n`.
private example (P : PairingGroupFamily) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinCoCDHControl P n B fun _ _ u₀ _ v₀ => pure (u₀ + v₀) := by
  refine exists_withinControlProfile_of_isPPTOn ?_
  have hd : ComputableInPolyTime (fun x : P.G₀.CoCDHInput P.G₁ => x.groupParameters)
      (P.G₀.encCoCDHInput P.G₁) P.G₀.encDesc := by fun_prop
  have hu₀ : ComputableInPolyTime
      (fun x : P.G₀.CoCDHInput P.G₁ => P.G₀.encode x.groupParameters x.leftZero)
      (P.G₀.encCoCDHInput P.G₁) encBits := by fun_prop
  have hv₀ : ComputableInPolyTime
      (fun x : P.G₀.CoCDHInput P.G₁ => P.G₀.encode x.groupParameters x.rightZero)
      (P.G₀.encCoCDHInput P.G₁) encBits := by fun_prop
  have hadd := PrimeOrderGroupFamily.computableInPolyTime_encode_add hd hu₀ hv₀
  exact hadd.isPPTOn.congr fun _ => by simp [pmf_norm]

end Cslib.Crypto.PairingGroupFamily
