/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Factoring.LinearRelation
public import CslibFrontier.Crypto.Computational.Factoring.PollardRho
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.RealizePPT

/-!
# Quantitative Weak-Modulus and Pollard-Rho Factoring Attacks

Partial-mass lower bounds on the success probability of explicit factoring attacks in
`modulusFactoringGame`, together with asymptotic refutations of `ModulusFactoringHard` for modulus
generators that place non-negligible mass on weak moduli. The attacks build on
`CslibFrontier.Crypto.Computational.Factoring`,
`CslibFrontier.Crypto.Computational.Factoring.WeakModuli`,
`CslibFrontier.Crypto.Computational.Factoring.LinearRelation`, and
`CslibFrontier.Crypto.Computational.Factoring.PollardRho`.

## Caveats and scope

* `rhoFactorPure` and `rhoFactorAdversary` evaluate `rhoFactorLoop` as a pure `ProbComp` adversary
  without a Turing-machine runtime certificate (`#5285`), so the Pollard-rho bound has no
  asymptotic `ModulusFactoringHard` refutation here.

## Main definitions

* `Cslib.Crypto.ShareNontrivialFactor`, `Cslib.Crypto.SharesFactorWith`,
  `Cslib.Crypto.HasCloseFactors`, `Cslib.Crypto.HasLinearCloseFactors`,
  `Cslib.Crypto.HasFloydCycleWitness`: structural weak-modulus and cycle-detection predicates.
* `Cslib.Crypto.sharedFactorModuliGame`, `Cslib.Crypto.sharedFactorGcdAdversary`,
  `Cslib.Crypto.knownCompanionGcdAdversary`: two-modulus and known-companion GCD attacks.
* `Cslib.Crypto.fermatFactorAdversary`, `Cslib.Crypto.fermatFactorLinearAdversary`: deterministic
  polynomial-time factoring adversaries invoking `fermatFactor` and `fermatFactorLinear`.
* `Cslib.Crypto.rhoFactorPure`, `Cslib.Crypto.rhoFactorAdversary`: `B n`-step Pollard's rho
  adversary invoking computable `rhoFactorLoop`.
* `Cslib.Crypto.WithinModulusFactoringControl`: finite-control `ControlTime.ControlProfile`
  admissibility predicate for modulus factoring adversaries.

## Main results

* `Cslib.Crypto.succProbability_modulusFactoringGame_pure_ge_toOuterMeasure`,
  `Cslib.Crypto.succProbability_modulusFactoringGame_pure_eq_one`: any pure solver that factors a
  set `S` of moduli wins with probability at least the mass of `S` (exactly `1` on the support).
* `Cslib.Crypto.succProbability_sharedFactorModuliGame_gcd_ge_toOuterMeasure`,
  `Cslib.Crypto.succProbability_modulusFactoringGame_knownCompanionGcd_ge_toOuterMeasure`,
  `Cslib.Crypto.succProbability_modulusFactoringGame_fermatFactor_ge_toOuterMeasure`,
  `Cslib.Crypto.succProbability_modulusFactoringGame_fermatFactorLinear_ge_toOuterMeasure`,
  `Cslib.Crypto.succProbability_modulusFactoringGame_rho_ge_toOuterMeasure`: partial-mass
  `toOuterMeasure` lower bounds for each attack.
* `Cslib.Crypto.not_modulusFactoringHard_of_sharedFactor`,
  `Cslib.Crypto.not_modulusFactoringHard_of_closeFactors`,
  `Cslib.Crypto.not_modulusFactoringHard_of_linearRelation`: asymptotic refutations of
  `ModulusFactoringHard` by uniform strict `IsPPTOn` adversaries whenever the weak set keeps
  non-negligible mass.
* `Cslib.Crypto.modulusFactoringHard_of_controlWithin`: asymptotic recovery of uniform
  strict-PPT `ModulusFactoringHard` from negligible finite-control bounds (`#4088`).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 9.2.3
  (Definition 9.45) and Section 10.1.2 (Algorithm 10.2, pp. 368–369).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections
  16.4.2 and 16.4.2.1 (pp. 698–699), and Exercise 16.14 (p. 710).
* [S. Goldwasser, M. Bellare, *Lecture Notes on Cryptography*][GoldwasserBellare2008],
  Section 2.3.4, p. 29, and [D. Hofheinz, E. Kiltz, V. Shoup, *Practical Chosen Ciphertext Secure
  Encryption from Factoring*][HofheinzKiltzShoup2013], Section 3.1, Definition 3, p. 4 for the
  underlying asymptotic `ModulusFactoringHard` assumption (`WithinModulusFactoringControl` and
  `modulusFactoringHard_of_controlWithin` are original finite-control library infrastructure).
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### Finite-control predicates and asymptotic recovery -/

/-- A modulus factoring adversary runs within finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `encProd encUnary encNat (n, N)`. -/
abbrev WithinModulusFactoringControl (n : ℕ) (B : ControlProfile)
    (factorer : ℕ → ℕ → ProbComp (ℕ × ℕ)) : Prop :=
  WithinControlProfile (encProd encUnary encNat) (encProd encNat encNat) n B fun x =>
    factorer x.1 x.2

/-- Recover uniform strict-PPT `ModulusFactoringHard` from original finite-control
`WithinModulusFactoringControl` bounds that are negligible for every polynomially bounded step
profile. -/
theorem modulusFactoringHard_of_controlWithin {modGen : ℕ → PMF ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hFac : Game.SuccWithin (modulusFactoringGame modGen) WithinModulusFactoringControl ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    ModulusFactoringHard modGen := by
  intro F hF
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hF
  exact negligible_of_le (hneg b hb) fun n => hFac n b F (hw n)

/-! ### Generic pure-solver lower bounds in `modulusFactoringGame` -/

section PureAttackHelpers

/-- Any pure deterministic factoring solver `solver` whose outputs on `S` give valid nontrivial
factorizations `(a, b)` of `N` succeeds in `modulusFactoringGame` with probability at least the
`modGen n`-mass of `S`. -/
theorem succProbability_modulusFactoringGame_pure_ge_toOuterMeasure
    (modGen : ℕ → PMF ℕ) (solver : ℕ → ℕ → ℕ × ℕ) (n : ℕ) (S : Set ℕ)
    (hS : ∀ N ∈ S,
      1 < (solver n N).1 ∧ 1 < (solver n N).2 ∧ (solver n N).1 * (solver n N).2 = N) :
    ((modGen n).toOuterMeasure S).toNNReal ≤
      Game.succProbability (modulusFactoringGame modGen (fun k N => pure (solver k N)) n) := by
  simp only [modulusFactoringGame, ProbComp.eval_pure, Bind.bind, PMF.pure_bind]
  exact (ENNReal.toNNReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    ((modGen n).toOuterMeasure.mono fun N hN => decide_eq_true (hS N hN))).trans_eq
    (Game.succProbability_map_eq_toOuterMeasure (modGen n) _).symm

/-- If every `N ∈ (modGen n).support` is factored nontrivially by `solver n N`, then
`fun k N => pure (solver k N)` wins `modulusFactoringGame modGen` at parameter `n` with exact
probability `1`. -/
theorem succProbability_modulusFactoringGame_pure_eq_one
    (modGen : ℕ → PMF ℕ) (solver : ℕ → ℕ → ℕ × ℕ) (n : ℕ)
    (hS : ∀ N ∈ (modGen n).support,
      1 < (solver n N).1 ∧ 1 < (solver n N).2 ∧ (solver n N).1 * (solver n N).2 = N) :
    Game.succProbability (modulusFactoringGame modGen (fun k N => pure (solver k N)) n) = 1 := by
  simp only [modulusFactoringGame, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.pure_bind]
  exact Game.succProbability_bind_eq_of_support _ fun N hN =>
    Game.succProbability_eq_one_iff.mpr (by simp [hS N hN])

private theorem not_modulusFactoringHard_of_pure_ge {modGen : ℕ → PMF ℕ}
    (A : ℕ → ℕ → ProbComp (ℕ × ℕ))
    (hA : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat) fun input => A input.1 input.2)
    (S : ℕ → Set ℕ)
    (hge : ∀ n, ((modGen n).toOuterMeasure (S n)).toNNReal ≤
      Game.succProbability (modulusFactoringGame modGen A n))
    (hnonneg : ¬ Negligible fun n => ((modGen n).toOuterMeasure (S n)).toNNReal) :
    ¬ ModulusFactoringHard modGen :=
  fun h => hnonneg (negligible_of_le (h A hA) hge)

end PureAttackHelpers

/-! ### Weak moduli: shared factors and close factors -/

section WeakModuliAttacks

/-- Structural shared-factor condition on a modulus pair `pair = (N₁, N₂)`: both moduli share a
nontrivial factor `p > 1` with nontrivial coprime cofactors `q₁, q₂ > 1`. -/
@[expose] def ShareNontrivialFactor (pair : ℕ × ℕ) : Prop :=
  ∃ p q₁ q₂ : ℕ, 1 < p ∧ 1 < q₁ ∧ 1 < q₂ ∧ Nat.Coprime q₁ q₂ ∧
    pair.1 = p * q₁ ∧ pair.2 = p * q₂

/-- Pairwise shared-factor game: sample `(N₁, N₂) ← pairGen n`, run `A n (N₁, N₂)`, and accept
when `A` returns a nontrivial factor dividing both `N₁` and `N₂`. -/
@[expose] noncomputable def sharedFactorModuliGame (pairGen : ℕ → PMF (ℕ × ℕ))
    (A : ℕ → ℕ × ℕ → ProbComp ℕ) (n : ℕ) : Game := do
  let pair ← pairGen n
  let d ← ProbComp.eval (A n pair)
  return decide (IsNontrivialFactor pair.1 d ∧ IsNontrivialFactor pair.2 d)

/-- GCD adversary taking a pair of moduli `(N₁, N₂)` and returning `Nat.gcd N₁ N₂`. -/
@[expose] def sharedFactorGcdAdversary : ℕ → ℕ × ℕ → ProbComp ℕ :=
  fun _ pair => pure (Nat.gcd pair.1 pair.2)

/-- Whenever `(N₁, N₂) ∈ S` satisfy `ShareNontrivialFactor`, `sharedFactorGcdAdversary` wins
`sharedFactorModuliGame pairGen` with probability at least the `pairGen n`-mass of `S`. -/
theorem succProbability_sharedFactorModuliGame_gcd_ge_toOuterMeasure
    (pairGen : ℕ → PMF (ℕ × ℕ)) (n : ℕ) (S : Set (ℕ × ℕ))
    (hS : ∀ pair ∈ S, ShareNontrivialFactor pair) :
    ((pairGen n).toOuterMeasure S).toNNReal ≤
      Game.succProbability (sharedFactorModuliGame pairGen sharedFactorGcdAdversary n) := by
  simp only [sharedFactorModuliGame, sharedFactorGcdAdversary, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  refine (ENNReal.toNNReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    ((pairGen n).toOuterMeasure.mono fun pair hpair => decide_eq_true ?_)).trans_eq
    (Game.succProbability_map_eq_toOuterMeasure (pairGen n) _).symm
  obtain ⟨p, q₁, q₂, hp, hq₁, hq₂, hcop, h1, h2⟩ := hS pair hpair
  have hgcd : Nat.gcd pair.1 pair.2 = p := by
    rw [h1, h2, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  exact hgcd ▸ ⟨⟨h1 ▸ dvd_mul_right p q₁, hp, h1 ▸ lt_mul_of_one_lt_right (by omega) hq₁⟩,
    ⟨h2 ▸ dvd_mul_right p q₂, hp, h2 ▸ lt_mul_of_one_lt_right (by omega) hq₂⟩⟩

/-- Structural known-companion shared-factor condition: `N` shares a nontrivial factor `p > 1` with
companion modulus `M`, with nontrivial cofactor `q₁ > 1` coprime to `M`'s cofactor `q₂`. -/
@[expose] def SharesFactorWith (M N : ℕ) : Prop :=
  ∃ p q₁ q₂ : ℕ, 1 < p ∧ 1 < q₁ ∧ Nat.Coprime q₁ q₂ ∧ N = p * q₁ ∧ M = p * q₂

/-- Known-companion GCD factoring adversary against `modulusFactoringGame`: given a second
published modulus `M₀ n`, return `(Nat.gcd N (M₀ n), N / Nat.gcd N (M₀ n))`. -/
@[expose] def knownCompanionGcdAdversary (M₀ : ℕ → ℕ) : ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun n N =>
    let d := Nat.gcd N (M₀ n)
    pure (d, N / d)

/-- Whenever the companion modulus family `M₀ : ℕ → ℕ` is computable in polynomial time,
`knownCompanionGcdAdversary M₀` is uniform strict `IsPPTOn`. -/
theorem isPPTOn_knownCompanionGcdAdversary {M₀ : ℕ → ℕ}
    (hM : ComputableInPolyTime M₀ encUnary encNat) :
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      fun input => knownCompanionGcdAdversary M₀ input.1 input.2 := by
  realize_ppt [knownCompanionGcdAdversary]

private theorem knownCompanionGcd_ok {N M : ℕ} (h : SharesFactorWith M N) :
    let d := Nat.gcd N M
    1 < d ∧ 1 < N / d ∧ d * (N / d) = N := by
  obtain ⟨p, q₁, q₂, hp, hq₁, hcop, hN, hM⟩ := h
  have hgcd : Nat.gcd N M = p := by rw [hN, hM, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  have hdiv : N / Nat.gcd N M = q₁ := by rw [hgcd, hN, Nat.mul_div_cancel_left q₁ (by omega)]
  exact ⟨by simpa [hgcd] using hp, by simpa [hdiv] using hq₁, by rw [hdiv, hgcd, hN]⟩

/-- When moduli in `S` share a nontrivial factor `p > 1` with `M₀ n` with coprime cofactors,
`knownCompanionGcdAdversary M₀` factors them in `modulusFactoringGame` with probability at least
`(modGen n).toOuterMeasure S`. -/
theorem succProbability_modulusFactoringGame_knownCompanionGcd_ge_toOuterMeasure
    (modGen : ℕ → PMF ℕ) (M₀ : ℕ → ℕ) (n : ℕ) (S : Set ℕ)
    (hS : ∀ N ∈ S, SharesFactorWith (M₀ n) N) :
    ((modGen n).toOuterMeasure S).toNNReal ≤
      Game.succProbability (modulusFactoringGame modGen (knownCompanionGcdAdversary M₀) n) :=
  succProbability_modulusFactoringGame_pure_ge_toOuterMeasure modGen
    (fun k N => (Nat.gcd N (M₀ k), N / Nat.gcd N (M₀ k))) n S fun N hN =>
      knownCompanionGcd_ok (hS N hN)

/-- Polynomial-time shared-factor refutation of asymptotic `ModulusFactoringHard modGen` whenever
some weak family `S : ℕ → Set ℕ` with `SharesFactorWith (M₀ n)` retains non-negligible
`modGen`-mass. -/
theorem not_modulusFactoringHard_of_sharedFactor {modGen : ℕ → PMF ℕ} {M₀ : ℕ → ℕ}
    (hM : ComputableInPolyTime M₀ encUnary encNat) (S : ℕ → Set ℕ)
    (hS : ∀ n, ∀ N ∈ S n, SharesFactorWith (M₀ n) N)
    (hnonneg : ¬ Negligible fun n => ((modGen n).toOuterMeasure (S n)).toNNReal) :
    ¬ ModulusFactoringHard modGen :=
  not_modulusFactoringHard_of_pure_ge (knownCompanionGcdAdversary M₀)
    (isPPTOn_knownCompanionGcdAdversary hM) S
    (fun n => succProbability_modulusFactoringGame_knownCompanionGcd_ge_toOuterMeasure
      modGen M₀ n (S n) (hS n))
    hnonneg

/-- Structural close-factor predicate ([BonehShoup2023], Section 16.4.2.1): `N = p * q` with
`1 < p, q` (not necessarily prime), `Even (p + q)`, and `|p - q| < 2 * (p * q) ^ (1 / 4)`. -/
@[expose] def HasCloseFactors (N : ℕ) : Prop :=
  ∃ p q : ℕ, 1 < p ∧ 1 < q ∧ Even (p + q) ∧
    |(p : ℝ) - q| < 2 * ((p : ℝ) * q) ^ (1 / 4 : ℝ) ∧ N = p * q

/-- Pure polynomial-time close-factor adversary applying `fermatFactor` to `N`. -/
@[expose] def fermatFactorAdversary : ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun _ N => pure (fermatFactor N)

/-- `fermatFactorAdversary` is uniform strict `IsPPTOn`. -/
theorem isPPTOn_fermatFactorAdversary :
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      fun input => fermatFactorAdversary input.1 input.2 :=
  (computableInPolyTime_fermatFactor.comp (by fun_prop)).isPPTOn

-- Checked input-reading non-vacuity witness for `WithinModulusFactoringControl`:
-- `fermatFactorAdversary` runs within a single fixed polynomially bounded `ControlProfile`
-- across all security parameters `n`.
private example :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinModulusFactoringControl n B fermatFactorAdversary :=
  exists_withinControlProfile_of_isPPTOn isPPTOn_fermatFactorAdversary

private theorem fermatFactor_ok {N : ℕ} (h : HasCloseFactors N) :
    1 < (fermatFactor N).1 ∧ 1 < (fermatFactor N).2 ∧
      (fermatFactor N).1 * (fermatFactor N).2 = N := by
  obtain ⟨p, q, hp, hq, hpq, hclose, hN⟩ := h
  rcases le_total q p with hqp | hpq'
  · rw [hN, fermatFactor_mul_eq hqp hpq hclose]
    exact ⟨hp, hq, rfl⟩
  · rw [hN, mul_comm]
    rw [abs_sub_comm, mul_comm (p : ℝ)] at hclose
    rw [fermatFactor_mul_eq hpq' (add_comm p q ▸ hpq) hclose]
    exact ⟨hq, hp, rfl⟩

/-- When moduli in `S` satisfy `HasCloseFactors`, `fermatFactorAdversary` wins
`modulusFactoringGame modGen` with probability at least `(modGen n).toOuterMeasure S`. -/
theorem succProbability_modulusFactoringGame_fermatFactor_ge_toOuterMeasure
    (modGen : ℕ → PMF ℕ) (n : ℕ) (S : Set ℕ) (hS : ∀ N ∈ S, HasCloseFactors N) :
    ((modGen n).toOuterMeasure S).toNNReal ≤
      Game.succProbability (modulusFactoringGame modGen fermatFactorAdversary n) :=
  succProbability_modulusFactoringGame_pure_ge_toOuterMeasure modGen (fun _ N => fermatFactor N) n S
    fun N hN => fermatFactor_ok (hS N hN)

/-- Close-factor refutation of asymptotic `ModulusFactoringHard modGen` whenever a weak family
`S : ℕ → Set ℕ` satisfying `HasCloseFactors` retains non-negligible `modGen`-mass. -/
theorem not_modulusFactoringHard_of_closeFactors {modGen : ℕ → PMF ℕ} (S : ℕ → Set ℕ)
    (hS : ∀ n, ∀ N ∈ S n, HasCloseFactors N)
    (hnonneg : ¬ Negligible fun n => ((modGen n).toOuterMeasure (S n)).toNNReal) :
    ¬ ModulusFactoringHard modGen :=
  not_modulusFactoringHard_of_pure_ge fermatFactorAdversary isPPTOn_fermatFactorAdversary S
    (fun n => succProbability_modulusFactoringGame_fermatFactor_ge_toOuterMeasure
      modGen n (S n) (hS n))
    hnonneg

end WeakModuliAttacks

/-! ### Linear-relation Fermat factoring attacks -/

section LinearRelationAttacks

/-- Structural linear-relation closeness predicate: `N = p * q` with `1 < p, q`,
`Nat.Coprime (2 * a) q`, `Nat.Coprime (2 * b) p`, and
`|a * p - b * q| < (4 * a * b * p * q) ^ (1 / 4)`. -/
@[expose] def HasLinearCloseFactors (a b N : ℕ) : Prop :=
  ∃ p q : ℕ, 1 < p ∧ 1 < q ∧ Nat.Coprime (2 * a) q ∧ Nat.Coprime (2 * b) p ∧
    |(a : ℝ) * p - b * q| < (4 * (a : ℝ) * b * p * q) ^ (1 / 4 : ℝ) ∧ N = p * q

/-- Pure polynomial-time factoring adversary applying `fermatFactorLinear a b` to `N`. -/
@[expose] def fermatFactorLinearAdversary (a b : ℕ) : ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun _ N => pure (fermatFactorLinear a b N)

/-- `fermatFactorLinearAdversary a b` is uniform strict `IsPPTOn`. -/
theorem isPPTOn_fermatFactorLinearAdversary (a b : ℕ) :
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      fun input => fermatFactorLinearAdversary a b input.1 input.2 :=
  (computableInPolyTime_fermatFactorLinear (by fun_prop) (by fun_prop) (by fun_prop)).isPPTOn

private theorem fermatFactorLinear_ok {a b N : ℕ} (h : HasLinearCloseFactors a b N) :
    1 < (fermatFactorLinear a b N).1 ∧ 1 < (fermatFactorLinear a b N).2 ∧
      (fermatFactorLinear a b N).1 * (fermatFactorLinear a b N).2 = N := by
  obtain ⟨p, q, hp, hq, hcop_a, hcop_b, hclose, hN⟩ := h
  rw [hN, fermatFactorLinear_mul_eq hcop_a hcop_b hclose]
  split_ifs
  · exact ⟨hp, hq, rfl⟩
  · exact ⟨hq, hp, mul_comm q p⟩

/-- Under `HasLinearCloseFactors a b` on `S`, `fermatFactorLinearAdversary a b` succeeds with
probability at least `(modGen n).toOuterMeasure S`. -/
theorem succProbability_modulusFactoringGame_fermatFactorLinear_ge_toOuterMeasure
    (modGen : ℕ → PMF ℕ) (a b n : ℕ) (S : Set ℕ)
    (hS : ∀ N ∈ S, HasLinearCloseFactors a b N) :
    ((modGen n).toOuterMeasure S).toNNReal ≤
      Game.succProbability (modulusFactoringGame modGen (fermatFactorLinearAdversary a b) n) :=
  succProbability_modulusFactoringGame_pure_ge_toOuterMeasure modGen
    (fun _ N => fermatFactorLinear a b N) n S fun N hN => fermatFactorLinear_ok (hS N hN)

/-- Linear-relation Fermat refutation of asymptotic `ModulusFactoringHard modGen` whenever a weak
family `S : ℕ → Set ℕ` satisfying `HasLinearCloseFactors a b` retains non-negligible
`modGen`-mass. -/
theorem not_modulusFactoringHard_of_linearRelation {modGen : ℕ → PMF ℕ} (a b : ℕ)
    (S : ℕ → Set ℕ) (hS : ∀ n, ∀ N ∈ S n, HasLinearCloseFactors a b N)
    (hnonneg : ¬ Negligible fun n => ((modGen n).toOuterMeasure (S n)).toNNReal) :
    ¬ ModulusFactoringHard modGen :=
  not_modulusFactoringHard_of_pure_ge (fermatFactorLinearAdversary a b)
    (isPPTOn_fermatFactorLinearAdversary a b) S
    (fun n => succProbability_modulusFactoringGame_fermatFactorLinear_ge_toOuterMeasure
      modGen a b n (S n) (hS n))
    hnonneg

end LinearRelationAttacks

/-! ### Pollard's rho and Floyd cycle-detection attacks -/

section PollardRhoAttacks

/-- Floyd mod-`p` cycle-detection hypothesis for `rhoFactorLoop N (step N) B (start N) (start N)`:
`N ≠ 0`, `p ∣ N` (`1 < p`), `step N` is congruence-compatible modulo `p`, `step N` hits a
modulo-`p` collision at `i < j ≤ B`, and no step `1 ≤ t ≤ j` collapses modulo `N` when
`F^[t] x₀ ≡ F^[2 * t] x₀ [MOD p]`. -/
@[expose] def HasFloydCycleWitness
    (step : ∀ N : ℕ, ZMod N → ZMod N) (start : ∀ N : ℕ, ZMod N)
    (B N : ℕ) : Prop :=
  N ≠ 0 ∧ ∃ p i j : ℕ, p ∣ N ∧ 1 < p ∧ i < j ∧ j ≤ B ∧
    (∀ u v : ZMod N,
      u.val ≡ v.val [MOD p] → (step N u).val ≡ (step N v).val [MOD p]) ∧
    ((step N)^[i] (start N)).val ≡ ((step N)^[j] (start N)).val [MOD p] ∧
    (∀ t, 1 ≤ t → t ≤ j →
      ((step N)^[t] (start N)).val ≡ ((step N)^[2 * t] (start N)).val [MOD p] →
        (step N)^[t] (start N) ≠ (step N)^[2 * t] (start N))

/-- Pure `B n`-step Pollard's rho helper on `ZMod N`: returns `(d, N / d)` when
`rhoFactorLoop N (step N) (B n) (start N) (start N)` yields `some d`, and `(1, N)` otherwise.
Evaluates computable `rhoFactorLoop` as a `ProbComp` adversary with no Turing-machine runtime
certificate (`#5285`). -/
@[expose] def rhoFactorPure (step : ∀ N : ℕ, ZMod N → ZMod N)
    (start : ∀ N : ℕ, ZMod N) (B : ℕ → ℕ) (n N : ℕ) : ℕ × ℕ :=
  match rhoFactorLoop N (step N) (B n) (start N) (start N) with
  | some d => (d, N / d)
  | none => (1, N)

/-- `rhoFactorLoop`-based factoring adversary for `modulusFactoringGame` (pure `ProbComp` wrapper;
carries no Turing-machine runtime certificate per `#5285`). -/
@[expose] def rhoFactorAdversary (step : ∀ N : ℕ, ZMod N → ZMod N)
    (start : ∀ N : ℕ, ZMod N) (B : ℕ → ℕ) : ℕ → ℕ → ProbComp (ℕ × ℕ) :=
  fun n N => pure (rhoFactorPure step start B n N)

private theorem rhoFactorPure_ok {step : ∀ N : ℕ, ZMod N → ZMod N}
    {start : ∀ N : ℕ, ZMod N} {B : ℕ → ℕ} {n N d : ℕ}
    (h : rhoFactorLoop N (step N) (B n) (start N) (start N) = some d) :
    1 < (rhoFactorPure step start B n N).1 ∧ 1 < (rhoFactorPure step start B n N).2 ∧
      (rhoFactorPure step start B n N).1 * (rhoFactorPure step start B n N).2 = N := by
  simpa [rhoFactorPure, h] using (isNontrivialFactor_of_rhoFactorLoop_eq_some h).factorization

private theorem floydWitness_rhoFactorPure_ok
    {step : ∀ N : ℕ, ZMod N → ZMod N} {start : ∀ N : ℕ, ZMod N}
    {B : ℕ → ℕ} {n N : ℕ} (h : HasFloydCycleWitness step start (B n) N) :
    1 < (rhoFactorPure step start B n N).1 ∧ 1 < (rhoFactorPure step start B n N).2 ∧
      (rhoFactorPure step start B n N).1 * (rhoFactorPure step start B n N).2 = N := by
  obtain ⟨hne, p, i, j, hpN, hp1, hij, hjB, hF, hcoll, hneq⟩ := h
  have : NeZero N := ⟨hne⟩
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp
    (floyd_rhoFactorLoop_isSome hpN hp1 hF hij hjB hcoll hneq)
  exact rhoFactorPure_ok hd

/-- When moduli in `S` satisfy `HasFloydCycleWitness step start (B n)`, `rhoFactorAdversary` wins
`modulusFactoringGame modGen` with probability at least `(modGen n).toOuterMeasure S`. -/
theorem succProbability_modulusFactoringGame_rho_ge_toOuterMeasure
    (modGen : ℕ → PMF ℕ) (step : ∀ N : ℕ, ZMod N → ZMod N)
    (start : ∀ N : ℕ, ZMod N) (B : ℕ → ℕ) (n : ℕ) (S : Set ℕ)
    (hS : ∀ N ∈ S, HasFloydCycleWitness step start (B n) N) :
    ((modGen n).toOuterMeasure S).toNNReal ≤
      Game.succProbability (modulusFactoringGame modGen (rhoFactorAdversary step start B) n) :=
  succProbability_modulusFactoringGame_pure_ge_toOuterMeasure modGen
    (rhoFactorPure step start B) n S fun N hN => floydWitness_rhoFactorPure_ok (hS N hN)

/-- Textbook polynomial walk `x ↦ x ^ 2 + 1` works directly in `rhoFactorPure` on `N = 15`. -/
private example :
    rhoFactorPure (fun _ x => x ^ 2 + 1) (fun _ => 2) (fun _ => 1) 0 15 = (3, 5) := rfl

end PollardRhoAttacks

end Cslib.Crypto
