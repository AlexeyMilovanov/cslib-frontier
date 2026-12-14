/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security.Reduction
public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStageSecurity
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Conditional intermediate reduction steps, `< 1` regimes, and separations for Dodis–Yampolskiy VRF

Packages the word-level Dodis–Yampolskiy VRF security reductions from
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security.Reduction` and
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStageSecurity` into conditional
`Game.IndistinguishableWithin` intermediate reduction steps parameterized by reduction
`ControlProfile`s, eliminates the expected inverse group order term by reusing
`PairingGroupFamily.qDbdhiIdentityTest` from
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.QDBDHI`, proves explicit `< 1`
regime conditions, recovers asymptotic `P.QDBDHI` from `WithinQDBDHIControl`, and exhibits
concrete `0`-query VRF-level and `q`-DBDHI-level sharpness witnesses and refutations.

As in `DodisYampolskiyVRF.Security` and `DodisYampolskiyVRF.TwoStageSecurity`, these bounds apply
to our original randomized-base (`δ • g₀` in `pk.baseWord`) word-level VRF reduced to our novel
asymmetric zero-inclusive `PairingGroupFamily.QDBDHI` assumption (arbitrary `setup`), rather than
verbatim [DodisYampolskiy2005].

## Cost models and `#5285` scope

* **Finite-control `q`-DBDHI (`PairingGroupFamily.WithinQDBDHIControl`):** Fixes work-tape count
  `tapes`, finite-control state cardinality `states`, and encoded-input-length step schedule
  `profile` via `ControlTime.WithinControlProfile P.encQDBDHIInput encBool`, avoiding `#5285`
  per-parameter lookup-table cheating (`qdbdhi_of_controlWithin`).
* **Identity-test elimination (`PairingGroupFamily.qDbdhiIdentityTest`):** Reuses the public
  uniform strict-PPT distinguisher testing whether `(leftOne, targetChallenge) = (0, 0)` with
  exact advantage `(q - 1) / q ^ 2` on a prime-order group `q` (`= 1 / 4` at `q = 2`) and a fixed
  `ControlProfile` witness `b₀`. Hence `(∑' d, setup n d * (order d)⁻¹).toNNReal ≤ 2 * εQ n b₀`
  for any concrete `WithinQDBDHIControl` bound `εQ`, expressing the concrete VRF error surfaces
  purely in `(n, B n, εQ, εId)`.
* **Conditional intermediate reduction steps (`WithinVRFControl`, `WithinWordSelectiveControl`,
  `WithinWordAdaptiveControl`, `#4088`, `#5285`):** These are NOT standalone concrete VRF security
  theorems and leave the unconditional `#4088`/`#5285` objective open. Each predicate is a
  type-(iv) caller-supplied hypothesis directly assuming `WithinQDBDHIControl` on the proof's
  constructed `q`-DBDHI reduction (`dyVrfToQDBDHIDistinguisher`, `dyWordSelectiveToQDBDHI`,
  `dyWordAdaptiveToQDBDHI`) rather than deriving a finite-control reduction bound from an explicit
  adversary runtime and query budget.
* **Concrete `0`-query VRF sharpness witnesses (`dyVrfZeroOutputDistinguisher`,
  `dyWordSelectiveZeroOutputDistinguisher`, `dyWordAdaptiveZeroOutputDistinguisher`):** Because
  `dyWordKeyGen` always selects a nonzero base exponent `δ ∈ {1, ..., q - 1}` mod `q`, every real
  VRF challenge output `y*` lies in `GT \ {0}`, whereas ideal challenges hit `0` with probability
  `q⁻¹`. Testing `y* = 0` achieves `0` acceptance in the real experiment and advantage at least
  `(q - 1) / q ^ 2 - 2⁻ⁿ` against the ideal game with `0` oracle queries, while witnessing
  non-vacuity of `WithinVRFControl`, `WithinWordSelectiveControl`, and `WithinWordAdaptiveControl`.

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.WithinQDBDHIControl`: finite-control `ControlProfile`
  admissibility predicate for `QDBDHIDistinguisher`.
* `Cslib.Crypto.DodisYampolskiyVRF.WithinVRFControl`,
  `Cslib.Crypto.DodisYampolskiyVRF.WithinWordSelectiveControl`,
  `Cslib.Crypto.DodisYampolskiyVRF.WithinWordAdaptiveControl`:
  type-(iv) finite-control predicates on the constructed `q`-DBDHI reductions for adaptive
  pre-challenge, selective, and two-stage adaptive word-level VRF adversaries.
* `Cslib.Crypto.DodisYampolskiyVRF.dyVrfConcreteError`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordSelectiveConcreteError`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordAdaptiveConcreteError`: `invOrd`-free concrete error
  surfaces in `(B n, n, εQ, εId)`.
* `Cslib.Crypto.DodisYampolskiyVRF.dyVrfZeroOutputDistinguisher`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordSelectiveZeroOutputDistinguisher`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordAdaptiveZeroOutputDistinguisher`: `0`-query uniform
  strict-PPT VRF distinguishers testing whether the challenge equals `P.GT.encode d 0`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.qdbdhi_of_controlWithin`: asymptotic `P.QDBDHI` recovery from
  `WithinQDBDHIControl`.
* `Cslib.Crypto.PairingGroupFamily.exists_withinQDBDHIControl_qDbdhiIdentityTest`,
  `Cslib.Crypto.PairingGroupFamily.advantage_qDbdhi_qDbdhiIdentityTest_pure`,
  `Cslib.Crypto.PairingGroupFamily.not_qdbdhi_indistinguishableWithin_of_identityTest`,
  `Cslib.Crypto.PairingGroupFamily.expected_inv_order_le_two_mul_epsilon_of_controlWithin`:
  finite-control realization, exact `(q - 1) / q ^ 2` sharpness, refutation, and inverse-order
  bound for `qDbdhiIdentityTest`.
* `Cslib.Crypto.DodisYampolskiyVRF.dyVrf_indistinguishableWithin_of_reduction_le`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordSelective_indistinguishableWithin_of_reduction_le`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordAdaptive_indistinguishableWithin_of_reduction_le`:
  conditional intermediate `Game.IndistinguishableWithin` reduction steps under type-(iv)
  `WithinQDBDHIControl` assumptions (`#4088`, `#5285`).
* `Cslib.Crypto.DodisYampolskiyVRF.dyVrfConcreteError_lt_one`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordSelectiveConcreteError_lt_one`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyWordAdaptiveConcreteError_lt_one`: explicit `< 1` regime
  lemmas.
* `Cslib.Crypto.DodisYampolskiyVRF.isPPT_dyVrfZeroOutputDistinguisher`,
  `Cslib.Crypto.DodisYampolskiyVRF.exists_withinVRFControl_dyVrfZeroOutputDistinguisher`,
  `Cslib.Crypto.DodisYampolskiyVRF.advantage_dyVrfZeroOutputDistinguisher_ge`,
  `Cslib.Crypto.DodisYampolskiyVRF.not_dyVrf_indistinguishableWithin_of_zeroOutput`,
  `Cslib.Crypto.DodisYampolskiyVRF.isPPT_dyWordSelectiveZeroOutputDistinguisher`,
  `Cslib.Crypto.DodisYampolskiyVRF.exists_withinWordSelectiveControl_dyWordSelectiveZeroOutput`,
  `Cslib.Crypto.DodisYampolskiyVRF.advantage_dyWordSelectiveZeroOutputDistinguisher_ge`,
  `Cslib.Crypto.DodisYampolskiyVRF.not_dyWordSelective_indistinguishableWithin_of_zeroOutput`,
  `Cslib.Crypto.DodisYampolskiyVRF.isPPT_dyWordAdaptiveZeroOutputDistinguisher`,
  `Cslib.Crypto.DodisYampolskiyVRF.exists_withinWordAdaptiveControl_dyWordAdaptiveZeroOutput`,
  `Cslib.Crypto.DodisYampolskiyVRF.advantage_dyWordAdaptiveZeroOutputDistinguisher_ge`,
  `Cslib.Crypto.DodisYampolskiyVRF.not_dyWordAdaptive_indistinguishableWithin_of_zeroOutput`:
  PPT/non-vacuity witnesses and concrete `(q - 1) / q ^ 2 - 2⁻ⁿ` `0`-query VRF advantage lower
  bounds and refutations.

## References

* [Y. Dodis, A. Yampolskiy, *A Verifiable Random Function with Short Proofs and
  Keys*][DodisYampolskiy2005], PKC 2005, pp. 416–431.
-/

public section

open Cslib.Probability Cslib.Probability.ControlTime Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Finite-control `q`-DBDHI security and identity-test refutation -/

namespace Cslib.Crypto.PairingGroupFamily

section QDBDHIControl

/-- Finite-control `ControlProfile` admissibility predicate for `QDBDHIDistinguisher` over
`P.encQDBDHIInput`: one uniform halting fair-coin machine with `≤ b.tapes` work tapes and
`Nat.card State ≤ b.states` states halts within `b.profile |x|` steps on every `QDBDHIInput`. -/
abbrev WithinQDBDHIControl (P : PairingGroupFamily) (_n : ℕ) (b : ControlProfile)
    (D : P.QDBDHIDistinguisher) : Prop :=
  ControlTime.WithinControlProfile P.encQDBDHIInput encBool _n b fun x =>
    D x.secParam x.groupParameters x.powers₀ x.leftOne x.targetChallenge

/-- Recover asymptotic `P.QDBDHI degree setup` from concrete `WithinQDBDHIControl` bounds whose
error surface `εQ n b` is negligible for every polynomially bounded `ControlProfile` `b`. -/
theorem qdbdhi_of_controlWithin {P : PairingGroupFamily} {degree : ℕ → ℕ}
    {setup : ℕ → PMF P.G₀.Desc} {εQ : ℕ → ControlProfile → ℝ≥0}
    (hQ : Game.IndistinguishableWithin (P.qDbdhiRealGame degree setup)
      (P.qDbdhiRandomGame degree setup) P.WithinQDBDHIControl εQ)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εQ n b) :
    P.QDBDHI degree setup :=
  Game.IndistinguishableWithin.indistinguishable
    (fun bs => ∃ b : ControlProfile, bs = (fun _ => b) ∧ PolynomiallyBounded b.profile) hQ
    (fun _ hD =>
      let ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
      ⟨fun _ => b, ⟨b, rfl, hb⟩, Filter.Eventually.of_forall hw⟩)
    (fun _ ⟨b, hbEq, hb⟩ => hbEq ▸ hneg b hb)

/-- `qDbdhiIdentityTest P` admits a single fixed finite-control `ControlProfile` `b₀` with
polynomially bounded step schedule across all security parameters `n`. -/
theorem exists_withinQDBDHIControl_qDbdhiIdentityTest (P : PairingGroupFamily) :
    ∃ b₀ : ControlProfile, PolynomiallyBounded b₀.profile ∧
      ∀ n, P.WithinQDBDHIControl n b₀ (qDbdhiIdentityTest P) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_qDbdhiIdentityTest P)

/-- On a fixed group description `d` of prime order `q = P.G₀.order d`, `qDbdhiIdentityTest`
achieves exact `q`-DBDHI distinguishing advantage `(q - 1) / q ^ 2` (`= 1 / 4` when `q = 2`). -/
theorem advantage_qDbdhi_qDbdhiIdentityTest_pure (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (d : P.G₀.Desc) (n : ℕ) :
    Game.advantage (P.qDbdhiRealGame degree (fun _ => PMF.pure d) (qDbdhiIdentityTest P) n)
        (P.qDbdhiRandomGame degree (fun _ => PMF.pure d) (qDbdhiIdentityTest P) n) =
      ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 := by
  have hrealTrue :
      (P.qDbdhiRealGame degree (fun _ => PMF.pure d) (qDbdhiIdentityTest P) n true).toNNReal =
        (P.G₀.order d : ℝ≥0)⁻¹ := by
    simp only [qDbdhiRealGame, PMF.monad_bind_eq_bind, PMF.pure_bind]
    rw [qDbdhiReal_identity_apply]
    ennreal_to_nnreal
  have hrandTrue :
      (P.qDbdhiRandomGame degree (fun _ => PMF.pure d) (qDbdhiIdentityTest P) n true).toNNReal =
        (P.G₀.order d : ℝ≥0)⁻¹ * (P.G₀.order d : ℝ≥0)⁻¹ := by
    simp only [qDbdhiRandomGame, PMF.monad_bind_eq_bind, PMF.pure_bind]
    rw [qDbdhiRandom_identity_apply]
    ennreal_to_nnreal
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.succProbability, Game.succProbability,
    hrealTrue, hrandTrue]
  have hq : 1 ≤ P.G₀.order d := (P.G₀.prime_order d).one_le
  have hq0 : (P.G₀.order d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
  simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
    Nat.cast_sub hq, Nat.cast_one]
  have hle : ((P.G₀.order d : ℝ)⁻¹ * (P.G₀.order d : ℝ)⁻¹) ≤ (P.G₀.order d : ℝ)⁻¹ :=
    mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hq))
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  field_simp [hq0]

/-- Any concrete `WithinQDBDHIControl` bound `εQ` on `q`-DBDHI with fixed group `d` must satisfy
`((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 ≤ εQ n b₀` at the identity-test
profile `b₀`; strictly smaller bounds are refuted. -/
theorem not_qdbdhi_indistinguishableWithin_of_identityTest (P : PairingGroupFamily)
    (degree : ℕ → ℕ) (d : P.G₀.Desc) {εQ : ℕ → ControlProfile → ℝ≥0}
    {n : ℕ} {b₀ : ControlProfile} (hb₀ : P.WithinQDBDHIControl n b₀ (qDbdhiIdentityTest P))
    (hlt : εQ n b₀ < ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2) :
    ¬ Game.IndistinguishableWithin (P.qDbdhiRealGame degree fun _ => PMF.pure d)
        (P.qDbdhiRandomGame degree fun _ => PMF.pure d) P.WithinQDBDHIControl εQ :=
  Game.IndistinguishableWithin.not_of_lt n b₀ (qDbdhiIdentityTest P) hb₀ (by
    rwa [advantage_qDbdhi_qDbdhiIdentityTest_pure])

/-- Eliminating `(∑' d, setup n d * (P.G₀.order d)⁻¹).toNNReal` directly from any concrete
`WithinQDBDHIControl` bound `εQ` evaluated at a fixed profile `b₀` realizing
`qDbdhiIdentityTest P`. -/
theorem expected_inv_order_le_two_mul_epsilon_of_controlWithin {P : PairingGroupFamily}
    {degree : ℕ → ℕ} {setup : ℕ → PMF P.G₀.Desc} {εQ : ℕ → ControlProfile → ℝ≥0}
    (hQ : Game.IndistinguishableWithin (P.qDbdhiRealGame degree setup)
      (P.qDbdhiRandomGame degree setup) P.WithinQDBDHIControl εQ)
    {n : ℕ} {b₀ : ControlProfile} (hb₀ : P.WithinQDBDHIControl n b₀ (qDbdhiIdentityTest P)) :
    (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal ≤ 2 * εQ n b₀ :=
  (expected_inv_order_le_two_mul_advantage_qdbdhi P degree setup n).trans
    (mul_le_mul_of_nonneg_left (hQ n b₀ (qDbdhiIdentityTest P) hb₀) zero_le)

end QDBDHIControl

end Cslib.Crypto.PairingGroupFamily

/-! ### Concrete VRF error surfaces, conditional transfers, `< 1` regimes, and separations -/

namespace Cslib.Crypto.DodisYampolskiyVRF

open PairingGroupFamily

section ConcreteBounds

/-- Concrete reduction-side finite-control admissibility predicate for `VRFAdversary P` at
`(n, b)` (`#4088`, `#5285`). This is a type-(iv) intermediate hypothesis directly constraining the
constructed `q`-DBDHI reduction `dyVrfToQDBDHIDistinguisher P B A` under `WithinQDBDHIControl`,
rather than bounding `A` alone. -/
@[expose] def WithinVRFControl (P : PairingGroupFamily) (B : ℕ → ℕ) (n : ℕ)
    (b : ControlProfile) (A : VRFAdversary P) : Prop :=
  P.WithinQDBDHIControl n b (dyVrfToQDBDHIDistinguisher P B A)

/-- Concrete reduction-side finite-control admissibility predicate for `SelectiveWordVRFAdversary P`
at `(n, b)` (`#4088`, `#5285`). This is a type-(iv) intermediate hypothesis directly constraining
`dyWordSelectiveToQDBDHI P B xStar A` under `WithinQDBDHIControl`, rather than bounding `A`
alone. -/
@[expose] def WithinWordSelectiveControl (P : PairingGroupFamily) (B xStar : ℕ → ℕ) (n : ℕ)
    (b : ControlProfile) (A : SelectiveWordVRFAdversary P) : Prop :=
  P.WithinQDBDHIControl n b (dyWordSelectiveToQDBDHI P B xStar A)

/-- Concrete reduction-side finite-control admissibility predicate for `TwoStageWordVRFAdversary P`
at `(n, b)` (`#4088`, `#5285`). This is a type-(iv) intermediate hypothesis directly constraining
`dyWordAdaptiveToQDBDHI P B A` under `WithinQDBDHIControl`, rather than bounding `A` alone. -/
@[expose] def WithinWordAdaptiveControl (P : PairingGroupFamily) (B : ℕ → ℕ) (n : ℕ)
    (b : ControlProfile) (A : TwoStageWordVRFAdversary P) : Prop :=
  P.WithinQDBDHIControl n b (dyWordAdaptiveToQDBDHI P B A)

/-- Pure `invOrd`-free concrete error bound for adaptive pre-challenge Dodis–Yampolskiy VRF
pseudorandomness: combines `4 / 2^n + 8 * B n * εId` with `dyadicSize (B n - 1) * (2 / 2^n +
4 * εId + εQ)`. -/
@[expose] noncomputable def dyVrfConcreteError (B : ℕ → ℕ) (n : ℕ) (εQ εId : ℝ≥0) : ℝ≥0 :=
  4 / 2 ^ n + 8 * (B n : ℝ≥0) * εId +
    (dyadicSize (B n - 1) : ℝ≥0) * (2 / 2 ^ n + 4 * εId + εQ)

/-- Pure `invOrd`-free concrete error bound for selective word-level Dodis–Yampolskiy VRF
pseudorandomness: `εQ + 6 / 2^n + 2 * (4 * B n + 2) * εId`. -/
@[expose] noncomputable def dyWordSelectiveConcreteError (B : ℕ → ℕ) (n : ℕ)
    (εQ εId : ℝ≥0) : ℝ≥0 :=
  εQ + 6 / 2 ^ n + 2 * (4 * (B n : ℝ≥0) + 2) * εId

/-- Pure `invOrd`-free concrete error bound for full two-stage adaptive word-level Dodis–Yampolskiy
VRF pseudorandomness. -/
@[expose] noncomputable def dyWordAdaptiveConcreteError (B : ℕ → ℕ) (n : ℕ)
    (εQ εId : ℝ≥0) : ℝ≥0 :=
  4 / 2 ^ n + 2 * (2 * (B n : ℝ≥0) + 2) * εId +
    (B n : ℝ≥0) * (2 / 2 ^ n + 4 * (B n : ℝ≥0) * εId) +
    (dyadicSize (B n - 1) : ℝ≥0) * εQ

/-- Conditional intermediate concrete reduction step for adaptive pre-challenge Dodis–Yampolskiy
VRF pseudorandomness (`#4088`, `#5285`). This is NOT a standalone concrete VRF security theorem
and leaves the unconditional `#4088`/`#5285` objective open: `WithinVRFControl` assumes
`WithinQDBDHIControl` directly on the constructed reduction `dyVrfToQDBDHIDistinguisher P B A`.
Applies to the randomized-base (`δ • g₀` in `pk.baseWord`) word-level VRF under our novel
asymmetric zero-inclusive `QDBDHI` assumption (arbitrary `setup`), rather than verbatim
[DodisYampolskiy2005]. -/
theorem dyVrf_indistinguishableWithin_of_reduction_le {P : PairingGroupFamily}
    {B degree : ℕ → ℕ} {setup : ℕ → PMF P.G₀.Desc} {εQ : ℕ → ControlProfile → ℝ≥0}
    (hdeg : ∀ n, B n ≤ degree n)
    (hQ : Game.IndistinguishableWithin (P.qDbdhiRealGame degree setup)
      (P.qDbdhiRandomGame degree setup) P.WithinQDBDHIControl εQ)
    {b₀ : ControlProfile} (hb₀ : ∀ n, P.WithinQDBDHIControl n b₀ (qDbdhiIdentityTest P)) :
    Game.IndistinguishableWithin (dyVrfRealGame P B setup) (dyVrfIdealGame P B setup)
      (WithinVRFControl P B) (fun n b => dyVrfConcreteError B n (εQ n b) (εQ n b₀)) := by
  intro n b A hA
  have hbase := dyVrf_advantage_le P setup A n (hdeg n)
  have hinv := expected_inv_order_le_two_mul_epsilon_of_controlWithin hQ (hb₀ n)
  have hred := hQ n b (dyVrfToQDBDHIDistinguisher P B A) hA
  refine hbase.trans ?_
  dsimp only [dyVrfConcreteError]
  rw [show 8 * (B n : ℝ≥0) * εQ n b₀ = 4 * (B n : ℝ≥0) * (2 * εQ n b₀) by ring,
    show 4 * εQ n b₀ = 2 * (2 * εQ n b₀) by ring]
  gcongr

/-- Conditional intermediate concrete reduction step for selective word-level Dodis–Yampolskiy VRF
pseudorandomness (`#4088`, `#5285`). This is NOT a standalone concrete VRF security theorem and
leaves the unconditional `#4088`/`#5285` objective open: `WithinWordSelectiveControl` assumes
`WithinQDBDHIControl` directly on `dyWordSelectiveToQDBDHI P B xStar A`. Applies to the
randomized-base (`δ • g₀` in `pk.baseWord`) word-level VRF under our novel asymmetric
zero-inclusive `QDBDHI` assumption (arbitrary `setup`), rather than verbatim
[DodisYampolskiy2005]. -/
theorem dyWordSelective_indistinguishableWithin_of_reduction_le {P : PairingGroupFamily}
    {B xStar degree : ℕ → ℕ} {setup : ℕ → PMF P.G₀.Desc} {εQ : ℕ → ControlProfile → ℝ≥0}
    (hdeg : ∀ n, B n ≤ degree n + 1)
    (hQ : Game.IndistinguishableWithin (P.qDbdhiRealGame degree setup)
      (P.qDbdhiRandomGame degree setup) P.WithinQDBDHIControl εQ)
    {b₀ : ControlProfile} (hb₀ : ∀ n, P.WithinQDBDHIControl n b₀ (qDbdhiIdentityTest P)) :
    Game.IndistinguishableWithin
      (dyWordSelectiveGame P B xStar false setup)
      (dyWordSelectiveGame P B xStar true setup)
      (WithinWordSelectiveControl P B xStar)
      (fun n b => dyWordSelectiveConcreteError B n (εQ n b) (εQ n b₀)) := by
  intro n b A hA
  have hbase := @dyWordSelective_advantage_le P B xStar degree setup A n (hdeg n)
  have hinv := expected_inv_order_le_two_mul_epsilon_of_controlWithin hQ (hb₀ n)
  have hred := hQ n b (dyWordSelectiveToQDBDHI P B xStar A) hA
  refine hbase.trans ?_
  dsimp only [dyWordSelectiveConcreteError]
  rw [show 2 * (4 * (B n : ℝ≥0) + 2) * εQ n b₀ = (4 * (B n : ℝ≥0) + 2) * (2 * εQ n b₀) by ring]
  gcongr

/-- Conditional intermediate concrete reduction step for full two-stage adaptive word-level
Dodis–Yampolskiy VRF pseudorandomness (`#4088`, `#5285`). This is NOT a standalone concrete VRF
security theorem and leaves the unconditional `#4088`/`#5285` objective open:
`WithinWordAdaptiveControl` assumes `WithinQDBDHIControl` directly on
`dyWordAdaptiveToQDBDHI P B A`. Applies to the randomized-base (`δ • g₀` in `pk.baseWord`)
word-level VRF under our novel asymmetric zero-inclusive `QDBDHI` assumption (arbitrary `setup`),
rather than verbatim [DodisYampolskiy2005]. -/
theorem dyWordAdaptive_indistinguishableWithin_of_reduction_le {P : PairingGroupFamily}
    {B degree : ℕ → ℕ} {setup : ℕ → PMF P.G₀.Desc} {εQ : ℕ → ControlProfile → ℝ≥0}
    (hdeg : ∀ n, B n ≤ degree n + 1)
    (hQ : Game.IndistinguishableWithin (P.qDbdhiRealGame degree setup)
      (P.qDbdhiRandomGame degree setup) P.WithinQDBDHIControl εQ)
    {b₀ : ControlProfile} (hb₀ : ∀ n, P.WithinQDBDHIControl n b₀ (qDbdhiIdentityTest P)) :
    Game.IndistinguishableWithin
      (dyWordAdaptiveGame P B false setup)
      (dyWordAdaptiveGame P B true setup)
      (WithinWordAdaptiveControl P B)
      (fun n b => dyWordAdaptiveConcreteError B n (εQ n b) (εQ n b₀)) := by
  intro n b A hA
  have hbase := dyWordAdaptive_advantage_le P setup A n (hdeg n)
  have hinv := expected_inv_order_le_two_mul_epsilon_of_controlWithin hQ (hb₀ n)
  have hred := hQ n b (dyWordAdaptiveToQDBDHI P B A) hA
  refine hbase.trans ?_
  dsimp only [dyWordAdaptiveConcreteError]
  rw [show 2 * (2 * (B n : ℝ≥0) + 2) * εQ n b₀ = (2 * (B n : ℝ≥0) + 2) * (2 * εQ n b₀) by ring,
    show 4 * (B n : ℝ≥0) * εQ n b₀ = 2 * (B n : ℝ≥0) * (2 * εQ n b₀) by ring]
  gcongr

end ConcreteBounds

/-! ### Explicit `< 1` regime thresholds -/

section NonTrivialRegime

/-- Explicit non-trivial `< 1` regime condition for `dyVrfConcreteError`. -/
theorem dyVrfConcreteError_lt_one (B : ℕ → ℕ) (n : ℕ) (εQ εId : ℝ≥0)
    (hPow : 4 * (4 + 2 * dyadicSize (B n - 1)) ≤ 2 ^ n)
    (hId : (8 * (B n : ℝ≥0) + 4 * (dyadicSize (B n - 1) : ℝ≥0)) * εId < 1 / 4)
    (hQ : (dyadicSize (B n - 1) : ℝ≥0) * εQ < 1 / 2) :
    dyVrfConcreteError B n εQ εId < 1 := by
  rw [← NNReal.coe_lt_coe]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpowDiv : (4 + 2 * (dyadicSize (B n - 1) : ℝ)) / (2 : ℝ) ^ n ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h2n (by norm_num)]
    cast_linarith [hPow]
  have hIdR : (8 * (B n : ℝ) + 4 * (dyadicSize (B n - 1) : ℝ)) * (εId : ℝ) < 1 / 4 := by
    exact_mod_cast hId
  have hQR : (dyadicSize (B n - 1) : ℝ) * (εQ : ℝ) < 1 / 2 := by exact_mod_cast hQ
  have hsplit : (dyVrfConcreteError B n εQ εId : ℝ) =
      (4 + 2 * (dyadicSize (B n - 1) : ℝ)) / (2 : ℝ) ^ n +
        (8 * (B n : ℝ) + 4 * (dyadicSize (B n - 1) : ℝ)) * (εId : ℝ) +
        (dyadicSize (B n - 1) : ℝ) * (εQ : ℝ) := by
    simp only [dyVrfConcreteError, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    ring
  rw [hsplit]
  exact calc (4 + 2 * (dyadicSize (B n - 1) : ℝ)) / (2 : ℝ) ^ n +
      (8 * (B n : ℝ) + 4 * (dyadicSize (B n - 1) : ℝ)) * (εId : ℝ) +
      (dyadicSize (B n - 1) : ℝ) * (εQ : ℝ)
    _ < 1 / 4 + 1 / 4 + 1 / 2 := add_lt_add (add_lt_add_of_le_of_lt hpowDiv hIdR) hQR
    _ = 1 := by norm_num

/-- Explicit non-trivial `< 1` regime condition for `dyWordSelectiveConcreteError`. -/
theorem dyWordSelectiveConcreteError_lt_one (B : ℕ → ℕ) (n : ℕ) (εQ εId : ℝ≥0)
    (hPow : 24 ≤ 2 ^ n) (hId : 2 * (4 * (B n : ℝ≥0) + 2) * εId < 1 / 4) (hQ : εQ < 1 / 2) :
    dyWordSelectiveConcreteError B n εQ εId < 1 := by
  rw [← NNReal.coe_lt_coe]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpowDiv : (6 : ℝ) / (2 : ℝ) ^ n ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h2n (by norm_num)]
    cast_linarith [hPow]
  have hIdR : 2 * (4 * (B n : ℝ) + 2) * (εId : ℝ) < 1 / 4 := by exact_mod_cast hId
  have hQR : (εQ : ℝ) < 1 / 2 := by exact_mod_cast hQ
  have hsplit : (dyWordSelectiveConcreteError B n εQ εId : ℝ) =
      (6 : ℝ) / (2 : ℝ) ^ n + 2 * (4 * (B n : ℝ) + 2) * (εId : ℝ) + (εQ : ℝ) := by
    simp only [dyWordSelectiveConcreteError, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    ring
  rw [hsplit]
  exact calc (6 : ℝ) / (2 : ℝ) ^ n + 2 * (4 * (B n : ℝ) + 2) * (εId : ℝ) + (εQ : ℝ)
    _ < 1 / 4 + 1 / 4 + 1 / 2 := add_lt_add (add_lt_add_of_le_of_lt hpowDiv hIdR) hQR
    _ = 1 := by norm_num

/-- Explicit non-trivial `< 1` regime condition for `dyWordAdaptiveConcreteError`. -/
theorem dyWordAdaptiveConcreteError_lt_one (B : ℕ → ℕ) (n : ℕ) (εQ εId : ℝ≥0)
    (hPow : 4 * (4 + 2 * B n) ≤ 2 ^ n)
    (hId : (2 * (2 * (B n : ℝ≥0) + 2) + 4 * (B n : ℝ≥0) ^ 2) * εId < 1 / 4)
    (hQ : (dyadicSize (B n - 1) : ℝ≥0) * εQ < 1 / 2) :
    dyWordAdaptiveConcreteError B n εQ εId < 1 := by
  rw [← NNReal.coe_lt_coe]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpowDiv : (4 + 2 * (B n : ℝ)) / (2 : ℝ) ^ n ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h2n (by norm_num)]
    cast_linarith [hPow]
  have hIdR : (2 * (2 * (B n : ℝ) + 2) + 4 * (B n : ℝ) ^ 2) * (εId : ℝ) < 1 / 4 := by
    exact_mod_cast hId
  have hQR : (dyadicSize (B n - 1) : ℝ) * (εQ : ℝ) < 1 / 2 := by exact_mod_cast hQ
  have hsplit : (dyWordAdaptiveConcreteError B n εQ εId : ℝ) =
      (4 + 2 * (B n : ℝ)) / (2 : ℝ) ^ n +
        (2 * (2 * (B n : ℝ) + 2) + 4 * (B n : ℝ) ^ 2) * (εId : ℝ) +
        (dyadicSize (B n - 1) : ℝ) * (εQ : ℝ) := by
    simp only [dyWordAdaptiveConcreteError, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    ring
  rw [hsplit]
  exact calc (4 + 2 * (B n : ℝ)) / (2 : ℝ) ^ n +
      (2 * (2 * (B n : ℝ) + 2) + 4 * (B n : ℝ) ^ 2) * (εId : ℝ) +
      (dyadicSize (B n - 1) : ℝ) * (εQ : ℝ)
    _ < 1 / 4 + 1 / 4 + 1 / 2 := add_lt_add (add_lt_add_of_le_of_lt hpowDiv hIdR) hQR
    _ = 1 := by norm_num

end NonTrivialRegime

end Cslib.Crypto.DodisYampolskiyVRF

/-! ### Concrete `0`-query VRF-level sharpness and refutation witnesses -/

namespace Cslib.Crypto.DodisYampolskiyVRF

open PairingGroupFamily

section SharpnessAndRefutations

private lemma dyWordEvalWithProof_valueWord_ne_encode_zero (P : PairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) {kp : WordKeyPair}
    (hkp : kp ∈ (ProbComp.eval (dyWordKeyGen P n d)).support) {x : ℕ} {out : WordEvalOutput}
    (hout : dyWordEvalWithProof P d kp.sk kp.pk x = some out) :
    out.valueWord ≠ P.GT.encode d 0 := by
  let _ : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  unfold dyWordKeyGen at hkp
  supp_cases hkp with ⟨δRaw, hδRaw, _, _, rfl⟩
  have hδLt : δRaw < P.G₀.order d :=
    P.G₀.lt_order_of_mem_support_sampleExp hδRaw
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  set δ := if δRaw = 0 then 1 else δRaw
  have hδPos : 0 < δ := by
    dsimp only [δ]; split_ifs <;> omega
  have hδBnd : δ < P.G₀.order d := by
    dsimp only [δ]; split_ifs <;> omega
  have hδNe : (δ : ZMod (P.G₀.order d)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hδPos hδBnd
  have hg₀' : (δ : ZMod (P.G₀.order d)) • P.G₀.generator d ≠ 0 :=
    smul_ne_zero hδNe (P.G₀.generator_ne_zero d)
  have hbase : P.G₀.smul (d, δ, P.G₀.encode d (P.G₀.generator d)) =
      P.G₀.encode d ((δ : ZMod (P.G₀.order d)) • P.G₀.generator d) :=
    P.G₀.smul_encode d δ (P.G₀.generator d)
  rw [hbase, dyWordEvalWithProof_eq_evalWithProof] at hout
  simp only [Params.evalWithProof] at hout
  split_ifs at hout with hadd
  · cases hout
  · simp only [Option.map_some, Option.some.injEq] at hout
    subst hout
    simp only [Params.eval, ne_eq, (P.GT.encode_injective d).eq_iff]
    exact smul_ne_zero (inv_ne_zero hadd) (dyParams_target_ne_zero P d hg₀')

private noncomputable def idealZeroCheck (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (x : ℕ) : Game :=
  (ProbComp.eval (P.G₀.sampleExp n d)).bind fun s =>
    if (s + x) % P.G₀.order d = 0 then PMF.pure false
    else (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun β =>
      (P.GT.encode d (β • P.GT.generator d) == P.GT.encode d 0)

private lemma advantage_idealZeroCheck_ge (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (x : ℕ) :
    ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 - 1 / 2 ^ n ≤
      Game.advantage (PMF.pure false) (idealZeroCheck P n d x) := by
  let _ : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  let g : ZMod (P.G₀.order d) → Game := fun u =>
    if u = 0 then PMF.pure false
    else (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun β => decide (β = 0)
  let k : ZMod (P.G₀.order d) → Game := fun s => g (s + (x : ZMod (P.G₀.order d)))
  have hcast : idealZeroCheck P n d x = (ProbComp.eval (P.G₀.sampleExp n d)).bind fun s => k s := by
    refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun s => ?_)
    have hiff : (s + x) % P.G₀.order d = 0 ↔
        (s : ZMod (P.G₀.order d)) + (x : ZMod (P.G₀.order d)) = 0 := by
      rw [← Nat.cast_add, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    simp only [k, g, hiff, Bool.beq_eq_decide_eq, (P.GT.encode_injective d).eq_iff, smul_eq_zero,
      P.GT.generator_ne_zero, or_false]
  have htri :
      Game.advantage (PMF.pure false) ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind k) ≤
        Game.advantage (PMF.pure false) (idealZeroCheck P n d x) + 1 / 2 ^ n := by
    rw [hcast]
    exact (Game.advantage_triangle _ _ _).trans
      (add_le_add le_rfl (P.G₀.advantage_bind_sampleExp_le n d k))
  have hunif : ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind k) true =
      ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞) ^ 2 := by
    rw [show (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind k =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind g from
      Cslib.Probability.PMF.uniformOfFintype_bind_equiv
        (Equiv.addRight (x : ZMod (P.G₀.order d))) g, PMF.bind_apply, tsum_fintype]
    have hg0 : ∀ u : ZMod (P.G₀.order d), (PMF.uniformOfFintype (ZMod (P.G₀.order d))) u *
        g u true = if u = 0 then 0 else (P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
      intro u
      by_cases hu : u = 0
      · simp [g, hu]
      · simp only [g, hu, ↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card, PMF.map_apply]
        congr 1
        rw [tsum_eq_single (0 : ZMod (P.G₀.order d)) (fun β hβ => by simp [hβ])]
        simp
    simp_rw [hg0, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod (P.G₀.order d))),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, div_eq_mul_inv, sq,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]
  have hadvU : Game.advantage (PMF.pure false)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind k) =
      ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 := by
    rw [Game.advantage_pure_false_left, Game.succProbability, hunif]
    ennreal_to_nnreal
  rw [hadvU] at htri
  exact tsub_le_iff_right.mpr htri

private lemma eval_idealZeroCheck (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (x : ℕ) :
    (ProbComp.eval (dyWordKeyGen P n d)).bind (fun kp =>
      ProbComp.eval (match dyWordEvalWithProof P d kp.sk kp.pk x with
        | none => return false
        | some _ => do
          let β ← $ᵗ ZMod (P.G₀.order d)
          pure (P.GT.encode d (β • P.GT.generator d) == P.GT.encode d 0))) =
      idealZeroCheck P n d x := by
  simp only [idealZeroCheck, dyWordKeyGen, dyWordEvalWithProof, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  pmf_hoist (occ := 2) (ProbComp.eval (P.G₀.sampleExp n d))
  refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun s => ?_)
  split_ifs <;> simp [PMF.bind_const]

/-- `0`-query adaptive VRF distinguisher checking whether the challenge output `yStarWord` equals
the encoded target-group identity `P.GT.encode d 0`. -/
@[expose] def dyVrfZeroOutputDistinguisher (P : PairingGroupFamily) : VRFAdversary P where
  choose := fun _ d _ => pure ⟨0, P.GT.encode d 0⟩
  guess := fun _ yStarWord stateWord => pure (yStarWord == stateWord)

/-- `dyVrfZeroOutputDistinguisher` is uniform strict PPT. -/
theorem isPPT_dyVrfZeroOutputDistinguisher (P : PairingGroupFamily) :
    (dyVrfZeroOutputDistinguisher P).IsPPT := by
  have _ := PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_zero (C := P.GT)
    (encWordChooseInput_groupParameters_polyTime P
      (ComputableInPolyTime.id' (encIn := encWordChooseInput P)))
  refine ⟨?_, ?_⟩ <;> realize_ppt [dyVrfZeroOutputDistinguisher]

/-- Non-vacuity witness for `WithinVRFControl P B`: for every polynomially bounded `B`,
`dyVrfZeroOutputDistinguisher P` admits a single fixed reduction `ControlProfile` `b₀` with
polynomially bounded step schedule across all `n`. -/
theorem exists_withinVRFControl_dyVrfZeroOutputDistinguisher (P : PairingGroupFamily)
    {B : ℕ → ℕ} (hB : ComputableInPolyTime B encUnary encUnary) :
    ∃ b₀ : ControlProfile, PolynomiallyBounded b₀.profile ∧
      ∀ n, WithinVRFControl P B n b₀ (dyVrfZeroOutputDistinguisher P) :=
  exists_withinControlProfile_of_isPPTOn
    (dyVrfToQDBDHIDistinguisher_isPPT P hB (isPPT_dyVrfZeroOutputDistinguisher P))

private lemma eval_dyVrfZeroOutputDistinguisher_real (P : PairingGroupFamily) (B : ℕ → ℕ)
    (d : P.G₀.Desc) (n : ℕ) :
    dyVrfRealGame P B (fun _ => PMF.pure d) (dyVrfZeroOutputDistinguisher P) n =
      PMF.pure false := by
  simp only [dyVrfRealGame, Game.withSetup, dyVrfRealExperiment, dyVrfZeroOutputDistinguisher,
    ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun kp hkp => ?_).trans
    (PMF.bind_const _ _)
  by_cases hB : 0 < B n
  · cases hout : dyWordEvalWithProof P d kp.sk kp.pk 0 with
    | none => simp [hB]
    | some out =>
      have hne := dyWordEvalWithProof_valueWord_ne_encode_zero P n d hkp hout
      simp [hB, Bool.beq_eq_decide_eq, hne]
  · simp [hB]

/-- Concrete `0`-query adaptive VRF advantage lower bound for `dyVrfZeroOutputDistinguisher`:
whenever `1 ≤ B n`, its distinguishing advantage against `fun _ => PMF.pure d` is at least
`(q - 1) / q ^ 2 - 1 / 2 ^ n` for `q = P.G₀.order d`. -/
theorem advantage_dyVrfZeroOutputDistinguisher_ge (P : PairingGroupFamily) (B : ℕ → ℕ)
    (d : P.G₀.Desc) (n : ℕ) (hB : 1 ≤ B n) :
    ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 - 1 / 2 ^ n ≤
      Game.advantage
        (dyVrfRealGame P B (fun _ => PMF.pure d) (dyVrfZeroOutputDistinguisher P) n)
        (dyVrfIdealGame P B (fun _ => PMF.pure d) (dyVrfZeroOutputDistinguisher P) n) := by
  rw [eval_dyVrfZeroOutputDistinguisher_real]
  have hideal : dyVrfIdealGame P B (fun _ => PMF.pure d) (dyVrfZeroOutputDistinguisher P) n =
      idealZeroCheck P n d 0 := by
    have hBpos : 0 < B n := hB
    simp only [dyVrfIdealGame, Game.withSetup, dyVrfIdealExperiment,
      dyVrfZeroOutputDistinguisher, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hBpos, decide_true,
      Bool.not_true, List.not_mem_nil, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact eval_idealZeroCheck P n d 0
  rw [hideal]
  exact advantage_idealZeroCheck_ge P n d 0

/-- Concrete refutation over arbitrary `Within` for adaptive pre-challenge Dodis–Yampolskiy VRF
whenever `Within n r (dyVrfZeroOutputDistinguisher P)` and
`ε n r < (q - 1) / q ^ 2 - 1 / 2 ^ n`. -/
theorem not_dyVrf_indistinguishableWithin_of_zeroOutput (P : PairingGroupFamily)
    (B : ℕ → ℕ) (d : P.G₀.Desc) {Resource : Type*}
    {Within : ℕ → Resource → VRFAdversary P → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hB : 1 ≤ B n)
    (hW : Within n r (dyVrfZeroOutputDistinguisher P))
    (hlt : ε n r < ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 - 1 / 2 ^ n) :
    ¬ Game.IndistinguishableWithin (dyVrfRealGame P B fun _ => PMF.pure d)
        (dyVrfIdealGame P B fun _ => PMF.pure d) Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (dyVrfZeroOutputDistinguisher P) hW
    (lt_of_lt_of_le hlt (advantage_dyVrfZeroOutputDistinguisher_ge P B d n hB))

/-- `0`-query selective word VRF distinguisher checking whether `yStarWord = P.GT.encode d 0`. -/
@[expose] def dyWordSelectiveZeroOutputDistinguisher (P : PairingGroupFamily) :
    SelectiveWordVRFAdversary P :=
  fun _ d _ yStarWord => pure (yStarWord == P.GT.encode d 0)

/-- `dyWordSelectiveZeroOutputDistinguisher` is uniform strict oracle-PPT. -/
theorem isPPT_dyWordSelectiveZeroOutputDistinguisher (P : PairingGroupFamily) :
    (dyWordSelectiveZeroOutputDistinguisher P).IsPPT := by
  have _ := PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_zero (C := P.GT)
    (encWordSelectiveInput_groupParameters_polyTime P
      (ComputableInPolyTime.id' (encIn := encWordSelectiveInput P)))
  unfold SelectiveWordVRFAdversary.IsPPT dyWordSelectiveZeroOutputDistinguisher
  realize_ppt

/-- Non-vacuity witness for `WithinWordSelectiveControl P B xStar`: for every polynomially bounded
`B` and `xStar`, `dyWordSelectiveZeroOutputDistinguisher P` admits a single fixed reduction
`ControlProfile` `b₀` with polynomially bounded step schedule across all `n`. -/
theorem exists_withinWordSelectiveControl_dyWordSelectiveZeroOutput (P : PairingGroupFamily)
    {B xStar : ℕ → ℕ} (hB : ComputableInPolyTime B encUnary encUnary)
    (hxStar : ComputableInPolyTime xStar encUnary encNat) :
    ∃ b₀ : ControlProfile, PolynomiallyBounded b₀.profile ∧
      ∀ n, WithinWordSelectiveControl P B xStar n b₀
        (dyWordSelectiveZeroOutputDistinguisher P) :=
  exists_withinControlProfile_of_isPPTOn
    (isPPT_dyWordSelectiveToQDBDHI P hB hxStar
      (isPPT_dyWordSelectiveZeroOutputDistinguisher P))

/-- Concrete `0`-query selective VRF advantage lower bound for
`dyWordSelectiveZeroOutputDistinguisher` whenever `xStar n < B n`. -/
theorem advantage_dyWordSelectiveZeroOutputDistinguisher_ge (P : PairingGroupFamily)
    (B xStar : ℕ → ℕ) (d : P.G₀.Desc) (n : ℕ) (hx : xStar n < B n) :
    ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 - 1 / 2 ^ n ≤
      Game.advantage
        (dyWordSelectiveGame P B xStar false (fun _ => PMF.pure d)
          (dyWordSelectiveZeroOutputDistinguisher P) n)
        (dyWordSelectiveGame P B xStar true (fun _ => PMF.pure d)
          (dyWordSelectiveZeroOutputDistinguisher P) n) := by
  have hreal : dyWordSelectiveGame P B xStar false (fun _ => PMF.pure d)
      (dyWordSelectiveZeroOutputDistinguisher P) n = PMF.pure false := by
    simp only [dyWordSelectiveGame, Game.withSetup, dyWordSelectiveExperiment, hx, decide_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, ProbComp.eval_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun kp hkp => ?_).trans
      (PMF.bind_const _ _)
    cases hout : dyWordEvalWithProof P d kp.sk kp.pk (xStar n) with
    | none => exact ProbComp.eval_pure false
    | some out =>
      have hne := dyWordEvalWithProof_valueWord_ne_encode_zero P n d hkp hout
      simp [dyWordSelectiveZeroOutputDistinguisher, Bool.beq_eq_decide_eq, hne]
  have hideal : dyWordSelectiveGame P B xStar true (fun _ => PMF.pure d)
      (dyWordSelectiveZeroOutputDistinguisher P) n = idealZeroCheck P n d (xStar n) := by
    simp only [dyWordSelectiveGame, Game.withSetup, dyWordSelectiveExperiment, hx,
      decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, ProbComp.eval_bind,
      dyWordSelectiveZeroOutputDistinguisher, ProbOracleComp.runState_pure, StateT.run_pure,
      pure_bind, List.not_mem_nil, not_false_eq_true, Bool.and_true]
    exact eval_idealZeroCheck P n d (xStar n)
  rw [hreal, hideal]
  exact advantage_idealZeroCheck_ge P n d (xStar n)

/-- Concrete refutation over arbitrary `Within` for selective word-level Dodis–Yampolskiy VRF
whenever `xStar n < B n` and `ε n r < (q - 1) / q ^ 2 - 1 / 2 ^ n`. -/
theorem not_dyWordSelective_indistinguishableWithin_of_zeroOutput
    (P : PairingGroupFamily) (B xStar : ℕ → ℕ) (d : P.G₀.Desc) {Resource : Type*}
    {Within : ℕ → Resource → SelectiveWordVRFAdversary P → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hx : xStar n < B n)
    (hW : Within n r (dyWordSelectiveZeroOutputDistinguisher P))
    (hlt : ε n r < ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 - 1 / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
        (dyWordSelectiveGame P B xStar false fun _ => PMF.pure d)
        (dyWordSelectiveGame P B xStar true fun _ => PMF.pure d) Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (dyWordSelectiveZeroOutputDistinguisher P) hW
    (lt_of_lt_of_le hlt (advantage_dyWordSelectiveZeroOutputDistinguisher_ge P B xStar d n hx))

/-- `0`-query full two-stage adaptive word VRF distinguisher checking whether `yStarWord =
P.GT.encode d 0`. -/
@[expose] def dyWordAdaptiveZeroOutputDistinguisher (P : PairingGroupFamily) :
    TwoStageWordVRFAdversary P where
  phase1 := fun _ d _ => pure ⟨0, P.GT.encode d 0⟩
  phase2 := fun _ yStarWord stateWord => pure (yStarWord == stateWord)

/-- `dyWordAdaptiveZeroOutputDistinguisher` is uniform strict oracle-PPT. -/
theorem isPPT_dyWordAdaptiveZeroOutputDistinguisher (P : PairingGroupFamily) :
    (dyWordAdaptiveZeroOutputDistinguisher P).IsPPT := by
  have _ := PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_zero (C := P.GT)
    (encWordChooseInput_groupParameters_polyTime P
      (ComputableInPolyTime.id' (encIn := encWordChooseInput P)))
  refine ⟨?_, ?_⟩ <;> realize_ppt [dyWordAdaptiveZeroOutputDistinguisher]

/-- Non-vacuity witness for `WithinWordAdaptiveControl P B`: for every polynomially bounded `B`,
`dyWordAdaptiveZeroOutputDistinguisher P` admits a single fixed reduction `ControlProfile` `b₀`
with polynomially bounded step schedule across all `n`. -/
theorem exists_withinWordAdaptiveControl_dyWordAdaptiveZeroOutput (P : PairingGroupFamily)
    {B : ℕ → ℕ} (hB : ComputableInPolyTime B encUnary encUnary) :
    ∃ b₀ : ControlProfile, PolynomiallyBounded b₀.profile ∧
      ∀ n, WithinWordAdaptiveControl P B n b₀ (dyWordAdaptiveZeroOutputDistinguisher P) :=
  exists_withinControlProfile_of_isPPTOn
    (isPPT_dyWordAdaptiveToQDBDHI P hB (isPPT_dyWordAdaptiveZeroOutputDistinguisher P))

/-- Concrete `0`-query full two-stage adaptive VRF advantage lower bound for
`dyWordAdaptiveZeroOutputDistinguisher` whenever `1 ≤ B n`. -/
theorem advantage_dyWordAdaptiveZeroOutputDistinguisher_ge (P : PairingGroupFamily) (B : ℕ → ℕ)
    (d : P.G₀.Desc) (n : ℕ) (hB : 1 ≤ B n) :
    ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 - 1 / 2 ^ n ≤
      Game.advantage
        (dyWordAdaptiveGame P B false (fun _ => PMF.pure d)
          (dyWordAdaptiveZeroOutputDistinguisher P) n)
        (dyWordAdaptiveGame P B true (fun _ => PMF.pure d)
          (dyWordAdaptiveZeroOutputDistinguisher P) n) := by
  have hBpos : 0 < B n := hB
  have hreal : dyWordAdaptiveGame P B false (fun _ => PMF.pure d)
      (dyWordAdaptiveZeroOutputDistinguisher P) n = PMF.pure false := by
    simp only [dyWordAdaptiveGame, Game.withSetup, dyWordAdaptiveExperiment,
      dyWordAdaptiveZeroOutputDistinguisher, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hBpos, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun kp hkp => ?_).trans
      (PMF.bind_const _ _)
    cases hout : dyWordEvalWithProof P d kp.sk kp.pk 0 with
    | none => exact ProbComp.eval_pure false
    | some out =>
      have hne := dyWordEvalWithProof_valueWord_ne_encode_zero P n d hkp hout
      simp [Bool.beq_eq_decide_eq, hne]
  have hideal : dyWordAdaptiveGame P B true (fun _ => PMF.pure d)
      (dyWordAdaptiveZeroOutputDistinguisher P) n = idealZeroCheck P n d 0 := by
    simp only [dyWordAdaptiveGame, Game.withSetup, dyWordAdaptiveExperiment,
      dyWordAdaptiveZeroOutputDistinguisher, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_bind, PMF.pure_bind, hBpos, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, pure_bind, List.not_mem_nil, not_false_eq_true, Bool.and_true]
    exact eval_idealZeroCheck P n d 0
  rw [hreal, hideal]
  exact advantage_idealZeroCheck_ge P n d 0

/-- Concrete refutation over arbitrary `Within` for full two-stage adaptive word-level
Dodis–Yampolskiy VRF whenever `1 ≤ B n` and `ε n r < (q - 1) / q ^ 2 - 1 / 2 ^ n`. -/
theorem not_dyWordAdaptive_indistinguishableWithin_of_zeroOutput
    (P : PairingGroupFamily) (B : ℕ → ℕ) (d : P.G₀.Desc) {Resource : Type*}
    {Within : ℕ → Resource → TwoStageWordVRFAdversary P → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hB : 1 ≤ B n)
    (hW : Within n r (dyWordAdaptiveZeroOutputDistinguisher P))
    (hlt : ε n r < ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 - 1 / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
        (dyWordAdaptiveGame P B false fun _ => PMF.pure d)
        (dyWordAdaptiveGame P B true fun _ => PMF.pure d) Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (dyWordAdaptiveZeroOutputDistinguisher P) hW
    (lt_of_lt_of_le hlt (advantage_dyWordAdaptiveZeroOutputDistinguisher_ge P B d n hB))

end SharpnessAndRefutations

end Cslib.Crypto.DodisYampolskiyVRF

end
