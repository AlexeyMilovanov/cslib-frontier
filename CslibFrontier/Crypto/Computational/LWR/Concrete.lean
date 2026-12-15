/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.GGM.Concrete
public import CslibFrontier.Crypto.Computational.LWE.Module.Concrete
public import CslibFrontier.Crypto.Computational.LWR.PRF
public import CslibFrontier.Crypto.Computational.LWR.Reduction
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Security Bounds, Finite-Control Transfers, and Sharpness for LWR

Packages the secret-agnostic Module-LWE → Module-LWR reduction
(`CslibFrontier/Crypto/Computational/LWR/Reduction.lean`) and the LWR-based PRF constructions
(`CslibFrontier/Crypto/Computational/LWR/PRF.lean`) into concrete resource-indexed security bounds,
explicit finite-control transfers (`#5285`, `#11120`) via
`Probability.ControlTime.prepareControlProfile` and `WithinModuleLWEControl`
(`LWE/Module/Concrete`), and concrete break and sharpness witnesses:

* **Concrete rounding slack (`ModuleLWR.roundingSlack`):** captures the concrete border and
  non-divisibility uniformity slack for `Cslib.Crypto.ModuleLWR.advantage_le_moduleLWE`
  ([BanerjeePeikertRosen2012], Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13).
* **Finite-control concrete LWE → LWR transfer and asymptotic recovery (`WithinModuleLWEControl`,
  `ModuleLWR.WithinControl`):** tracks fixed work-tape counts, control-state cardinalities, and
  halting step schedules via `ControlTime.WithinControlProfile` (`#5285`, `#11120`) and
  `ControlTime.exists_withinControlProfile_prepare` for both `ModuleLWR.roundedDistinguisher` and
  the parameter-only `ModuleLWR.borderDistinguisher`, yielding
  `decisionModuleLWRWith_controlWithin_of_moduleLWEWith` without table-lookup collapse and
  recovering `DecisionModuleLWRWith` via `decisionModuleLWRWith_of_controlWithin` and
  `decisionModuleLWRWith_of_moduleLWEWith_controlWithin`.
* **Concrete `(q, ε)` LWR-ROM-PRF and GGM-PRF bounds:**
  - For the random-oracle word PRF `lwrRomWordRealGame` / `lwrRomWordIdealGame` (unregistered
    intermediate steps after `[BonehLewiMontgomeryRaghunathan2013]` whose primary PDF was not
    inspected locally): finite `(q, ε)` LWE → LWR → ROM-PRF advantage bound
    (`lwrRomWordPRF_advantage_le_moduleLWE`).
  - For the fixed-matrix binary-secret LWR generator `lwrPRG` and GGM adaptive PRF
    `GGM.eval (lwrPRG m q wp A)` ([BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7;
    [GGM1986], Sections 3.2–3.3, Theorem 3): finite-control `WithinDistinguisherControl` packing
    transfer (`lwrPRG_controlWithin_of_fixedMatrixControlWithin` via
    `ControlTime.prepareControlProfile`), finite `(q, ε)` single-challenge identity
    (`lwrGGM_advantage_eq`), and `κ * q` double-hybrid bound (`lwrGGM_advantage_le_doubleHybrid`).
* **Concrete break and sharpness witnesses:** generalized finite-control LWR distinguisher
  `ModuleLWR.firstCoordZeroDistinguisher` achieving `1 - 1 / p κ` when `d κ = 0 ∨ q κ = 1` and
  `1 / 18` at `q = 3, p = 2`; `1`-query oracle-PPT break `lwrRomFirstZeroDistinguisher` achieving
  `1 - 1 / p κ`; and finite-control `WithinDistinguisherControl` break `firstZeroPRGDistinguisher`
  achieving `1 - 1 / 2 ^ wp κ` against `A = 0` (`FixedMatrixBinaryLWR`).

## Main definitions

* `Cslib.Crypto.ModuleLWR.roundingSlack`, `Cslib.Crypto.ModuleLWR.WithinControl`,
  `Cslib.Crypto.ModuleLWR.borderDistinguisher`: concrete rounding slack and finite-control LWR
  distinguisher resource predicate.
* `Cslib.Crypto.lwrGGMDistinguisher`, `Cslib.Crypto.lwrGGMSpliceDistinguisher`: GGM single-challenge
  and double-hybrid reductions over `FixedMatrixBinaryLWR`.
* `Cslib.Crypto.ModuleLWR.firstCoordZeroDistinguisher`,
  `Cslib.Crypto.lwrRomFirstZeroDistinguisher`, `Cslib.Crypto.firstZeroPRGDistinguisher`: concrete
  sharpness and break adversaries for Module-LWR, LWR-ROM-PRF, and `FixedMatrixBinaryLWR`.

## Main results

* `Cslib.Crypto.decisionModuleLWRWith_controlWithin_of_moduleLWEWith`,
  `Cslib.Crypto.decisionModuleLWRWith_of_controlWithin`,
  `Cslib.Crypto.decisionModuleLWRWith_of_moduleLWEWith_controlWithin`: finite-control
  `ModuleLWE → ModuleLWR` transfer and asymptotic recovery.
* `Cslib.Crypto.lwrRomWordPRF_advantage_le_moduleLWE`,
  `Cslib.Crypto.lwrPRG_controlWithin_of_fixedMatrixControlWithin`,
  `Cslib.Crypto.lwrGGM_advantage_eq`, `Cslib.Crypto.lwrGGM_advantage_le_doubleHybrid`: concrete
  LWR-ROM-PRF and LWR-GGM-PRF reductions.
* `Cslib.Crypto.ModuleLWR.not_controlWithin_of_zeroSample`,
  `Cslib.Crypto.ModuleLWR.not_decisionModuleLWRWith_of_zeroSample`,
  `Cslib.Crypto.ModuleLWR.not_moduleLWR_controlWithin_q3_p2`,
  `Cslib.Crypto.ModuleLWR.not_decisionModuleLWR_q3_p2`,
  `Cslib.Crypto.not_lwrRomWordPRF_indistinguishableWithin_of_zeroSample`,
  `Cslib.Crypto.not_lwrRomWordPRF_of_zeroSample`,
  `Cslib.Crypto.not_fixedMatrixBinaryLWR_controlWithin_of_zeroMatrix`,
  `Cslib.Crypto.not_fixedMatrixBinaryLWR_of_zeroMatrix`: finite-control and asymptotic sharpness
  refutations.

## References

* [A. Banerjee, C. Peikert, A. Rosen, *Pseudorandom Functions and
  Lattices*][BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 (PDF p. 7), Section 3, Definition
  3.1, printed p. 11 (PDF p. 11), and Section 3.1, Theorem 3.2, printed pp. 12–13 (PDF pp. 12–13
  in the September 29, 2011 version).
* [D. Boneh, K. Lewi, H. Montgomery, A. Raghunathan, *Key Homomorphic PRFs and Their
  Applications*][BonehLewiMontgomeryRaghunathan2013] (bibliographic metadata verified only; internal
  theorem/page locators unverified).
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986],
  Sections 3.2–3.3, Theorem 3.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.11 (Definition 3.4, p. 82) and Attack Game 4.2 / Definition 4.2 (pp. 132–133).
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped _root_.Matrix NNReal ENNReal Cslib.Probability.PMF

/-! ### 1. Concrete Module-LWE → Module-LWR Statistical Slack -/

namespace ModuleLWR

/-- Concrete statistical rounding-border and modulus-switching uniformity slack for a single
`m × d` degree-`n` Module-LWE (`q`, `B`-bounded noise) to Module-LWR (`p`) reduction instance
([BanerjeePeikertRosen2012], Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13). -/
@[expose] noncomputable def roundingSlack (m n q p B : ℕ) : ℝ≥0 :=
  ((m * n : ℕ) : ℝ≥0) * ((2 * B * p : ℕ) : ℝ≥0) / q +
    ((m * n : ℕ) : ℝ≥0) * (if p ∣ q then 0 else (p : ℝ≥0) / q)

end ModuleLWR

private theorem modulusSwitch_q3_p2_eq {x : ℤ} {r : ZMod 2}
    (hr : ZMod.modulusSwitchResidue 3 2 x = r.val) :
    ZMod.modulusSwitch 2 (x : ZMod 3) = r :=
  ZMod.val_injective 2 ((ZMod.modulusSwitchResidue_eq_val (q := 3) (p := 2)
    (by decide) (by decide) x).symm.trans hr)

private theorem modulusSwitch_q3_p2 :
    ZMod.modulusSwitch 2 (0 : ZMod 3) = 0 ∧
      ZMod.modulusSwitch 2 (1 : ZMod 3) = 1 ∧ ZMod.modulusSwitch 2 (2 : ZMod 3) = 1 :=
  ⟨modulusSwitch_q3_p2_eq (x := 0) (r := 0) (by norm_num [ZMod.modulusSwitchResidue]),
   modulusSwitch_q3_p2_eq (x := 1) (r := 1) (by norm_num [ZMod.modulusSwitchResidue]; decide),
   modulusSwitch_q3_p2_eq (x := 2) (r := 1) (by norm_num [ZMod.modulusSwitchResidue]; decide)⟩

/-! ### 2. Finite-Control Concrete Module-LWE → Module-LWR Transfers & Recovery -/

section FiniteControl

/-- A decision Module-LWR distinguisher runs within finite-control profile `B` (`B.tapes`,
`B.states`, `B.profile`) on encoded inputs `ModuleLWR.encInput m d n q p`. -/
abbrev ModuleLWR.WithinControl (m d n q p : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (κ : ℕ) (B : ControlProfile) (D : ModuleLWR.Distinguisher m d n q p) : Prop :=
  WithinControlProfile (ModuleLWR.encInput m d n q p) encBool κ B fun x =>
    D x.secParam x.matrix x.target

namespace ModuleLWR

/-- **Explicit finite-control certificate for `borderDistinguisher`**: whenever `q, p, B` are
binary polynomial-time computable, there exists a single fixed finite-control profile `bBorder`
with polynomially bounded step schedule realizing `borderDistinguisher` across all `κ`. -/
theorem exists_withinControl_borderDistinguisher {m d n q p B : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat) :
    ∃ bBorder : ControlProfile, PolynomiallyBounded bBorder.profile ∧
      ∀ κ, WithinModuleLWEControl m d n q κ bBorder fun κ => borderDistinguisher (p κ) (B κ) :=
  exists_withinControlProfile_of_isPPTOn
    (isPPT_borderDistinguisher (m := m) (d := d) (n := n) hq hp hB)

end ModuleLWR

/-- **Finite-control concrete Module-LWE → Module-LWR transfer** ([BanerjeePeikertRosen2012],
Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13): finite-control concrete Module-LWE
indistinguishability `hLWE` against `WithinModuleLWEControl` yields concrete Module-LWR
indistinguishability against `ModuleLWR.WithinControl` with explicit fixed reduction profile
overheads `(kGlue, sGlue, c, dGlue)` (`ControlTime.prepareControlProfile`) and a fixed border
profile `bBorder`. -/
theorem decisionModuleLWRWith_controlWithin_of_moduleLWEWith {m d n q p B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    {εLWE : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher m d n q) κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ)) (WithinModuleLWEControl m d n q) εLWE)
    (hpq : ∀ κ, p κ ≤ q κ)
    (hbound : ∀ κ, ∀ e ∈ (error κ).support, ModuleSIS.inInfNormBound (B κ) e)
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat) :
    ∃ (bBorder : ControlProfile) (kGlue sGlue c dGlue : ℕ),
      PolynomiallyBounded bBorder.profile ∧ 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun (D : ModuleLWR.Distinguisher m d n q p) κ =>
          ModuleLWR.realGame (p κ) (secret κ) (D κ))
        (fun D κ => ModuleLWR.randomGame (p κ) (D κ))
        (ModuleLWR.WithinControl m d n q p)
        fun κ prof =>
          εLWE κ (prepareControlProfile kGlue sGlue c dGlue prof) + εLWE κ bBorder +
            ModuleLWR.roundingSlack (m κ) (n κ) (q κ) (p κ) (B κ) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hround⟩ :=
    exists_withinControlProfile_prepare
      (ModuleLWR.computableInPolyTime_roundInput (m := m) (d := d) (n := n) hq hp)
  obtain ⟨bBorder, hbBorder, hbd⟩ :=
    ModuleLWR.exists_withinControl_borderDistinguisher (m := m) (d := d) (n := n) hq hp hB
  refine ⟨bBorder, kGlue, sGlue, c, dGlue, hbBorder, hc, hd, fun κ prof D hD => ?_⟩
  dsimp only
  have h1 : ModuleLWE.advantage (secret κ) (error κ)
      (ModuleLWR.roundedDistinguisher (p κ) (D κ)) ≤
      εLWE κ (prepareControlProfile kGlue sGlue c dGlue prof) :=
    hLWE κ (prepareControlProfile kGlue sGlue c dGlue prof)
      (fun κ' => ModuleLWR.roundedDistinguisher (p κ') (D κ')) (hround κ prof _ hD)
  have h2 : ModuleLWE.advantage (secret κ) (error κ) (ModuleLWR.borderDistinguisher (p κ) (B κ)) ≤
      εLWE κ bBorder :=
    hLWE κ bBorder (fun κ' => ModuleLWR.borderDistinguisher (p κ') (B κ')) (hbd κ)
  exact (ModuleLWR.advantage_le_moduleLWE (hpq κ) (secret κ) (error κ) (hbound κ) (D κ)).trans
    (by simpa only [ModuleLWR.roundingSlack, add_assoc] using add_le_add (add_le_add h1 h2) le_rfl)

/-- Recover uniform strict-PPT `DecisionModuleLWRWith` from negligible finite-control
`ModuleLWR.WithinControl` bounds (`#11120`). -/
theorem decisionModuleLWRWith_of_controlWithin {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun (D : ModuleLWR.Distinguisher m d n q p) κ => ModuleLWR.realGame (p κ) (secret κ) (D κ))
      (fun D κ => ModuleLWR.randomGame (p κ) (D κ)) (ModuleLWR.WithinControl m d n q p) ε)
    (hneg : ∀ prof : ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => ε κ prof) :
    DecisionModuleLWRWith m d n q p secret := by
  intro D hD
  obtain ⟨prof, hp, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg prof hp) fun κ => hconc κ prof D (hw κ)

private theorem negligible_roundingSlack_of_parts {m n q p B : ℕ → ℕ}
    (hborder : Negligible fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ)
    (hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) :
    Negligible fun κ => ModuleLWR.roundingSlack (m κ) (n κ) (q κ) (p κ) (B κ) := by
  simp only [div_eq_mul_inv, ← Nat.cast_mul] at hborder
  have hle : ∀ κ, ModuleLWR.roundingSlack (m κ) (n κ) (q κ) (p κ) (B κ) ≤
      2 * (((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ) +
        ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ) := fun κ =>
    le_of_eq (by simp only [ModuleLWR.roundingSlack]; push_cast; ring)
  negligible using hle

/-- Recover asymptotic `DecisionModuleLWRWith` end-to-end from finite-control concrete
`WithinModuleLWEControl` security whose error surface is negligible along polynomial step
profiles, plus negligible border and uniformity slacks. -/
theorem decisionModuleLWRWith_of_moduleLWEWith_controlWithin {m d n q p B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    {εLWE : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher m d n q) κ => ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ)) (WithinModuleLWEControl m d n q) εLWE)
    (hneg : ∀ prof : ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => εLWE κ prof)
    (hpq : ∀ κ, p κ ≤ q κ)
    (hbound : ∀ κ, ∀ e ∈ (error κ).support, ModuleSIS.inInfNormBound (B κ) e)
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat)
    (hborder : Negligible fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ)
    (hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) :
    DecisionModuleLWRWith m d n q p secret := by
  obtain ⟨bBorder, kGlue, sGlue, c, dGlue, hbBorder, -, -, hconc⟩ :=
    decisionModuleLWRWith_controlWithin_of_moduleLWEWith hLWE hpq hbound hq hp hB
  refine decisionModuleLWRWith_of_controlWithin hconc fun prof hprof => ?_
  have h1 := hneg (prepareControlProfile kGlue sGlue c dGlue prof)
    (polynomiallyBounded_prepareSteps hprof)
  have h2 := hneg _ hbBorder
  have h3 := negligible_roundingSlack_of_parts hborder hunif
  negligible

end FiniteControl

/-! ### 3. Concrete `(q, ε)` LWR-ROM-PRF & LWR-GGM-PRF Bounds -/

section ConcretePRF

/-! #### 3a. Random-Oracle LWR PRF (`lwrRomWordRealGame` vs `lwrRomWordIdealGame`) -/

/-- **Unregistered concrete `(q, ε)` LWE → LWR → ROM-PRF advantage bound** (after
`[BonehLewiMontgomeryRaghunathan2013]` whose primary PDF was not inspected locally, and
`[BanerjeePeikertRosen2012]`, Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13): any
adversary making at most `Q κ` oracle queries has ROM-PRF advantage bounded by the rounded and
border Module-LWE advantages on `Q κ` (`n = 1`) samples plus `roundingSlack (Q κ) 1 (q κ) (p κ)
(B κ)`. -/
theorem lwrRomWordPRF_advantage_le_moduleLWE (Q d q p inLen B : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) (κ : ℕ)
    (errorLaw : PMF (Fin (Q κ) → Fin 1 → ZMod (q κ)))
    (hpq : p κ ≤ q κ)
    (hB : ∀ e ∈ errorLaw.support, ModuleSIS.inInfNormBound (B κ) e)
    (A : LWRRomAdversary) (hQ : (A κ []).IsQueryBounded (Q κ)) :
    Game.advantage (lwrRomWordRealGame d q p inLen secretLaw A κ)
        (lwrRomWordIdealGame d q p inLen A κ) ≤
      ModuleLWE.advantage ((secretLaw κ).map fun s j _ => s j) errorLaw
          (ModuleLWR.roundedDistinguisher (p κ) (lwrRomWordDistinguisher Q d q p inLen A κ)) +
        ModuleLWE.advantage ((secretLaw κ).map fun s j _ => s j) errorLaw
          (ModuleLWR.borderDistinguisher (p κ) (B κ)) +
        ModuleLWR.roundingSlack (Q κ) 1 (q κ) (p κ) (B κ) :=
  (lwrRomWordPRF_advantage_le Q d q p inLen secretLaw A κ hQ).trans
    ((ModuleLWR.advantage_le_moduleLWE hpq _ errorLaw hB _).trans_eq
      (by simp [ModuleLWR.roundingSlack, add_assoc]))

/-! #### 3b. Fixed-Matrix Binary-Secret LWR PRG & GGM Adaptive PRF (`lwrPRG`) -/

private theorem eval_lwrPRG_sampleList_eq {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (κ : ℕ)
    (D : Distinguisher) :
    ProbComp.eval ((lwrPRG m q wp A <$> BitString.sampleList κ) >>= D κ) =
      distinguishingGame
        ((lwrPRGOutputDist m q wp A κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        fun w => D κ (lwrPackWord wp κ w) := by
  have hg : ProbComp.eval ((lwrPRG m q wp A <$> BitString.sampleList κ) >>= D κ) =
      distinguishingGame (generatorEnsemble (lwrPRG m q wp A) κ) (D κ) := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_bind,
      ProbComp.eval_map, BitString.eval_sampleList, generatorEnsemble]
  rw [hg, distinguishingGame_eq_bind, distinguishingGame_eq_bind, generatorEnsemble_lwrPRG,
    ← map_lwrPackWord_encodeVec wp κ]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]

private theorem eval_uniform_two_mul_eq {κ m wp : ℕ} (hmwp : m * wp = 2 * κ)
    (wpFun : ℕ → ℕ) (hwp : wpFun κ = wp) (D : List Bool → ProbComp Bool) :
    ProbComp.eval (BitString.sampleList (2 * κ) >>= D) =
      distinguishingGame
        ((PMF.uniformOfFintype (Fin m → ZMod (2 ^ wpFun κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        fun w => D (lwrPackWord wpFun κ w) := by
  subst hwp
  simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_bind,
    BitString.eval_sampleList, ← hmwp, ← map_lwrPackModPow2Vec_uniform m (wpFun κ),
    ← map_lwrPackWord_encodeVec wpFun κ, PMF.bind_map, Function.comp_def]

/-- **Finite-control concrete LWR-PRG bit-packing transfer**: concrete
`WithinDistinguisherControl` indistinguishability on `lwrPRGOutputDist m q wp A` (under
`encList encNat` encoding) transfers cleanly to `generatorEnsemble (lwrPRG m q wp A)` vs
`BitString.uniformList (2 * κ)` with explicit `ControlTime.prepareControlProfile` overheads
`(kGlue, sGlue, c, dGlue)`. -/
theorem lwrPRG_controlWithin_of_fixedMatrixControlWithin {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hwp : ComputableInPolyTime wp encUnary encUnary) (hmwp : ∀ κ, m κ * wp κ = 2 * κ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => distinguishingGame
        ((lwrPRGOutputDist m q wp A κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      (fun D κ => distinguishingGame
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.IndistinguishableWithin
        (fun D κ => distinguishingGame (generatorEnsemble (lwrPRG m q wp A) κ) (D κ))
        (fun D κ => distinguishingGame (BitString.uniformList (2 * κ)) (D κ))
        WithinDistinguisherControl
        fun κ B => ε κ (prepareControlProfile kGlue sGlue c dGlue B) := by
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => (x.1, lwrPackWord wp x.1 x.2))
      (encProd encUnary encBits) (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encBits).prod (computableInPolyTime_lwrPackWord hwp)
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ := exists_withinControlProfile_prepare hprep
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun κ B D hD => ?_⟩
  dsimp only
  have hreal : distinguishingGame (generatorEnsemble (lwrPRG m q wp A) κ) (D κ) =
      distinguishingGame
        ((lwrPRGOutputDist m q wp A κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        fun w => D κ (lwrPackWord wp κ w) := by
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, generatorEnsemble,
      ← BitString.eval_sampleList, ← ProbComp.eval_map, ← ProbComp.eval_bind]
    exact eval_lwrPRG_sampleList_eq A κ D
  have hideal : distinguishingGame (BitString.uniformList (2 * κ)) (D κ) =
      distinguishingGame
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        fun w => D κ (lwrPackWord wp κ w) := by
    rw [← BitString.eval_sampleList, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
      ← ProbComp.eval_bind]
    exact eval_uniform_two_mul_eq (hmwp κ) wp rfl (D κ)
  rw [hreal, hideal]
  exact hprg κ (prepareControlProfile kGlue sGlue c dGlue B)
    (fun n w => D n (lwrPackWord wp n w)) (hmap κ B _ hD)

/-- Single-challenge `GGM.reduction` wrapped around `lwrPackWord wp` so it acts directly on the
encoded vector space of `FixedMatrixBinaryLWR`. -/
@[expose] noncomputable def lwrGGMDistinguisher (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (adversary : OracleDistinguisher)
    (count : ℕ → ℕ) : Distinguisher :=
  fun κ word => GGM.reduction (lwrPRG m q wp A) adversary count κ (lwrPackWord wp κ word)

/-- `lwrGGMDistinguisher` is uniform strict PPT when `q, wp, A, count` are polynomial-time
computable and `adversary` is uniform strict oracle PPT. -/
theorem isPPT_lwrGGMDistinguisher {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary encLWRMatrix)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary) :
    IsPPT encBool (lwrGGMDistinguisher m q wp A adversary count) := by
  have hred : IsPPTOn (encProd encUnary encBits) encBool
      (fun p : ℕ × List Bool => GGM.reduction (lwrPRG m q wp A) adversary count p.1 p.2) :=
    (GGM.isPPT_reduction (computableInPolyTime_lwrPRG A hq hwp hA) hadversary hcount).on
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => (x.1, lwrPackWord wp x.1 x.2))
      (encProd encUnary encBits) (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encBits).prod (computableInPolyTime_lwrPackWord hwp)
  have hcomp : IsPPTOn (encProd encUnary encBits) encBool
      (fun x : ℕ × List Bool => (fun p : ℕ × List Bool =>
        GGM.reduction (lwrPRG m q wp A) adversary count p.1 p.2)
        (x.1, lwrPackWord wp x.1 x.2)) :=
    hred.preprocess hprep
  exact hcomp

/-- **Exact concrete `(q, ε)` LWR-GGM-PRF identity** ([GGM1986], Section 3.3, Theorem 3;
[BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 7): whenever `(adversary κ
[]).IsQueryBounded (count κ)` and `m κ * wp κ = 2 * κ`, the GGM-PRF advantage of `adversary` equals
`dyadicSize κ * dyadicSize (count κ)` times `lwrGGMDistinguisher`'s advantage on
`FixedMatrixBinaryLWR`'s encoded vectors. -/
theorem lwrGGM_advantage_eq {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (κ : ℕ)
    (hmwp : m κ * wp κ = 2 * κ) (adversary : OracleDistinguisher) (count : ℕ → ℕ)
    (hqueries : (adversary κ []).IsQueryBounded (count κ)) :
    Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval (lwrPRG m q wp A)) adversary κ))
        (ProbComp.eval (prfIdealGame id id adversary κ)) =
      dyadicSize κ * dyadicSize (count κ) *
        Game.advantage
          (distinguishingGame
            ((lwrPRGOutputDist m q wp A κ).map fun v =>
              encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMDistinguisher m q wp A adversary count κ))
          (distinguishingGame
            ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
              encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMDistinguisher m q wp A adversary count κ)) := by
  have hred := GGM.reduction_advantage (lwrPRG m q wp A) adversary count κ hqueries
  rw [eval_lwrPRG_sampleList_eq (wp := wp) A κ (GGM.reduction (lwrPRG m q wp A) adversary count),
    eval_uniform_two_mul_eq hmwp wp rfl
      (GGM.reduction (lwrPRG m q wp A) adversary count κ)] at hred
  exact hred

/-- Fixed-coordinate double-hybrid GGM distinguisher composed with `lwrPackWord wp`. -/
@[expose] noncomputable def lwrGGMSpliceDistinguisher (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (adversary : OracleDistinguisher)
    (depth split count : ℕ) : Distinguisher :=
  fun κ word => GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split count κ
    (lwrPackWord wp κ word)

/-- Each fixed-coordinate `lwrGGMSpliceDistinguisher` is uniform strict PPT for fixed `(depth,
split, count)`. -/
theorem isPPT_lwrGGMSpliceDistinguisher {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary encLWRMatrix)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    (depth split count : ℕ) :
    IsPPT encBool (lwrGGMSpliceDistinguisher m q wp A adversary depth split count) := by
  have hsp : IsPPTOn (encProd encUnary encBits) encBool
      (fun p : ℕ × List Bool =>
        GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split count p.1 p.2) :=
    (GGM.isPPT_spliceDistinguisher (computableInPolyTime_lwrPRG A hq hwp hA)
      hadversary depth split count).on
  have hprep : ComputableInPolyTime (fun x : ℕ × List Bool => (x.1, lwrPackWord wp x.1 x.2))
      (encProd encUnary encBits) (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encBits).prod (computableInPolyTime_lwrPackWord hwp)
  exact IsPPTOn.preprocess hsp hprep

/-- **Concrete `κ * q` double-hybrid GGM-PRF inequality**: bounds GGM-PRF advantage over `lwrPRG`
by the `(depth, split) ∈ [0, κ) × [0, q)` sum of `FixedMatrixBinaryLWR` advantages of
`lwrGGMSpliceDistinguisher` (without `dyadicSize` rounding). -/
theorem lwrGGM_advantage_le_doubleHybrid {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (κ : ℕ)
    (hmwp : m κ * wp κ = 2 * κ) (adversary : OracleDistinguisher) (qQueries : ℕ)
    (hqueries : (adversary κ []).IsQueryBounded qQueries) :
    Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval (lwrPRG m q wp A)) adversary κ))
        (ProbComp.eval (prfIdealGame id id adversary κ)) ≤
      ∑ depth ∈ Finset.range κ, ∑ split ∈ Finset.range qQueries,
        Game.advantage
          (distinguishingGame
            ((lwrPRGOutputDist m q wp A κ).map fun v =>
              encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMSpliceDistinguisher m q wp A adversary depth split qQueries κ))
          (distinguishingGame
            ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
              encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMSpliceDistinguisher m q wp A adversary depth split qQueries κ)) := by
  refine (GGM.advantage_le_doubleHybrid (lwrPRG m q wp A) adversary κ qQueries hqueries).trans_eq ?_
  refine Finset.sum_congr rfl fun depth _ => Finset.sum_congr rfl fun split _ => ?_
  have h1 : ProbComp.eval (prgRealGame (lwrPRG m q wp A)
        (GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split qQueries) κ) =
      distinguishingGame
        ((lwrPRGOutputDist m q wp A κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        (lwrGGMSpliceDistinguisher m q wp A adversary depth split qQueries κ) := by
    have heq : ProbComp.eval (prgRealGame (lwrPRG m q wp A)
          (GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split qQueries) κ) =
        ProbComp.eval ((lwrPRG m q wp A <$> BitString.sampleList κ) >>=
          GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split qQueries κ) := by
      simp only [prgRealGame, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
        Function.comp_def]
    exact heq.trans (eval_lwrPRG_sampleList_eq (wp := wp) A κ
      (GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split qQueries))
  have h2 : ProbComp.eval (prgIdealGame (fun n => 2 * n)
        (GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split qQueries) κ) =
      distinguishingGame
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (lwrGGMSpliceDistinguisher m q wp A adversary depth split qQueries κ) :=
    eval_uniform_two_mul_eq hmwp wp rfl
      (GGM.spliceDistinguisher (lwrPRG m q wp A) adversary depth split qQueries κ)
  rw [h1, h2]

end ConcretePRF

/-! ### 4. Concrete Break Adversaries & Sharpness Refutations -/

section BreaksAndSharpness

private theorem randomGame_eval_decide_firstCoord_zero_true {m d n q p : ℕ} [NeZero q] [NeZero p]
    (hm : 0 < m) (hn : 0 < n) :
    (ModuleLWR.randomGame (m := m) (d := d) (n := n) (q := q) p
      (fun _ b => pure (decide (b ⟨0, hm⟩ ⟨0, hn⟩ = 0)))) true = (p : ℝ≥0∞)⁻¹ := by
  let D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool :=
    fun _ b => pure (decide (b ⟨0, hm⟩ ⟨0, hn⟩ = 0))
  have hrandG : ModuleLWR.randomGame p D =
      (PMF.uniformOfFintype (Fin m → Fin n → ZMod p)).bind fun b =>
        PMF.pure (decide (b ⟨0, hm⟩ ⟨0, hn⟩ = 0)) := by
    simp only [ModuleLWR.randomGame, D, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    exact PMF.bind_const _ _
  let c0 : Fin (m * n) := finProdFinEquiv (⟨0, hm⟩, ⟨0, hn⟩)
  have hproj : ((PMF.uniformOfFintype (Fin m → Fin n → ZMod p)).map
        fun b => b ⟨0, hm⟩ ⟨0, hn⟩) = PMF.uniformOfFintype (ZMod p) := by
    let eFlat : (Fin m → Fin n → ZMod p) ≃ (Fin (m * n) → ZMod p) :=
      ⟨flattenPolyVec, unflattenPolyVec, unflattenPolyVec_flattenPolyVec,
        flattenPolyVec_unflattenPolyVec⟩
    have hflat : (PMF.uniformOfFintype (Fin m → Fin n → ZMod p)).map (⇑eFlat) =
        PMF.uniformOfFintype (Fin (m * n) → ZMod p) :=
      PMF.uniformOfFintype_map_equiv eFlat
    have hright : ((PMF.uniformOfFintype (Fin (m * n) → ZMod p)).map fun v => v c0) =
        PMF.uniformOfFintype (ZMod p) := by
      rw [← PMF.pi_uniformOfFintype, PMF.pi_map_eval]
    have heval := (congrArg (PMF.map fun v => v c0) hflat).trans hright
    rw [PMF.map_comp] at heval
    refine (congrArg (PMF.map · _) (funext fun b => ?_)).trans heval
    simp [c0, eFlat, flattenPolyVec_apply]
  rw [hrandG, show (PMF.uniformOfFintype (Fin m → Fin n → ZMod p)).bind
      (fun b => PMF.pure (decide (b ⟨0, hm⟩ ⟨0, hn⟩ = 0))) =
    ((PMF.uniformOfFintype (Fin m → Fin n → ZMod p)).map fun b => b ⟨0, hm⟩ ⟨0, hn⟩).bind
      fun z => PMF.pure (decide (z = 0)) by rw [PMF.bind_map]; rfl,
    hproj, PMF.bind_apply, tsum_eq_single (0 : ZMod p) fun z hz => by simp [hz]]
  simp [PMF.uniformOfFintype_apply, ZMod.card]

private theorem randomGame_eval_decide_firstCoord_zero_false {m d n q p : ℕ} [NeZero q] [NeZero p]
    (hm : 0 < m) (hn : 0 < n) :
    (ModuleLWR.randomGame (m := m) (d := d) (n := n) (q := q) p
      (fun _ b => pure (decide (b ⟨0, hm⟩ ⟨0, hn⟩ = 0)))) false = 1 - (p : ℝ≥0∞)⁻¹ := by
  have hsum := (ModuleLWR.randomGame (m := m) (d := d) (n := n) (q := q) p
    (fun _ b => pure (decide (b ⟨0, hm⟩ ⟨0, hn⟩ = 0)))).tsum_coe
  rw [tsum_bool, randomGame_eval_decide_firstCoord_zero_true hm hn] at hsum
  exact ENNReal.eq_sub_of_add_eq
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne p))) hsum

namespace ModuleLWR

/-- Generalized first-coordinate zero detector over arbitrary parameter schedules `(m, d, n, q, p)`,
returning `true` iff `b 0 0 = 0` when `0 < m κ ∧ 0 < n κ` and `false` otherwise. -/
@[expose] def firstCoordZeroDistinguisher (m d n q p : ℕ → ℕ) : Distinguisher m d n q p :=
  fun κ _ b => if h : 0 < m κ ∧ 0 < n κ then pure (decide (b ⟨0, h.1⟩ ⟨0, h.2⟩ = 0)) else pure false

/-- `firstCoordZeroDistinguisher` is uniform strict PPT for all parameter schedules
`(m, d, n, q, p)`. -/
theorem isPPT_firstCoordZeroDistinguisher {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] :
    (firstCoordZeroDistinguisher m d n q p).IsPPT := by
  let extract (x : Input m d n q p) : Bool :=
    decide ((ModuleLWE.sampleDecoder.decode x.words.2).2.getD 0 1 < 1)
  have hwords : ComputableInPolyTime Input.words (encInput m d n q p) (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hpair := (Decoder.computableInPolyTime ModuleLWE.sampleDecoder).comp hwords.snd'
  have hget : ComputableInPolyTime (fun ns : List ℕ => ns.getD 0 1) (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.of_eq fun _ => rfl)
      (ComputableInPolyTime.const 0) 1
  have hlt : ComputableInPolyTime extract (encInput m d n q p) encBool := by
    have _ := hpair
    have _ := hget
    polytime
  have hfun : (fun x : Input m d n q p =>
      firstCoordZeroDistinguisher m d n q p x.secParam x.matrix x.target) =
      fun x => pure (extract x) := by
    funext x
    by_cases hmn : 0 < m x.secParam ∧ 0 < n x.secParam
    · have hc : 0 < m x.secParam * n x.secParam := Nat.mul_pos hmn.1 hmn.2
      have hc0 : (⟨0, hc⟩ : Fin (m x.secParam * n x.secParam)) =
          finProdFinEquiv (⟨0, hmn.1⟩, ⟨0, hmn.2⟩) := Fin.ext (by simp [finProdFinEquiv_apply_val])
      have hget0 : (ModuleLWE.sampleDecoder.decode x.words.2).2.getD 0 1 =
          (x.target ⟨0, hmn.1⟩ ⟨0, hmn.2⟩).val := by
        simp only [Input.words, encodeSample, ModuleLWE.sampleDecoder.decode_enc]
        simp [List.getD_eq_getElem?_getD, hc, hc0, flattenPolyVec_apply]
      have hextract : extract x = decide (x.target ⟨0, hmn.1⟩ ⟨0, hmn.2⟩ = 0) := by
        simp only [extract, hget0, Nat.lt_one_iff, ZMod.val_eq_zero]
      simp [firstCoordZeroDistinguisher, hmn, hextract]
    · have hm0 : m x.secParam * n x.secParam = 0 := by
        by_cases hm : 0 < m x.secParam
        · have hn : ¬ 0 < n x.secParam := fun hn => hmn ⟨hm, hn⟩
          simp [Nat.eq_zero_of_not_pos hn]
        · simp [Nat.eq_zero_of_not_pos hm]
      have hget0 : (ModuleLWE.sampleDecoder.decode x.words.2).2.getD 0 1 = 1 := by
        simp only [Input.words, encodeSample, ModuleLWE.sampleDecoder.decode_enc, hm0]
        simp
      have hextract : extract x = false := by
        simp only [extract, hget0]
        decide
      simp [firstCoordZeroDistinguisher, hmn, hextract]
  rw [Distinguisher.IsPPT, hfun]
  exact hlt.isPPTOn

/-- Fixed finite-control `ControlProfile` certificate for `firstCoordZeroDistinguisher`. -/
theorem exists_withinControl_firstCoordZeroDistinguisher {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] :
    ∃ prof : ControlProfile, PolynomiallyBounded prof.profile ∧
      ∀ κ, WithinControl m d n q p κ prof (firstCoordZeroDistinguisher m d n q p) :=
  exists_withinControlProfile_of_isPPTOn isPPT_firstCoordZeroDistinguisher

/-- **Exact `1 - 1 / p κ` degenerate-sample break**: whenever `0 < m κ`, `0 < n κ`, and either
`d κ = 0` (zero secret rank) or `q κ = 1` (singleton modulus), every Module-LWR sample is `0` so
`firstCoordZeroDistinguisher` achieves exact advantage `1 - (1 : ℝ≥0) / (p κ)`. -/
theorem advantage_firstCoordZeroDistinguisher_of_zeroSample {m d n q p : ℕ → ℕ}
    {κ : ℕ} [NeZero (q κ)] [NeZero (p κ)]
    (secret : PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    (hm : 0 < m κ) (hn : 0 < n κ) (hdeg : d κ = 0 ∨ q κ = 1) :
    advantage (p κ) secret (firstCoordZeroDistinguisher m d n q p κ) =
      1 - (1 : ℝ≥0) / (p κ) := by
  have hs0 : ∀ (A : Matrix (Fin (m κ)) (Fin (d κ)) (Fin (n κ) → ZMod (q κ)))
      (s : Fin (d κ) → Fin (n κ) → ZMod (q κ)), sample (p κ) A s = 0 := by
    intro A s
    ext i j
    have hmap0 : moduleSISMap A s i j = 0 := by
      rcases hdeg with hd0 | hq1
      · simp [moduleSISMap, hd0]
      · have : Subsingleton (ZMod (q κ)) := by rw [hq1]; infer_instance
        exact Subsingleton.elim _ _
    simp [sample, roundPolyVec, hmap0, ZMod.modulusSwitch]
  have hreal : realGame (p κ) secret (firstCoordZeroDistinguisher m d n q p κ) =
      PMF.pure true := by
    simp only [realGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (congrArg (PMF.bind secret) (funext fun s =>
      (congrArg (PMF.bind _) (funext fun A => by
        simp only [firstCoordZeroDistinguisher, hm, hn, and_self, ↓reduceDIte, hs0 A s,
          Pi.zero_apply, decide_true, ProbComp.eval_pure])).trans
        (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
  have hfail : Game.failProbability
      (randomGame (p κ) (firstCoordZeroDistinguisher m d n q p κ)) = 1 - (1 : ℝ≥0) / (p κ) := by
    have h0 := randomGame_eval_decide_firstCoord_zero_false (m := m κ) (d := d κ) (n := n κ)
      (q := q κ) (p := p κ) hm hn
    have hcongr : randomGame (p κ) (firstCoordZeroDistinguisher m d n q p κ) =
        randomGame (m := m κ) (d := d κ) (n := n κ) (q := q κ) (p κ)
          (fun _ b => pure (decide (b ⟨0, hm⟩ ⟨0, hn⟩ = 0))) := by
      simp only [randomGame, firstCoordZeroDistinguisher, hm, hn, and_self, ↓reduceDIte]
    have hp0 : (p κ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (p κ))
    rw [Game.failProbability, hcongr, h0, ENNReal.toNNReal_sub (ENNReal.inv_ne_top.mpr hp0)]
    ennreal_to_nnreal
    simp only [one_div]
  rw [advantage, hreal, Game.advantage_pure_true_left, hfail]

/-- **Concrete finite-control refutation (`d κ = 0 ∨ q κ = 1`)**: refutes concrete
`Game.IndistinguishableWithin` under `ModuleLWR.WithinControl` below `1 - (1 : ℝ≥0) / (p κ)`
whenever `0 < m κ` and `0 < n κ`. -/
theorem not_controlWithin_of_zeroSample {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    {κ : ℕ} (hm : 0 < m κ) (hn : 0 < n κ) (hdeg : d κ = 0 ∨ q κ = 1)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlt : ∀ prof : ControlProfile,
      WithinControl m d n q p κ prof (firstCoordZeroDistinguisher m d n q p) →
      ε κ prof < 1 - (1 : ℝ≥0) / (p κ)) :
    ¬ Game.IndistinguishableWithin
      (fun (D : Distinguisher m d n q p) κ => realGame (p κ) (secret κ) (D κ))
      (fun D κ => randomGame (p κ) (D κ)) (WithinControl m d n q p) ε := by
  obtain ⟨prof, _, hw⟩ := exists_withinControl_firstCoordZeroDistinguisher (m := m) (d := d)
    (n := n) (q := q) (p := p)
  refine Game.IndistinguishableWithin.not_of_lt κ prof (firstCoordZeroDistinguisher m d n q p)
    (hw κ) ?_
  rw [← advantage, advantage_firstCoordZeroDistinguisher_of_zeroSample (secret κ) hm hn hdeg]
  exact hlt prof (hw κ)

/-- **Asymptotic refutation (`d κ = 0 ∨ q κ = 1`)**: whenever `0 < m κ`, `0 < n κ`, `2 ≤ p κ`, and
`d κ = 0 ∨ q κ = 1` holds for infinitely many `κ`, `DecisionModuleLWRWith` fails
(`1 - 1 / p κ ≥ 1 / 2`). -/
theorem not_decisionModuleLWRWith_of_zeroSample {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    (hfreq : ∃ᶠ κ in Filter.atTop, 0 < m κ ∧ 0 < n κ ∧ 2 ≤ p κ ∧ (d κ = 0 ∨ q κ = 1)) :
    ¬ DecisionModuleLWRWith m d n q p secret := by
  intro hsec
  refine not_negligible_of_frequently_ge (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
    (hsec _ isPPT_firstCoordZeroDistinguisher)
  exact hfreq.mono fun κ ⟨hmκ, hnκ, hpκ, hdeg⟩ => by
    have hadv := advantage_firstCoordZeroDistinguisher_of_zeroSample (p := p) (secret κ)
      hmκ hnκ hdeg
    have hpR : (2 : ℝ≥0) ≤ p κ := by exact_mod_cast hpκ
    have hinv : (1 : ℝ≥0) / (p κ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hpR
    exact (le_tsub_of_add_le_left ((add_le_add_left hinv (1 / 2 : ℝ≥0)).trans_eq
      (by norm_num))).trans_eq hadv.symm

private def zmod3SecretEquiv : (Fin 1 → Fin 1 → ZMod 3) ≃ ZMod 3 :=
  ⟨fun s => s 0 0, fun z _ _ => z,
    fun s => by ext i j; fin_cases i; fin_cases j; rfl, fun _ => rfl⟩

private theorem uniform_zmod3_bind_modulusSwitch_nonzero {s : ZMod 3} (hs : s ≠ 0) :
    (PMF.uniformOfFintype (ZMod 3)).bind (fun a =>
      PMF.pure (decide (ZMod.modulusSwitch 2 (a * s) = 0))) true = (1 / 3 : ℝ≥0∞) := by
  have hfin : s = 1 ∨ s = 2 := by
    fin_cases s <;> first | exact absurd rfl hs | exact Or.inl rfl | exact Or.inr rfl
  rcases modulusSwitch_q3_p2 with ⟨hms0, hms1, hms2⟩
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  rw [PMF.bind_apply, tsum_fintype,
    show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rcases hfin with rfl | rfl <;>
    simp [PMF.uniformOfFintype_apply, h22, hms0, hms1, hms2, one_div]

private theorem realGame_q3_p2_firstCoordZero_uniform_true :
    (realGame (m := 1) (d := 1) (n := 1) (q := 3) 2
      (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 3))
      (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
        (fun _ => 2) 0)) true = (5 / 9 : ℝ≥0∞) := by
  have heA : (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 3))).map
        (fun A => A 0 0 0) = PMF.uniformOfFintype (ZMod 3) := by
    let eA : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 3) ≃ ZMod 3 :=
      ⟨fun A => A 0 0 0, fun x _ _ _ => x,
        fun A => by
          ext i j k
          simp [Fin.eq_zero],
        fun _ => rfl⟩
    exact PMF.uniformOfFintype_map_equiv eA
  rw [realGame, PMF.bind_apply, tsum_fintype, Fintype.sum_equiv zmod3SecretEquiv _ (fun s =>
      (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 3)) (fun _ _ => s) *
        ((PMF.uniformOfFintype (ZMod 3)).bind fun a =>
          PMF.pure (decide (ZMod.modulusSwitch 2 (a * s) = 0))) true) (fun s => by
      simp only [firstCoordZeroDistinguisher, zero_lt_one, and_self, ↓reduceDIte,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      congr 1
      · exact congrArg (PMF.uniformOfFintype _) (zmod3SecretEquiv.left_inv s).symm
      · rw [← heA, PMF.bind_map]
        refine congrArg (· true) (congrArg (PMF.bind _) (funext fun A => ?_))
        have hAA : (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) => A 0 0 0) = A := by
          ext i j k
          simp [Fin.eq_zero]
        have hsam : sample 2 A s 0 0 =
            ZMod.modulusSwitch 2 (A 0 0 0 * zmod3SecretEquiv s) := by
          conv_lhs => rw [← hAA, ← zmod3SecretEquiv.left_inv s]
          simp [sample, roundPolyVec, moduleSISMap, negacyclicMul, rotMatrix,
            Matrix.mulVec, dotProduct, zmod3SecretEquiv]
        simp [Function.comp_apply, hsam])]
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h0 : ((PMF.uniformOfFintype (ZMod 3)).bind fun a =>
      PMF.pure (decide (ZMod.modulusSwitch 2 (a * (0 : ZMod 3)) = 0))) true = 1 := by
    simp [modulusSwitch_q3_p2.1, PMF.bind_const]
  have hu : ∀ z : ZMod 3,
      (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 3)) (fun _ _ => z) = (1 / 3 : ℝ≥0∞) := by
    intro z
    simp [PMF.uniformOfFintype_apply, ZMod.card, one_div]
  rw [h0, hu, uniform_zmod3_bind_modulusSwitch_nonzero (by decide : (1 : ZMod 3) ≠ 0),
    uniform_zmod3_bind_modulusSwitch_nonzero (by decide : (2 : ZMod 3) ≠ 0), mul_one]
  ennreal_to_real
  norm_num

/-- **Sharp small-modulus non-divisibility bias (`1 / 18`)**: for `m = d = n = 1, q = 3, p = 2`
with uniform secret, `firstCoordZeroDistinguisher` achieves exact advantage `1 / 18`
(`5 / 9 - 1 / 2`) even though `d = 1 > 0` and `p < q`. -/
theorem advantage_firstCoordZeroDistinguisher_q3_p2_uniform (κ : ℕ) :
    advantage (p := 2) (m := 1) (d := 1) (n := 1) (q := 3)
      (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 3))
      (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
        (fun _ => 2) κ) = (1 / 18 : ℝ≥0) := by
  have hrealTrue :
      (realGame (m := 1) (d := 1) (n := 1) (q := 3) 2
        (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod 3))
        (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
          (fun _ => 2) κ)) true = (5 / 9 : ℝ≥0∞) :=
    realGame_q3_p2_firstCoordZero_uniform_true
  have hrandTrue :
      (randomGame (m := 1) (d := 1) (n := 1) (q := 3) 2
        (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
          (fun _ => 2) κ)) true = (1 / 2 : ℝ≥0∞) := by
    simp only [randomGame, firstCoordZeroDistinguisher, zero_lt_one, and_self, ↓reduceDIte]
    change (randomGame (m := 1) (d := 1) (n := 1) (q := 3) 2
      (fun _ b => pure (decide (b ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ = 0)))) true = _
    rw [randomGame_eval_decide_firstCoord_zero_true Nat.zero_lt_one Nat.zero_lt_one]
    ennreal_to_real
    norm_num
  rw [← NNReal.coe_inj, advantage, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability, hrealTrue, hrandTrue]
  norm_num

/-- Concrete finite-control refutation of `ModuleLWR` at nondegenerate dimensions `(1, 1, 1)` with
small non-dividing modulus `q = 3, p = 2`: `firstCoordZeroDistinguisher` achieves constant advantage
`1 / 18` under `ModuleLWR.WithinControl`. -/
theorem not_moduleLWR_controlWithin_q3_p2 {ε : ℕ → ControlProfile → ℝ≥0} {κ : ℕ}
    (hlt : ∀ prof : ControlProfile,
      WithinControl (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 2) κ prof
        (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
          (fun _ => 2)) →
      ε κ prof < 1 / 18) :
    ¬ Game.IndistinguishableWithin
      (fun (D : Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 2))
        n => realGame 2 (PMF.uniformOfFintype _) (D n))
      (fun D n => randomGame 2 (D n))
      (WithinControl (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 2)) ε := by
  obtain ⟨prof, _, hw⟩ := exists_withinControl_firstCoordZeroDistinguisher
    (m := fun _ => 1) (d := fun _ => 1) (n := fun _ => 1) (q := fun _ => 3) (p := fun _ => 2)
  refine Game.IndistinguishableWithin.not_of_lt κ prof
    (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 2))
    (hw κ) ?_
  dsimp only
  rw [← advantage, advantage_firstCoordZeroDistinguisher_q3_p2_uniform κ]
  exact hlt prof (hw κ)

/-- Asymptotic non-hardness refutation of `DecisionModuleLWR` at fixed `(1, 1, 1, 3, 2)`. -/
theorem not_decisionModuleLWR_q3_p2 :
    ¬ DecisionModuleLWR (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 2) := by
  intro hsec
  have hadv : (fun κ => Game.advantage
      (realGame 2 (PMF.uniformOfFintype _)
        (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
          (fun _ => 2) κ))
      (randomGame 2
        (firstCoordZeroDistinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
          (fun _ => 2) κ))) = fun _ => (1 / 18 : ℝ≥0) :=
    funext advantage_firstCoordZeroDistinguisher_q3_p2_uniform
  have hneg := hsec _ isPPT_firstCoordZeroDistinguisher
  rw [hadv] at hneg
  exact not_negligible_const (by norm_num) hneg

end ModuleLWR

/-! #### Sharp `1`-Query vs `0`-Query LWR-ROM-PRF Breaks -/

/-- Minimal `1`-query LWR ROM-PRF adversary querying `O(0^{inLen κ})` on channel `true` and
checking whether the returned binary residue is `[]` (representing `0`). -/
@[expose] def lwrRomFirstZeroDistinguisher (inLen : ℕ → ℕ) : LWRRomAdversary :=
  fun κ _ =>
    List.isEmpty <$> (List.take 1 <$> ProbOracleComp.query (true, List.replicate (inLen κ) false))

/-- `lwrRomFirstZeroDistinguisher inLen` makes at most `1` oracle query on every security parameter
and auxiliary input. -/
theorem isQueryBounded_lwrRomFirstZeroDistinguisher (inLen : ℕ → ℕ) (κ : ℕ) (aux : List Bool) :
    (lwrRomFirstZeroDistinguisher inLen κ aux).IsQueryBounded 1 := by
  unfold lwrRomFirstZeroDistinguisher
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))

/-- `lwrRomFirstZeroDistinguisher inLen` is uniform strict oracle PPT whenever `inLen` is unary
polynomial-time computable. -/
theorem isOraclePPT_lwrRomFirstZeroDistinguisher {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    IsOraclePPT encBool (lwrRomFirstZeroDistinguisher inLen) := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits fun a : ℕ × List Bool =>
      List.take 1 <$> ProbOracleComp.query (true, List.replicate (inLen a.1) false) := by
    refine IsOraclePPTOn.query_take true ?_ (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.bitsReplicate false).comp
      (hinLen.comp (ComputableInPolyTime.fst encUnary encBits))
  have hempty : ComputableInPolyTime (fun w : List Bool => w.isEmpty) encBits encBool := by
    polytime
  exact hq.map hempty

private theorem encNat_val_take_one_isEmpty_iff {p : ℕ} (z : ZMod p) :
    ((encNat z.val).take 1).isEmpty = true ↔ z = 0 := by
  have he : ((Nat.bits z.val).take 1).isEmpty = true ↔ Nat.bits z.val = [] := by
    cases h : Nat.bits z.val <;> simp
  change ((Nat.bits z.val).take 1).isEmpty = true ↔ z = 0
  rw [he, ← ZMod.val_eq_zero]
  exact ⟨fun hnil => by simpa [Nat.foldr_bit_bits] using congrArg (List.foldr Nat.bit 0) hnil,
    fun h0 => by simp [h0]⟩

private theorem lwrRomIdealGame_firstZero_true (d q p inLen : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] (κ : ℕ) :
    (lwrRomWordIdealGame d q p inLen (lwrRomFirstZeroDistinguisher inLen) κ) true =
      (p κ : ℝ≥0∞)⁻¹ := by
  let x0 : BitString (inLen κ) := BitString.ofList (inLen κ) (List.replicate (inLen κ) false)
  have hdec : ∀ z : ZMod (p κ), ((encNat z.val).take 1).isEmpty = decide (z = 0) := fun z => by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, encNat_val_take_one_isEmpty_iff]
  have hrw : lwrRomWordIdealGame d q p inLen (lwrRomFirstZeroDistinguisher inLen) κ =
      (PMF.uniformOfFintype (BitString (inLen κ) → ZMod (p κ))).bind fun F =>
        PMF.pure (decide (F x0 = 0)) := by
    simp only [lwrRomWordIdealGame, lwrRomFirstZeroDistinguisher, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
      lwrRomFunctionOracle, List.length_replicate, ↓reduceIte, hdec, x0]
    exact PMF.bind_const _ _
  rw [hrw]
  have hproj : ((PMF.uniformOfFintype (BitString (inLen κ) → ZMod (p κ))).map fun F => F x0) =
      PMF.uniformOfFintype (ZMod (p κ)) := by
    rw [← PMF.pi_uniformOfFintype, PMF.pi_map_eval]
  rw [show (PMF.uniformOfFintype (BitString (inLen κ) → ZMod (p κ))).bind
      (fun F => PMF.pure (decide (F x0 = 0))) =
    ((PMF.uniformOfFintype (BitString (inLen κ) → ZMod (p κ))).map fun F => F x0).bind
      fun z => PMF.pure (decide (z = 0)) by rw [PMF.bind_map]; rfl,
    hproj, PMF.bind_apply, tsum_eq_single (0 : ZMod (p κ)) fun z hz => by simp [hz]]
  simp [PMF.uniformOfFintype_apply, ZMod.card]

/-- **Sharp `1`-query LWR ROM-PRF break (`d κ = 0 ∨ q κ = 1`)**: `lwrRomFirstZeroDistinguisher`
achieves exact advantage `1 - (1 : ℝ≥0) / (p κ)` whenever `d κ = 0` or `q κ = 1`. -/
theorem advantage_lwrRomFirstZeroDistinguisher_of_zeroSample (d q p inLen : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) {κ : ℕ}
    (hdeg : d κ = 0 ∨ q κ = 1) :
    Game.advantage (lwrRomWordRealGame d q p inLen secretLaw (lwrRomFirstZeroDistinguisher inLen) κ)
        (lwrRomWordIdealGame d q p inLen (lwrRomFirstZeroDistinguisher inLen) κ) =
      1 - (1 : ℝ≥0) / (p κ) := by
  have hs0 : ∀ (H : BitString (inLen κ) → Fin (d κ) → ZMod (q κ))
      (s : Fin (d κ) → ZMod (q κ)) (x : BitString (inLen κ)),
      ZMod.modulusSwitch (p κ) (H x ⬝ᵥ s) = 0 := by
    intro H s x
    have hdot0 : H x ⬝ᵥ s = 0 := by
      rcases hdeg with hd0 | hq1
      · simp [dotProduct, hd0]
      · have : Subsingleton (ZMod (q κ)) := by rw [hq1]; infer_instance
        exact Subsingleton.elim _ _
    simp [hdot0, ZMod.modulusSwitch]
  have hreal : lwrRomWordRealGame d q p inLen secretLaw (lwrRomFirstZeroDistinguisher inLen) κ =
      PMF.pure true := by
    simp only [lwrRomWordRealGame, lwrRomFirstZeroDistinguisher, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
      lwrRomFunctionOracle, List.length_replicate, ↓reduceIte, hs0, ZMod.val_zero]
    have he0 : ((encNat 0).take 1).isEmpty = true := by decide
    simp only [he0, PMF.bind_const]
  have hidealFalse : (lwrRomWordIdealGame d q p inLen (lwrRomFirstZeroDistinguisher inLen) κ)
      false = 1 - (p κ : ℝ≥0∞)⁻¹ := by
    have hsum := (lwrRomWordIdealGame d q p inLen (lwrRomFirstZeroDistinguisher inLen) κ).tsum_coe
    rw [tsum_bool, lwrRomIdealGame_firstZero_true] at hsum
    exact ENNReal.eq_sub_of_add_eq
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne (p κ)))) hsum
  have hfail : Game.failProbability
      (lwrRomWordIdealGame d q p inLen (lwrRomFirstZeroDistinguisher inLen) κ) =
      1 - (1 : ℝ≥0) / (p κ) := by
    have hp0 : (p κ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (p κ))
    rw [Game.failProbability, hidealFalse, ENNReal.toNNReal_sub (ENNReal.inv_ne_top.mpr hp0)]
    ennreal_to_nnreal
    simp only [one_div]
  rw [hreal, Game.advantage_pure_true_left, hfail]

/-- **Concrete `1`-query ROM-PRF refutation (`d κ = 0 ∨ q κ = 1`)**: refutes
`Game.IndistinguishableWithin` below `1 - 1 / (p κ)` for any resource predicate `Within` admitting
`lwrRomFirstZeroDistinguisher inLen` (including `Within := Game.WithinQueries` at `r := 1`). -/
theorem not_lwrRomWordPRF_indistinguishableWithin_of_zeroSample {Resource : Type*}
    (d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    {Within : ℕ → Resource → LWRRomAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} (hW : Within κ r (lwrRomFirstZeroDistinguisher inLen))
    (hdeg : d κ = 0 ∨ q κ = 1) (hε : ε κ r < 1 - (1 : ℝ≥0) / (p κ)) :
    ¬ Game.IndistinguishableWithin (lwrRomWordRealGame d q p inLen secretLaw)
      (lwrRomWordIdealGame d q p inLen) Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r (lwrRomFirstZeroDistinguisher inLen) hW (by
    rwa [advantage_lwrRomFirstZeroDistinguisher_of_zeroSample d q p inLen secretLaw hdeg])

/-- **Asymptotic ROM-PRF refutation (`d κ = 0 ∨ q κ = 1`)**: whenever `inLen` is unary
polynomial-time and `2 ≤ p κ ∧ (d κ = 0 ∨ q κ = 1)` holds frequently, LWR-ROM-PRF fails against
`IsOraclePPT encBool`. -/
theorem not_lwrRomWordPRF_of_zeroSample (d q p inLen : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hfreq : ∃ᶠ κ in Filter.atTop, 2 ≤ p κ ∧ (d κ = 0 ∨ q κ = 1)) :
    ¬ Game.Indistinguishable (lwrRomWordRealGame d q p inLen secretLaw)
      (lwrRomWordIdealGame d q p inLen) (IsOraclePPT encBool) := by
  intro hsec
  refine not_negligible_of_frequently_ge (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
    (hsec _ (isOraclePPT_lwrRomFirstZeroDistinguisher hinLen))
  exact hfreq.mono fun κ ⟨hpκ, hdeg⟩ => by
    have hadv := advantage_lwrRomFirstZeroDistinguisher_of_zeroSample d q p inLen secretLaw hdeg
    have hpR : (2 : ℝ≥0) ≤ p κ := by exact_mod_cast hpκ
    have hinv : (1 : ℝ≥0) / (p κ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hpR
    exact (le_tsub_of_add_le_left ((add_le_add_left hinv (1 / 2 : ℝ≥0)).trans_eq
      (by norm_num))).trans_eq hadv.symm

/-! #### Finite-Control `FixedMatrixBinaryLWR` Zero-Matrix Break -/

/-- Finite-control word distinguisher checking whether the first decoded coordinate of a
`FixedMatrixBinaryLWR` output list is `0`. -/
@[expose] def firstZeroPRGDistinguisher : Crypto.Distinguisher :=
  fun _ w => pure (decide (((Decoder.list Decoder.nat).decode w).getD 0 1 < 1))

/-- `firstZeroPRGDistinguisher` is uniform strict PPT. -/
theorem isPPT_firstZeroPRGDistinguisher : IsPPT encBool firstZeroPRGDistinguisher := by
  have hdec := (Decoder.list Decoder.nat).computableInPolyTime
  have hget : ComputableInPolyTime (fun ns : List ℕ => ns.getD 0 1) (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.of_eq fun _ => rfl)
      (ComputableInPolyTime.const 0) 1
  have hlt : ComputableInPolyTime
      (fun p : ℕ × List Bool => decide (((Decoder.list Decoder.nat).decode p.2).getD 0 1 < 1))
      (encProd encUnary encBits) encBool := by
    have _ := hdec
    have _ := hget
    polytime
  exact hlt.isPPTOn

/-- Fixed finite-control `ControlProfile` certificate for `firstZeroPRGDistinguisher`. -/
theorem exists_withinDistinguisherControl_firstZeroPRGDistinguisher :
    ∃ prof : ControlProfile, PolynomiallyBounded prof.profile ∧
      ∀ κ, WithinDistinguisherControl κ prof firstZeroPRGDistinguisher :=
  exists_withinControlProfile_of_isPPTOn isPPT_firstZeroPRGDistinguisher

private theorem distinguishingGame_firstZeroPRG_uniform_true (m wp : ℕ → ℕ) {κ : ℕ}
    (hm : 0 < m κ) :
    (distinguishingGame
      ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
        encList encNat (List.ofFn fun i => (v i).val))
      (firstZeroPRGDistinguisher κ)) true = ((2 ^ wp κ : ℕ) : ℝ≥0∞)⁻¹ := by
  have hproj :
      ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v => v ⟨0, hm⟩) =
        PMF.uniformOfFintype (ZMod (2 ^ wp κ)) := by
    rw [← PMF.pi_uniformOfFintype, PMF.pi_map_eval]
  rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map]
  dsimp only [Function.comp_def]
  have hsimp :
      (PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).bind
          (fun v => ProbComp.eval (firstZeroPRGDistinguisher κ
            (encList encNat (List.ofFn fun i => (v i).val)))) =
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v => v ⟨0, hm⟩).bind
          fun z => PMF.pure (decide (z = 0)) := by
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun v => ?_)
    simp [firstZeroPRGDistinguisher, Decoder.decode_enc, List.getD_eq_getElem?_getD, hm,
      ProbComp.eval_pure, ZMod.val_eq_zero]
  rw [hsimp, hproj, PMF.bind_apply, tsum_eq_single (0 : ZMod (2 ^ wp κ)) fun z hz => by
      simp [hz]]
  simp [PMF.uniformOfFintype_apply, ZMod.card]

/-- **Exact `1 - 1 / 2 ^ (wp κ)` zero-matrix break on `FixedMatrixBinaryLWR`**: for any positive
row count `0 < m κ` and `A κ = 0`, `firstZeroPRGDistinguisher` achieves exact advantage
`1 - (1 : ℝ≥0) / 2 ^ (wp κ)` at every `wp κ`. -/
theorem advantage_fixedMatrixBinaryLWR_firstZero_of_zeroMatrix (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) {κ : ℕ}
    (hm : 0 < m κ) (hA0 : A κ = 0) :
    Game.advantage
        (distinguishingGame
          ((lwrPRGOutputDist m q wp A κ).map fun v =>
            encList encNat (List.ofFn fun i => (v i).val))
          (firstZeroPRGDistinguisher κ))
        (distinguishingGame
          ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
            encList encNat (List.ofFn fun i => (v i).val))
          (firstZeroPRGDistinguisher κ)) =
      1 - (1 : ℝ≥0) / 2 ^ (wp κ) := by
  have hreal :
      distinguishingGame
        ((lwrPRGOutputDist m q wp A κ).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        (firstZeroPRGDistinguisher κ) = PMF.pure true := by
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map, lwrPRGOutputDist,
      PMF.bind_map]
    drop_uniform with s
    have hv0 : (fun i : Fin (m κ) => ZMod.modulusSwitch (2 ^ wp κ)
        (A κ i ⬝ᵥ fun j => if s j then 1 else 0)) = 0 := by
      ext i
      simp [hA0, ZMod.modulusSwitch, dotProduct]
    simp only [Function.comp_apply, hv0, Pi.zero_apply, ZMod.val_zero, firstZeroPRGDistinguisher,
      Decoder.decode_enc, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hm, ↓reduceDIte,
      Option.getD_some, ProbComp.eval_pure]
    exact congrArg PMF.pure (by decide)
  have hidealFalse :
      (distinguishingGame
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (firstZeroPRGDistinguisher κ)) false = 1 - ((2 ^ wp κ : ℕ) : ℝ≥0∞)⁻¹ := by
    have hsum := (distinguishingGame
      ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
        encList encNat (List.ofFn fun i => (v i).val))
      (firstZeroPRGDistinguisher κ)).tsum_coe
    rw [tsum_bool, distinguishingGame_firstZeroPRG_uniform_true m wp hm] at hsum
    exact ENNReal.eq_sub_of_add_eq
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by positivity))) hsum
  have hfail :
      Game.failProbability (distinguishingGame
        ((PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (firstZeroPRGDistinguisher κ)) = 1 - (1 : ℝ≥0) / 2 ^ (wp κ) := by
    have hne : ((2 ^ wp κ : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [Game.failProbability, hidealFalse, ENNReal.toNNReal_sub (ENNReal.inv_ne_top.mpr hne)]
    ennreal_to_nnreal
    simp only [Nat.cast_pow, Nat.cast_ofNat, one_div]
  rw [hreal, Game.advantage_pure_true_left, hfail]

/-- **Concrete finite-control refutation of `FixedMatrixBinaryLWR`** whenever `0 < m κ` and
`A κ = 0`: refutes `Game.IndistinguishableWithin ... WithinDistinguisherControl` below
`1 - (1 : ℝ≥0) / 2 ^ (wp κ)`. -/
theorem not_fixedMatrixBinaryLWR_controlWithin_of_zeroMatrix (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) {κ : ℕ}
    (hm : 0 < m κ) (hA0 : A κ = 0) {ε : ℕ → ControlProfile → ℝ≥0}
    (hlt : ∀ prof : ControlProfile,
      WithinDistinguisherControl κ prof firstZeroPRGDistinguisher →
      ε κ prof < 1 - (1 : ℝ≥0) / 2 ^ (wp κ)) :
    ¬ Game.IndistinguishableWithin
      (fun D n => distinguishingGame
        ((lwrPRGOutputDist m q wp A n).map fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D n))
      (fun D n => distinguishingGame
        ((PMF.uniformOfFintype (Fin (m n) → ZMod (2 ^ wp n))).map fun v =>
          encList encNat (List.ofFn fun i => (v i).val))
        (D n))
      WithinDistinguisherControl ε := by
  obtain ⟨prof, _, hw⟩ := exists_withinDistinguisherControl_firstZeroPRGDistinguisher
  refine Game.IndistinguishableWithin.not_of_lt κ prof firstZeroPRGDistinguisher (hw κ) ?_
  rw [advantage_fixedMatrixBinaryLWR_firstZero_of_zeroMatrix m q wp A hm hA0]
  exact hlt prof (hw κ)

/-- **Asymptotic refutation of `FixedMatrixBinaryLWR`** whenever `0 < m κ`, `1 ≤ wp κ`, and
`A κ = 0` holds frequently. -/
theorem not_fixedMatrixBinaryLWR_of_zeroMatrix (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hfreq : ∃ᶠ κ in Filter.atTop, 0 < m κ ∧ 1 ≤ wp κ ∧ A κ = 0) :
    ¬ FixedMatrixBinaryLWR m q wp A := by
  intro hsec
  refine not_negligible_of_frequently_ge (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
    (hsec firstZeroPRGDistinguisher isPPT_firstZeroPRGDistinguisher)
  exact hfreq.mono fun κ ⟨hmκ, hwpκ, hA0⟩ => by
    have hadv := advantage_fixedMatrixBinaryLWR_firstZero_of_zeroMatrix m q wp A hmκ hA0
    have hpow : (2 : ℝ≥0) ≤ 2 ^ (wp κ) := by
      have : 2 ^ 1 ≤ 2 ^ wp κ := Nat.pow_le_pow_right (by omega) hwpκ
      exact_mod_cast this
    have hinv : (1 : ℝ≥0) / 2 ^ (wp κ) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
    exact (le_tsub_of_add_le_left ((add_le_add_left hinv (1 / 2 : ℝ≥0)).trans_eq
      (by norm_num))).trans_eq hadv.symm

end BreaksAndSharpness

end Cslib.Crypto
