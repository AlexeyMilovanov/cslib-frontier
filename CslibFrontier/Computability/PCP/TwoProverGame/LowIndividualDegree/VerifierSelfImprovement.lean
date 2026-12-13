/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.SelfImprovementConsistency
public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.VerticalAxis
import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.VerifierPointVariance

/-!
# Self-improvement bounds from the verifier

For a polynomial measurement on the point player's side, combine weighted
point variance from the actual verifier with the sandwiched-measurement
estimates. The bounds cover point disagreement and the dual-majorant gap.
The two-sided estimate also controls strong self-consistency from
the verifier scores and the dual certificate.

## Main results

* `Cslib.PCP.LowIndividualDegree.sandwichedPolynomial_point_bounds_of_verifier`
  gives the two bounds from verifier acceptance and the dual slack equations.
* `Cslib.PCP.LowIndividualDegree.successfulMass_sub_sandwichedAgreement_le_of_verifier`
  bounds strong self-consistency of the two sandwiched measurements.
-/

public section

namespace Cslib.PCP.LowIndividualDegree

open Cslib.Quantum Finset
open scoped BigOperators Real

variable {F A : Type*} {n : ℕ} [Field F] [Fintype F] [DecidableEq F]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation "Q" => Question F (n + 1)
local notation "Ans" => Answer F (n + 1)

private theorem decodedPoint_commute (S : CommutingStrategy Q Q Ans Ans A)
    (u v : Point F (n + 1)) (a b : F) :
    Commute ((decodedPoint S.bob u).effect a) ((decodedPoint S.alice v).effect b) :=
  (Measurement.commute_map_map _ _ (S.commute (.point v) (.point u)) decodePoint decodePoint
    b a).symm

private theorem decodedPoint_commute_bob {d : ℕ} (S : CommutingStrategy Q Q Ans Ans A)
    (T : Measurement (BoundedPolynomial F (n + 1) d) A)
    (hT : ∀ q g b, Commute (T.effect g) ((S.bob q).effect b))
    (u : Point F (n + 1)) (g : BoundedPolynomial F (n + 1) d) (b : F) :
    Commute ((decodedPoint S.bob u).effect b) (T.effect g) :=
  (Measurement.commute_map_right (S.bob (.point u)) decodePoint _ (hT (.point u) g) b).symm

private theorem weightedPointVariance_decodedPoint_le (S : CommutingStrategy Q Q Ans Ans A)
    (d : ℕ) (T : Measurement (BoundedPolynomial F (n + 1) d) A)
    (haxis : ∀ L, (S.bob (.axis L)).IsProjective)
    (hT : ∀ q g b, Commute (T.effect g) ((S.bob q).effect b)) :
    weightedPointVariance S.state (decodedPoint S.bob) T ≤
      (n + 1 : ℝ) * (6 * (2 * (1 - (branchGame (F := F) n d .consistency).commutingWinProb S) +
        4 * (1 - (branchGame (F := F) n d .axis).commutingWinProb S) +
        (d : ℝ) / Fintype.card F)) :=
  weightedPointVariance_le_verifier S d T haxis fun u i g f =>
    Measurement.commute_map_right _ _ _ (hT (.axis (coordinateLine u i)) g) f

private theorem copyDefect_decodedPoint_le (S : CommutingStrategy Q Q Ans Ans A) (d : ℕ) :
    (𝔼 u : Point F (n + 1),
      Measurement.copyDefect S.state (decodedPoint S.alice u) (decodedPoint S.bob u)) ≤
      2 * (1 - (branchGame (F := F) n d .consistency).commutingWinProb S) :=
  (expect_congr rfl fun _ _ => Measurement.copyDefect_comm S.state _ _).trans_le
    (decodedPoint_stateDist_le S d)

/-- Two steps of nonprojective self-improvement. The verifier scores control
disagreement on success and the gap between agreement and the state value of
the dual majorant. The polynomial measurement commutes with Bob's effects. -/
theorem sandwichedPolynomial_point_bounds_of_verifier (S : CommutingStrategy Q Q Ans Ans A)
    (d : ℕ) (T : Measurement (BoundedPolynomial F (n + 1) d) A) (Z : A)
    (hpoint : ∀ u, (S.bob (.point u)).IsProjective)
    (haxis : ∀ L, (S.bob (.axis L)).IsProjective)
    (hT : ∀ q g b, Commute (T.effect g) ((S.bob q).effect b))
    (hslack : ∀ g, T.effect g * Z = T.effect g *
      averagePolynomialPointEffect (decodedPoint S.alice) g) :
    let L := decodedPoint S.bob
    let R := decodedPoint S.alice
    let H := sandwichedPolynomialMeasurement R T
    let δ := 1 - (branchGame (F := F) n d .consistency).commutingWinProb S
    let ε := 1 - (branchGame (F := F) n d .axis).commutingWinProb S
    let ξ := (n + 1 : ℝ) * (6 * (2 * δ + 4 * ε + (d : ℝ) / Fintype.card F))
    (𝔼 u : Point F (n + 1), Measurement.successfulMismatch S.state
      (evaluatePolynomialMeasurement H u) (L u)) ≤ 2 * √(2 * δ) + 2 * √ξ ∧
    (S.state Z).re - (𝔼 u : Point F (n + 1), ∑ b,
      (S.state ((evaluatePolynomialMeasurement H u).effect (some b) * (L u).effect b)).re) ≤
      5 * √(2 * δ) + 2 * √ξ := by
  classical
  intro L R H δ ε ξ
  have hL (u : Point F (n + 1)) : (L u).IsProjective := (hpoint u).map _
  have hLR := decodedPoint_commute S
  have hLT := decodedPoint_commute_bob S T hT
  have hvar : weightedPointVariance S.state L T ≤ ξ :=
    weightedPointVariance_decodedPoint_le S d T haxis hT
  have hcopy : (𝔼 u : Point F (n + 1), Measurement.copyDefect S.state (R u) (L u)) ≤ 2 * δ :=
    copyDefect_decodedPoint_le S d
  exact ⟨(average_successfulMismatch_sandwichedPolynomial_le S.state L R T hL hLR hLT).trans
      (by gcongr),
    (majorant_sub_sandwichedPolynomial_agreement_le S.state L R T hL hLR hLT Z hslack).trans
      (by gcongr)⟩

/-- Strong self-consistency from the actual low-degree verifier. The two
polynomial measurements are on the respective sides, and the majorant
certifies the right-hand polynomial measurement. -/
theorem successfulMass_sub_sandwichedAgreement_le_of_verifier
    (S : CommutingStrategy Q Q Ans Ans A) (d : ℕ)
    (U T : Measurement (BoundedPolynomial F (n + 1) d) A) (Z : A)
    (hLpoint : ∀ u, (S.bob (.point u)).IsProjective)
    (hRpoint : ∀ u, (S.alice (.point u)).IsProjective)
    (hLaxis : ∀ L, (S.bob (.axis L)).IsProjective)
    (hRaxis : ∀ L, (S.alice (.axis L)).IsProjective)
    (hT : ∀ q g b, Commute (T.effect g) ((S.bob q).effect b))
    (hU : ∀ q g a, Commute (U.effect g) ((S.alice q).effect a))
    (hUT : ∀ h g, Commute (U.effect h) (T.effect g))
    (hZ : ∀ q b, Commute ((S.bob q).effect b) Z)
    (hUZ : ∀ g, Commute (U.effect g) Z)
    (hle : ∀ g : BoundedPolynomial F (n + 1) d,
      averagePolynomialPointEffect (decodedPoint S.alice) g ≤ Z)
    (hslack : ∀ g, T.effect g * Z = T.effect g *
      averagePolynomialPointEffect (decodedPoint S.alice) g) :
    let P := sandwichedPolynomialMeasurement (decodedPoint S.bob) U
    let H := sandwichedPolynomialMeasurement (decodedPoint S.alice) T
    let δ (S' : CommutingStrategy Q Q Ans Ans A) :=
      1 - (branchGame (F := F) n d .consistency).commutingWinProb S'
    let ε (S' : CommutingStrategy Q Q Ans Ans A) :=
      1 - (branchGame (F := F) n d .axis).commutingWinProb S'
    let ξ (S' : CommutingStrategy Q Q Ans Ans A) :=
      (n + 1 : ℝ) * (6 * (2 * δ S' + 4 * ε S' + (d : ℝ) / Fintype.card F))
    (S.state P.successfulEffect).re -
      ∑ g, (S.state (P.effect (some g) * H.effect (some g))).re ≤
      5 * √(2 * δ S) + 5 * √(ξ S) + 2 * √(ξ S.swap) +
        (n + 1 : ℝ) * d / Fintype.card F := by
  classical
  intro P H δ ε ξ
  let L := decodedPoint S.bob
  let R := decodedPoint S.alice
  have hUR g (u : Point F (n + 1)) (b : F) : Commute (U.effect g) ((R u).effect b) :=
    Measurement.commute_map_right (S.alice (.point u)) decodePoint _ (hU (.point u) g) b
  have hLZ (u : Point F (n + 1)) (a : F) : Commute ((L u).effect a) Z :=
    (Measurement.commute_map_right (S.bob (.point u)) decodePoint Z
      (fun b => (hZ (.point u) b).symm) a).symm
  have hvarL : weightedPointVariance S.state L T ≤ ξ S :=
    weightedPointVariance_decodedPoint_le S d T hLaxis hT
  have hvarR : weightedPointVariance S.state R U ≤ ξ S.swap :=
    weightedPointVariance_decodedPoint_le S.swap d U hRaxis hU
  have hcopy : (𝔼 u : Point F (n + 1), Measurement.copyDefect S.state (R u) (L u)) ≤ 2 * δ S :=
    copyDefect_decodedPoint_le S d
  have h := successfulMass_sub_sandwichedAgreement_le S.state L R U T Z
    (fun u => (hLpoint u).map _) (fun u => (hRpoint u).map _) (decodedPoint_commute S)
    (decodedPoint_commute_bob S T hT) hUR hUT hLZ hUZ hle hslack
  simp only [Nat.cast_succ] at h
  exact h.trans (by gcongr)

end Cslib.PCP.LowIndividualDegree
