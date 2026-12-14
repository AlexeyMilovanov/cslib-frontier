/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.WordAggregateSignature.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Tests for aggregate signature schemes on bit strings

Both security notions fail for a scheme whose verifiers accept everything, and both hold for one
whose aggregate verifier rejects everything, which is not correct. The hash transform of
Exercise 15.11(c) preserves correctness (applied to the accept-all scheme with a constant hash) and
needs it (the transform of the reject-all scheme is not correct). The constant-hash transform of
the accept-all scheme is not strongly binding. The winning conditions are applied as
a caller would, and reject outputs of unequal lengths, without the challenge key, on queried
messages, with a rejecting verdict, and equal pairs.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.WordAggregateSignature

open Cslib Cslib.Crypto Cslib.Crypto.AggregateSignature Cslib.Crypto.WordAggregateSignatureScheme
  Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- The scheme whose signatures and aggregate signatures are empty and whose verifiers accept
everything. -/
private def acceptAll : WordAggregateSignatureScheme where
  setup _ := pure []
  setup_ppt := by ppt
  base :=
    { keyGen := fun _ => pure ([], [])
      sign := fun _ _ => pure []
      verify := fun _ _ _ => true
      keyGen_ppt := by ppt
      sign_ppt := by ppt
      verify_polyTime := by polytime
      verify_sign := fun _ _ _ _ _ _ _ => rfl }
  aggregate _ _ _ _ := pure []
  aggregate_ppt := by ppt
  aggregateVerify _ _ _ _ := true
  aggregateVerify_polyTime := by polytime

private theorem correctOn_acceptAll : acceptAll.CorrectOn fun _ _ => True :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl

/-- `ASIG` can fail: a forger that makes no query and outputs one key and one message wins against
`acceptAll` with probability `1`. -/
private theorem not_asig_trivial : ¬ acceptAll.ASIG := by
  intro hASIG
  let A : ASIGForger := fun _ => pure ([[]], [[]], [])
  have hA : IsPPTOn asigInputEnc asigOutputEnc (fun _ => pure ([[]], [[]], [])) := by
    ppt [asigInputEnc, asigOutputEnc]
  have hneg := hASIG.negligible_succProbability A hA.isOraclePPTOn
  have hone : ∀ n, (1 : ℝ≥0) ≤ Game.succProbability (ProbComp.eval (acceptAll.asigGame A n)) := by
    intro n
    simp [acceptAll, A, asigGame, asigFresh, ProbOracleComp.runState_pure, StateT.run_pure,
      Game.succProbability]
  exact not_negligible_const one_ne_zero (negligible_of_le hneg hone)

/-- The constant hash is computable in polynomial time. -/
private theorem constHash_polyTime :
    ComputableInPolyTime (fun _ : List Bool × List Bool => ([] : List Bool))
      (encProd encBits encBits) encBits := by
  polytime

/-- The transform of Exercise 15.11(c) with the constant hash `[]`. -/
private def constantHash (S : WordAggregateSignatureScheme) : WordAggregateSignatureScheme :=
  S.appendHash encBits Decoder.bits (fun _ => encBits) (fun _ => pure []) (by ppt)
    (fun _ _ => []) constHash_polyTime

/-- The transform preserves the correctness of `acceptAll`. -/
example : (constantHash acceptAll).CorrectOn fun _ _ => True :=
  appendHash_correctOn _ _ _ _ _ _ _ _ correctOn_acceptAll

/-- The constant-hash transform of `acceptAll` is not strongly binding. -/
private theorem not_strongBinding_constantHash : ¬ (constantHash acceptAll).StrongBinding := by
  intro hSB
  let A : SBAdversary := fun _ =>
    pure ([[]], [[]], [[]], [[true]], encProd encBits encBits ([], []))
  have hA : IsPPTOn sbAsigInputEnc sbAsigOutputEnc A := by
    ppt [A, sbAsigInputEnc, sbAsigOutputEnc]
  have hneg := hSB.negligible_succProbability A hA
  have hone : ∀ n, (1 : ℝ≥0) ≤
      Game.succProbability (ProbComp.eval ((constantHash acceptAll).sbAsigGame A n)) := by
    intro n
    simp only [constantHash, acceptAll, A, sbAsigGame, appendHash, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, Decoder.decode_enc]
    simp [sbAsigWin, Game.succProbability]
  exact not_negligible_const one_ne_zero (negligible_of_le hneg hone)

/-- The scheme with the base scheme of `acceptAll` whose aggregate verifier rejects everything. -/
private def rejectAll : WordAggregateSignatureScheme :=
  { acceptAll with
    aggregateVerify := fun _ _ _ _ => false
    aggregateVerify_polyTime := by polytime }

/-- No forger wins Attack Game 15.2 against `rejectAll`. -/
private theorem asig_rejectAll : rejectAll.ASIG :=
  Game.Indistinguishable.of_negligible_succProbability fun A _ => by
    simp [asigGame, rejectAll, Game.succProbability]

/-- No adversary wins Attack Game 15.3 against `rejectAll`. -/
private theorem strongBinding_rejectAll : rejectAll.StrongBinding :=
  Game.Indistinguishable.of_negligible_succProbability fun A _ => by
    simp [sbAsigGame, sbAsigWin, rejectAll, Game.succProbability]

/-- A scheme whose aggregate verifier rejects everything is not correct: it rejects the aggregate
of no signatures. -/
private theorem not_correctOn_of_aggregateVerify_eq_false {S : WordAggregateSignatureScheme}
    (hS : ∀ param pks ms sigAg, S.aggregateVerify param pks ms sigAg = false) :
    ¬ S.CorrectOn fun _ _ => True := by
  intro h
  obtain ⟨param, hparam⟩ := (ProbComp.eval (S.setup 0)).support_nonempty
  obtain ⟨sigAg, hsigAg⟩ := (ProbComp.eval (S.aggregate param [] [] [])).support_nonempty
  simpa [hS] using h 0 param hparam [] [] [] rfl rfl trivial
    (fun _ hi => absurd hi (Nat.not_lt_zero _)) sigAg hsigAg

/-- `rejectAll` is not correct. -/
example : ¬ rejectAll.CorrectOn fun _ _ => True :=
  not_correctOn_of_aggregateVerify_eq_false fun _ _ _ _ => rfl

/-- Nor is its transform, so the hypothesis of `appendHash_correctOn` is needed. -/
example : ¬ (constantHash rejectAll).CorrectOn fun _ _ => True :=
  not_correctOn_of_aggregateVerify_eq_false fun _ _ _ _ => by
    simp [constantHash, appendHash, rejectAll]

/-! ### The winning conditions -/

/-- A forgery on the challenge key and an unqueried message is fresh. -/
example : asigFresh [true] [[true]] [[false]] [] = true := by decide

/-- A forgery with more keys than messages is not fresh. -/
example : asigFresh [true] [[true]] ([] : List (List Bool)) [] = false := by decide

/-- A forgery on a queried message is not fresh. -/
example : asigFresh [true] [[true]] [[false]] [[false]] = false := by decide

/-- A forgery in which no position carries the challenge key is not fresh. -/
example : asigFresh [true] [[false]] [[false]] [] = false := by decide

/-- A forgery is not fresh when the challenge key signs only queried messages, even if an
unqueried message sits under another key. -/
example : asigFresh [true] [[true], [false]] [[false], [true]] [[false]] = false := by decide

/-- Two different pairs on which the aggregate signature verifies win the binding game. -/
example : sbAsigWin true true [[true]] [[false]] [[true]] [[true]] = true := by decide

/-- A rejecting verdict on either pair does not win the binding game. -/
example : sbAsigWin true false [[true]] [[false]] [[true]] [[true]] = false := by decide

/-- A pair with fewer messages than keys does not win the binding game. -/
example : sbAsigWin true true [[true]] ([] : List (List Bool)) [[true]] [[false]] = false := by
  decide

/-- Two equal pairs do not win the binding game. -/
example : sbAsigWin true true [[true]] [[false]] [[true]] [[false]] = false := by decide

/-! ### Concrete bounds, finite-control transfers, and sharpness witnesses (`Concrete.lean`) -/

/-- Concrete `(t, q, ε)` ASIG transfer and `< 1` regime on `constantHash rejectAll`, plus
asymptotic `ASIG` recovery and `0`-query preservation via `appendHashASIGForger`. -/
private theorem concrete_appendHash_asig_rejectAll :
    (constantHash rejectAll).ASIG ∧
      (∀ (adversary : ASIGForger) (n q : ℕ), WithinASIGQueries n q adversary →
        WithinASIGQueries n q (appendHashASIGForger encBits (fun _ => pure []) adversary)) ∧
      (∃ c₁ d₁ c₂ d₂ c₃ d₃ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
        ∀ (n : ℕ) (B : ASIGTimeQueryBudget) (adversary : ASIGForger),
          WithinASIGTimeAndQueries n B adversary →
          Game.succProbability (ProbComp.eval ((constantHash rejectAll).asigGame adversary n)) <
            1) := by
  have hS : Game.SuccWithin (fun A n => ProbComp.eval (rejectAll.asigGame A n))
      WithinASIGTimeAndQueries (fun _ _ => 0) := fun A n _ _ => by
    simp [asigGame, rejectAll, Game.succProbability]
  obtain ⟨c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, hle⟩ :=
    appendHash_asig_succWithin_timeAndQueries rejectAll encBits Decoder.bits (fun _ => encBits)
      (fun _ => pure []) (by ppt) (fun _ _ => []) constHash_polyTime hS
  refine ⟨appendHash_asig rejectAll encBits Decoder.bits (fun _ => encBits)
      (fun _ => pure []) (by ppt) (fun _ _ => []) constHash_polyTime asig_rejectAll,
    fun adversary n q hq => withinASIGQueries_appendHashASIGForger _ _ adversary hq,
    c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, fun n B adversary hA =>
      (hle n B adversary hA).trans_lt (by norm_num)⟩

/-- Concrete strong-binding finite-control transfer, birthday `< 1` regime, and asymptotic
strong-binding recovery from any collision-resistant hash family. -/
private theorem concrete_appendHash_strongBinding_transfers
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (qH : ℕ → ControlProfile → ℕ) (ℓ : ℕ → ℕ) (ε₀ : ℕ → ControlProfile → ℝ≥0)
    (hCR : Game.SuccWithin
      (collisionGameFor (fun m => ProbComp.eval (setupH m)) H (fun _ _ _ => true))
      (WithinCollisionControl encParam)
      (fun n B => ((qH n B).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ ℓ n + ε₀ n B))
    (hCR_asymp : CollisionResistantForOn encParam (fun m => ProbComp.eval (setupH m)) H
      (fun _ _ _ => true)) :
    (acceptAll.appendHash encParam decParam encDigest setupH hsetupH H hH).StrongBinding ∧
      ((4 : ℕ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 8 < 1 ∧
      ∃ kGlue sGlue cPrep dPrep cPost dPost : ℕ,
        1 ≤ cPrep ∧ 1 ≤ dPrep ∧ 1 ≤ cPost ∧ 1 ≤ dPost ∧
        ∀ (n : ℕ) (B : ControlProfile),
          ((qH n (appendHashSBControlProfile kGlue sGlue cPrep dPrep cPost dPost B)).choose 2 :
              ℝ≥0) / (2 : ℝ≥0) ^ ℓ n +
            ε₀ n (appendHashSBControlProfile kGlue sGlue cPrep dPrep cPost dPost B) < 1 →
          ∀ adversary : SBAdversary, WithinSBAdversaryControl n B adversary →
            Game.succProbability (ProbComp.eval
              ((acceptAll.appendHash encParam decParam encDigest setupH hsetupH H hH).sbAsigGame
                adversary n)) < 1 := by
  obtain ⟨kGlue, sGlue, cPrep, dPrep, cPost, dPost, hcP, hdP, hcQ, hdQ, hSB⟩ :=
    appendHash_strongBinding_controlWithin acceptAll encParam decParam encDigest setupH hsetupH H
      hH hCR
  exact ⟨appendHash_strongBinding acceptAll encParam decParam encDigest setupH hsetupH H hH
      hCR_asymp,
    by rw [div_lt_one (by norm_num)]; exact_mod_cast (by decide : Nat.choose 4 2 < 2 ^ 8),
    kGlue, sGlue, cPrep, dPrep, cPost, dPost, hcP, hdP, hcQ, hdQ,
    fun n B hlt adversary hA => (hSB n B adversary hA).trans_lt hlt⟩

/-- Concrete collision sharpness on `constantHash acceptAll`: `appendHashCollisionSBAdversary` is
strict PPT, qualifies inside `WithinSBAdversaryControl`, wins `sbAsigGame` with probability `1`,
and refutes any `< 1` `WithinSBAdversaryControl` `SuccWithin` bound. -/
private theorem concrete_appendHash_collision_sharpness :
    let A := appendHashCollisionSBAdversary encBits Decoder.bits (fun _ => encBits)
      (fun _ _ => ([] : List Bool)) [[]] [[]] [[]] [[true]] []
    IsPPTOn sbAsigInputEnc sbAsigOutputEnc A ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ∀ n, WithinSBAdversaryControl n B A) ∧
      Game.succProbability (ProbComp.eval ((constantHash acceptAll).sbAsigGame A 0)) = 1 ∧
      ¬ Game.SuccWithin (fun adv n => ProbComp.eval ((constantHash acceptAll).sbAsigGame adv n))
          WithinSBAdversaryControl (fun _ _ => (1 : ℝ≥0) / 2) := by
  dsimp only
  obtain ⟨B, hpoly, hB⟩ := exists_withinSBAdversaryControl_appendHashCollisionSBAdversary
    encBits Decoder.bits (fun _ => encBits) (fun _ _ => ([] : List Bool)) constHash_polyTime
    [[]] [[]] [[]] [[true]] []
  exact ⟨isPPT_appendHashCollisionSBAdversary encBits Decoder.bits (fun _ => encBits)
      (fun _ _ => ([] : List Bool)) constHash_polyTime _ _ _ _ _,
    ⟨B, hpoly, hB⟩,
    succProbability_sbAsigGame_appendHash_collision_eq_one acceptAll encBits Decoder.bits
      (fun _ => encBits) (fun _ => pure []) (by ppt) (fun _ _ => []) constHash_polyTime
      (by decide : (([[]], [[]]) : List (List Bool) × List (List Bool)) ≠ ([[]], [[true]]))
      rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl),
    not_succWithin_sbAsigGame_appendHash_of_collision acceptAll encBits Decoder.bits
      (fun _ => encBits) (fun _ => pure []) (by ppt) (fun _ _ => []) constHash_polyTime
      (n := 0) (by decide : (([[]], [[]]) : List (List Bool) × List (List Bool)) ≠ ([[]], [[true]]))
      rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) B (hB 0)
      (by norm_num)⟩

end CslibFrontierTests.Crypto.WordAggregateSignature
