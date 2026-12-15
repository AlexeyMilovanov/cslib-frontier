/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.GMW.RabinOT
import CslibFrontier.Crypto.Protocols.MPC.RabinOT.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.QueryCount.Uniform

/-!
# Concrete `< 1` Regime and Non-Vacuity Witnesses for MPC over Rabin OT

External-module concrete `< 1` regime, exact Rabin-OT call-count, and non-vacuity witnesses for
`CslibFrontier.Crypto.Protocols.MPC.RabinOT.ToOT`,
`CslibFrontier.Crypto.Protocols.MPC.RabinOT.Concrete`, and
`CslibFrontier.Crypto.Protocols.MPC.GMW.RabinOT` (no `import all`):

1. **Crépeau's OT-from-Rabin-OT reduction (`CrepeauRabinOT`):** at `k = 18` (`54` Rabin transfers),
   `2 * Real.exp (-18 / 6) < 1`, so every coalition's distinguishing advantage and the output error
   are strictly below `1`.
2. **Fixed-circuit statistical semi-honest GMW over Rabin OT (`GMWRabinOT`):** at `k = 36` (`972`
   Rabin-OT calls) on the deterministic 2-party AND circuit `twoPartyAndCircuit`, the
   distinguishing advantage is strictly below `1`, plus a non-vacuity witness for the randomized
   2-party coin-AND circuit `twoPartyMaskCircuit` against coalition `{0}`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCRabinOT

section CrepeauRabinOT

open Cslib Cslib.Crypto.Protocols.MPC

/-- Non-trivial regime witness for `RabinOT.ToOT`: at `k = 18` (`54` Rabin transfers),
`2 * exp (-3) < 1`, so every coalition's distinguishing advantage and the output error are
strictly below `1`. -/
example (I : Finset (Fin 2)) (x : (s : Fin 2) → (otSpec Bool).Query () s)
    (D : ((i : I) → PartyView ((otSpec Bool).Query ()) (CrepeauCoins 18)
      (crepeauOTSchedule 18) i) × ((i : Fin 2) → (otSpec Bool).Answer () i) → ProbComp Bool) :
    (semiHonestAdvantage (crepeauOTProtocol 18) rabinOTWorld (otWorld Bool ()) I
        (crepeauOTSim 18 I) x D : ℝ) < 1 ∧
      (((crepeauOTProtocol 18).evalWith rabinOTWorld x).toOuterMeasure
        {r | r.2 ≠ otOutputs x}).toReal < 1 ∧
      (crepeauOTSchedule 18).oracleRounds = 54 := by
  have hlt : 2 * Real.exp (-((18 : ℕ) : ℝ) / 6) < 1 := by
    have h3 : (3 : ℝ) + 1 < Real.exp 3 := Real.add_one_lt_exp (by norm_num)
    have he : Real.exp (-((18 : ℕ) : ℝ) / 6) = (Real.exp 3)⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [he, mul_inv_lt_iff₀ (Real.exp_pos 3)]
    linarith
  exact ⟨(semiHonestAdvantage_crepeauOT_le 18 I x D).trans_lt hlt,
    (crepeauOT_output_error_le 18 x).trans_lt hlt,
    oracleRounds_crepeauOTSchedule 18⟩

end CrepeauRabinOT

section GMWRabinOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.Circuits

/-- Concrete 2-party Boolean AND circuit (`m = 2, n = 1, out = 1`). -/
private def twoPartyAndCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun j => Wire.input j⟩
  outputs := fun _ => Wire.gate 0

/-- Concrete randomized 2-party circuit (`m = 2, coins = 1, n = 1, out = 1`): `x 0 0 && r`. -/
private def twoPartyMaskCircuit : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) where
  size := 1
  program := Program.empty.gate
    ⟨Boolean.Op.and,
      Fin.cases (Wire.input (⟨0, by decide⟩ : Fin (2 * 1 + 1)))
        (fun _ => Wire.input (⟨2, by decide⟩ : Fin (2 * 1 + 1)))⟩
  outputs := fun _ => Wire.gate 0

/-- Concrete non-trivial `< 1` regime and exact Rabin-OT call count for the deterministic 2-party
AND circuit at `k = 36`: `gmwOT12Schedule` makes `9` bit-OT calls, `gmwRabinOTSchedule` makes
`3 * 36 * 9 = 972` Rabin-OT calls, and the distinguishing advantage is strictly below `1` against
every coalition `I`, input pair `x`, and unbounded distinguisher `D`. -/
example (I : Finset (Fin 2)) (x : (i : Fin 2) → BitString 1)
    (D : ((i : I) → PartyView (fun _ => BitString 1)
      (Schedule.ComposedCoins (fun _ => CrepeauCoins 36) _
        (gmwOT12Schedule 2 1 1 twoPartyAndCircuit))
      (gmwRabinOTSchedule 2 1 1 36 twoPartyAndCircuit) i) × ((i : Fin 2) → BitString 1) →
      ProbComp Bool) :
    (semiHonestAdvantage (gmwRabinOTProtocol 2 1 1 36 twoPartyAndCircuit) rabinOTWorld
        (Functionality.ofDeterministic (circuitFunctionality 2 1 1 twoPartyAndCircuit)) I
        (gmwRabinOTSim 2 1 1 36 twoPartyAndCircuit I) x D : ℝ) < 1 ∧
      (gmwRabinOTSchedule 2 1 1 36 twoPartyAndCircuit).oracleRounds = 972 := by
  have hot : (gmwOT12Schedule 2 1 1 twoPartyAndCircuit).oracleRounds = 9 := by
    rw [oracleRounds_gmwOT12Schedule]
    rfl
  have hlt : (9 : ℝ) * (2 * Real.exp (-((36 : ℕ) : ℝ) / 6)) < 1 := by
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h6 : (27 : ℝ) < Real.exp 6 := by
      have hpow : (Real.exp 2) ^ 3 = Real.exp 6 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      nlinarith [sq_nonneg (Real.exp 2 - 3), Real.exp_pos 2]
    have he : Real.exp (-((36 : ℕ) : ℝ) / 6) = (Real.exp 6)⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [he, ← mul_assoc, mul_inv_lt_iff₀ (Real.exp_pos 6)]
    linarith
  refine ⟨(semiHonestAdvantage_gmwRabinOT_le 2 1 1 36 twoPartyAndCircuit I x D).trans_lt ?_, ?_⟩
  · simpa only [hot, Nat.cast_ofNat] using hlt
  · rw [oracleRounds_gmwRabinOTSchedule, hot]

/-- Non-vacuity witness for the randomized 2-party coin-AND circuit against the proper coalition
`{0}`. -/
example (x : ℕ → (i : Fin 2) → BitString 1)
    (D : (k : ℕ) → ((i : ({0} : Finset (Fin 2))) → PartyView (fun _ => BitString 1)
      (Schedule.ComposedCoins (fun _ => CrepeauCoins k) _
        (gmwOT12Schedule 2 (1 + 1) 1 (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1))))
      (gmwRabinOTSchedule 2 (1 + 1) 1 k
        (twoPartyMaskCircuit.comp (xorPreludeCircuit 2 1 1))) i) ×
      ((i : Fin 2) → BitString 1) → ProbComp Bool) :
    Negligible fun k =>
      semiHonestAdvantage (gmwRabinOTRandomizedProtocol 2 1 1 1 k twoPartyMaskCircuit) rabinOTWorld
        (randomizedCircuitFunctionality 2 1 1 1 twoPartyMaskCircuit) {0}
        (gmwRabinOTRandomizedSim 2 1 1 1 k twoPartyMaskCircuit {0}) (x k) (D k) :=
  negligible_semiHonestAdvantage_gmwRabinOTRandomized 2 1 1 1 twoPartyMaskCircuit {0}
    (by decide) x D

end GMWRabinOT

section ConcreteRabinOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped NNReal

/-- Client sampling budget witness (`biasedRationalRabinOTWorld`): `1` private coin draw plus `1`
Rabin-OT query runs in at most `2` uniform sampling queries. -/
example (b : Bool) :
    (ProbOracleComp.run
      (do
        let c ← ProbOracleComp.sample (ProbComp.uniform Bool)
        let ans ← ProbOracleComp.query (spec := rabinOTSpec.toOracleSpec)
          ⟨(), rabinQuery (xor b c)⟩
        return ans 1)
      fun r => biasedRationalRabinOTWorld 1 2 r.1 r.2).IsQueryBounded 2 := by
  refine isQueryBounded_run_biasedRabinOTWorld (c := 1) (q := 1) 1 2 ?_ ?_
  · rw [ProbOracleComp.sample_eq_liftLeft]
    have h1 : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
        (OracleComp.liftLeft (spec₂ := rabinOTSpec.toOracleSpec) (ProbComp.uniform Bool)) 1 :=
      OracleComp.IsCostBounded.liftLeft
        ((ProbComp.isCostBounded_uniform_iff (fun _ => 1) Bool 1).mpr le_rfl) fun _ => le_rfl
    refine (h1.bind fun c =>
      (OracleComp.IsCostBounded.query (Sum.inr ⟨(), rabinQuery (xor b c)⟩)).bind
        fun _ => .pure _ 0).mono ?_
    simp
  · refine ((ProbOracleComp.isCostBounded_sample (spec := rabinOTSpec.toOracleSpec)
      (fun _ => 1) (ProbComp.uniform Bool)).bind fun c =>
      (OracleComp.IsCostBounded.query (Sum.inr ⟨(), rabinQuery (xor b c)⟩)).bind
        fun _ => .pure _ 0).mono ?_
    simp

/-- Intrinsic Rabin-OT unpredictability and `< 3 / 4` + channel-bias sharpness over
`Within := fun _ _ _ => True`. -/
example (b : ℕ → Bool) :
    Game.SuccWithin (rabinErasureGuessGame rabinOTWorld b) (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      Game.SuccWithin (rabinSenderBitGuessGame rabinOTWorld) (fun _ (_ : Unit) _ => True)
        (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (rabinSenderBitGuessGame rabinOTWorld) (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (rabinSenderBitGuessGame (biasedRationalRabinOTWorld 1 1))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) :=
  ⟨rabinErasureGuess_succWithin b _, rabinSenderBitGuess_succWithin _,
    not_rabinSenderBitGuess_succWithin_of_lt _ (n₀ := 0) (r₀ := ()) trivial (by norm_num),
    not_rabinSenderBitGuess_biased_one_succWithin_of_lt _ (n₀ := 0) (r₀ := ()) trivial
      (by norm_num)⟩

/-- At `k = 24` (`144` Rabin-OT calls), `crepeauRoundtripProtocol 24` has distinguishing advantage
strictly below `1` against all distinguishers, and `crepeauOTProtocol 24` over a `0.1%` biased
Rabin channel `biasedRationalRabinOTWorld 501 1000` also stays in the `< 1` regime. -/
example (I : Finset (Fin 2)) (xR : (n : ℕ) → (i : Fin 2) → rabinOTSpec.Query () i)
    (xO : (n : ℕ) → (s : Fin 2) → (otSpec Bool).Query () s)
    (DR : (n : ℕ) → JointDistinguisher
      (Schedule.compose (fun _ => crepeauOTSchedule 24) (seqBatchOTSchedule 2 Bool))
      (rabinOTSpec.Query ())
      (Schedule.ComposedCoins (fun _ => CrepeauCoins 24) RabinOTCoins
        (seqBatchOTSchedule 2 Bool))
      (rabinOTSpec.Answer ()) I)
    (DO : (n : ℕ) → JointDistinguisher (crepeauOTSchedule 24) ((otSpec Bool).Query ())
      (CrepeauCoins 24) ((otSpec Bool).Answer ()) I) :
    Game.advantage
        (jointIdealGame rabinOTFunctionality I (crepeauRoundtripSim 24 I) (xR 0) (DR 0) 0)
        (jointRealGame (crepeauRoundtripProtocol 24) rabinOTWorld I (xR 0) (DR 0) 0) < 1 ∧
      Game.advantage
        (jointIdealGame (otWorld Bool ()) I (crepeauOTSim 24 I) (xO 0) (DO 0) 0)
        (jointRealGame (crepeauOTProtocol 24) (biasedRationalRabinOTWorld 501 1000) I
          (xO 0) (DO 0) 0) < 1 ∧
      (Schedule.compose (fun _ => crepeauOTSchedule 24) (seqBatchOTSchedule 2 Bool)).oracleRounds =
        144 := by
  have hexp : Real.exp 4 > 16 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
    have h4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  have hneg : Real.exp (-((24 : ℕ) : ℝ) / 6) < 1 / 16 := by
    have h4 : Real.exp (-((24 : ℕ) : ℝ) / 6) = (Real.exp 4)⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [h4]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have h1 : (2 * Real.toNNReal (2 * Real.exp (-((24 : ℕ) : ℝ) / 6))) < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one,
      Real.coe_toNNReal _ (by positivity)]
    linarith
  have h2 :
      Real.toNNReal (2 * Real.exp (-((24 : ℕ) : ℝ) / 6)) +
        (3 * (24 : ℕ) : ℝ≥0) *
          ⟨|((min (501 : ℕ) 1000 : ℕ) : ℝ) / (1000 : ℕ) - 1 / 2|, abs_nonneg _⟩ < 1 := by
    have h2_coe :
        ((Real.toNNReal (2 * Real.exp (-((24 : ℕ) : ℝ) / 6)) +
            (3 * (24 : ℕ) : ℝ≥0) *
              ⟨|((min (501 : ℕ) 1000 : ℕ) : ℝ) / (1000 : ℕ) - 1 / 2|, abs_nonneg _⟩ : ℝ≥0) :
            ℝ) =
          2 * Real.exp (-((24 : ℕ) : ℝ) / 6) +
            (3 * (24 : ℝ)) * |(min (501 : ℕ) 1000 : ℕ) / (1000 : ℝ) - 1 / 2| := by
      push_cast
      rw [Real.coe_toNNReal _ (by positivity)]
      rfl
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, h2_coe]
    norm_num at *
    linarith
  refine ⟨(crepeauRoundtrip_indistinguishableWithin (fun _ => 24) I xR
      (fun _ (_ : Unit) _ => True) 0 () DR trivial).trans_lt h1,
    (crepeauOT_indistinguishableWithin_biased (fun _ => 24) (fun _ => 501) (fun _ => 1000)
      I xO (fun _ (_ : Unit) _ => True) 0 () DO trivial).trans_lt h2, ?_⟩
  simp

/-- No simulator achieves `< 1 / 2` error for `otToRabinNoCoinsProtocol`. -/
example :
    ¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator (seqBatchOTSchedule 1 (Option Bool))
        (rabinOTSpec.Query ()) RabinOTCoins (rabinOTSpec.Answer ()) I),
      ∀ I x, Game.IndistinguishableWithin
        (jointIdealGame rabinOTFunctionality I (S I) x)
        (jointRealGame otToRabinNoCoinsProtocol (otWorld (Option Bool)) I x)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_indistinguishableWithin_otToRabinNoCoins (fun _ _ (_ : Unit) _ => True) (n₀ := 0) (r₀ := ())
    trivial (by norm_num)

end ConcreteRabinOT

end CslibFrontierTests.Crypto.MPCRabinOT
