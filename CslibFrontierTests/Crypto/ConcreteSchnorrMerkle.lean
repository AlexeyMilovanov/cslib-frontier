/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete security tests for Schnorr ROM signatures

Ordinary-import client checks for `CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete`:
concrete 128-bit `schnorrConcreteError` check, the `q = 0` boundary case, and a concrete
`ComputesOracleInTime` constant word-forger instantiation on `d23` exercising
`PrimeOrderGroupFamily.exists_schnorrConcreteForkingReduction_of_computesOracleInTime`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteSchnorrMerkle

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM
open scoped NNReal

/-- Fixed Schnorr group description (`p = 23`, `q = 11`, `g = 2`) for concrete tests. -/
private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem width3_poly : ComputableInPolyTime (fun _ : ℕ => 3) encUnary encUnary := by
  fun_prop

private theorem width3_le_d23 (_ : ℕ) : 2 ^ 3 ≤ schnorrGroups.order d23 := by
  have hord : schnorrGroups.order d23 = 11 := rfl
  omega

-- Concrete 128-bit security parameter check: `n = 128`, `m = 128`, `q = 2^20`, `ε_DL = 2^(-256)`.
example : (schnorrConcreteError (2 ^ 20) 128 128 (1 / 2 ^ 256 : ℝ≥0) : ℝ) < 1 / 2 ^ 80 := by
  have hcoe : (schnorrConcreteError (2 ^ 20) 128 128 (1 / 2 ^ 256 : ℝ≥0) : ℝ) =
      √(1048577 * (1 / 2 ^ 256 : ℝ)) +
        ((3 * 2 ^ 20 + 1 : ℕ) : ℝ) / (2 ^ 128 : ℝ) +
        ((2 * (2 ^ 20) ^ 2 + 2 ^ 20 + 1 : ℕ) : ℝ) / (2 ^ 128 : ℝ) := by
    simp only [schnorrConcreteError, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat]
    push_cast
    norm_num
  have hsqrt : √(1048577 * (1 / 2 ^ 256 : ℝ)) ≤ 1 / 2 ^ 117 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · norm_num
  rw [hcoe]
  norm_num at hsqrt ⊢
  linarith

-- Boundary case `q = 0` (zero signing/hash queries): statistical error only `(1/2^n + 1/2^m)`.
example (n m : ℕ) :
    schnorrConcreteError 0 n m 0 = 1 / 2 ^ n + 1 / 2 ^ m := by
  simp [schnorrConcreteError]

-- Explicit `ComputesOracleInTime` constant word-forger instantiation on `d23`:
-- yields one fixed `(machine, C, D)` valid uniformly for all `n` and clocks `≥ 3` without
-- quantifier inversion.
private noncomputable def constEmptyWordForger :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun _ _ => pure ([], [])

example {pkLen : ℕ → ℕ}
    (hpk : ∀ n (u : schnorrGroups.Carrier d23), (schnorrGroups.encode d23 u).length ≤ pkLen n) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (C D : ℕ),
      ∀ n clock : ℕ, 3 ≤ clock →
        ComputesInTimeOn schnorrGroups.encDiscreteLogInput encBits
          (fun (n', d', pk') =>
            C * (n' + (schnorrGroups.encDesc d').length + pk'.length + clock + 0 + pkLen n + 1) ^ D)
          (fun (n', d', pk') =>
            schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock 0 (pkLen n)
              n' (d', pk')) ∧
        IsPPTOn schnorrGroups.encDiscreteLogInput encBits
          (fun input =>
            schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock 0 (pkLen n)
              input.1 input.2) ∧
        Game.succProbability (wordEufCmaGame (encBitString 3)
            (schnorrGroups.schnorrNativeROMScheme n d23 3) (constEmptyWordForger n)) ≤
          schnorrConcreteError 0 n 3 (Game.succProbability
            (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23)
              (schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock 0
                (pkLen n)) n)) := by
  have hconst := computableInTimeAndSpace_almostConstTime
    (encIn := encProd encUnary encBits) (encOut := encProd encBits encBits)
    (fun _ : ℕ × List Bool => ([], [])) ∅ (encProd encBits encBits ([], [])) (fun _ _ => rfl)
  have hlen : almostConstTime (encProd encUnary encBits) (encProd encBits encBits)
      (fun _ : ℕ × List Bool => ([], [])) ∅ (encProd encBits encBits ([], [])) = 3 := by
    simp [almostConstTime, encProd_apply, delimit, encBits_apply]
  have hcomp : ComputesOracleInTime (encProd encBits encBits) (fun _ _ => 3)
      constEmptyWordForger := by
    refine ((hconst.computesOracleInTimeOn).mono fun _ => by rw [hlen]).congr
      (fun _ _ _ _ => rfl)
  have hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n →
      (constEmptyWordForger n pk).IsQueryBounded 0 := fun _ _ _ => by
    dsimp [constEmptyWordForger]
    exact OracleComp.IsCostBounded.pure _ 0
  obtain ⟨k, Control, hfin, machine, C, D, hred⟩ :=
    schnorrGroups.exists_schnorrConcreteForkingReduction_of_computesOracleInTime
      width3_poly width3_le_d23 hpk hcomp hq
  exact ⟨k, Control, hfin, machine, C, D, fun n clock hclock => hred n clock fun _ _ => hclock⟩

end CslibFrontierTests.Crypto.ConcreteSchnorrMerkle
