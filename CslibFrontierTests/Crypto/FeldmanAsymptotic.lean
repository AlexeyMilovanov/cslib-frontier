/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman.Asymptotic

/-!
# Tests for Asymptotic Word-Level Feldman VSS Security

Concrete instantiation on `Cslib.Crypto.schnorrGroups` (`p = 23`, `q = 11`, `g = 2`, threshold `2`,
coalition nodes `[1, 2]`), jointly witnessing polynomial-time parameter/coalition maps, coalition
validity, typed-to-word view faithfulness (`realWordView_eq_commit_share`), strict-PPT simulator
and reduction certificates (`isPPTOn_simViewWord`, `isPPTOn_recoveryToDLWord`), `2⁻ⁿ`-closeness at
secret `7`, and the concrete secret-recovery game bound, plus negative coalition-size (`[1, 2, 3]`
for threshold `2`) and zero-node (`[0]`) boundary checks, using plain module imports (no
`import all`).
-/

set_option linter.privateModule false

open scoped ENNReal NNReal
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman

private def schnorr23 : schnorrGroups.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

/-- Unconditional non-vacuity witness on `schnorrGroups` (`p = 23, q = 11, g = 2`, threshold `2`,
coalition `[1, 2]`, secret `7`), including `isPPTOn_simViewWord`,
`closeTo_realWordViewDist_simViewWord`, `isPPTOn_recoveryToDLWord`, and
`succProbability_secretRecoveryGame_le`. -/
example :
    schnorrGroups.order schnorr23 = 11 ∧
    ComputableInPolyTime (fun _ : schnorrGroups.Desc => 2) schnorrGroups.encDesc encUnary ∧
    ComputableInPolyTime (fun _ : schnorrGroups.Desc => ([1, 2] : List ℕ))
      schnorrGroups.encDesc (encList encNat) ∧
    (∀ d' ∈ (PMF.pure schnorr23 : PMF schnorrGroups.Desc).support,
      ([1, 2] : List ℕ).length ≤ 2 ∧
        ∀ x ∈ ([1, 2] : List ℕ), (x : ZMod (schnorrGroups.order d')) ≠ 0) ∧
    ((1 : ZMod (schnorrGroups.order schnorr23)) ≠ 2) ∧
    IsPPTOn schnorrGroups.encDiscreteLogInput encWordView (fun inp =>
      simViewWord schnorrGroups (fun _ => 2) (fun _ => [1, 2]) inp.1 inp.2.1 inp.2.2) ∧
    (∀ n, CloseTo (realWordViewDist schnorrGroups schnorr23 2 [1, 2] 7)
      (ProbComp.eval (simViewWord schnorrGroups (fun _ => 2) (fun _ => [1, 2]) n schnorr23
        (schnorrGroups.encode schnorr23 ((7 : ZMod (schnorrGroups.order schnorr23)) •
          schnorrGroups.generator schnorr23))))
      ((2 : ℝ≥0∞)⁻¹ ^ n)) ∧
    IsPPTOn schnorrGroups.encDiscreteLogInput encBits (fun inp =>
      recoveryToDLWord schnorrGroups (fun _ => 2) (fun _ => [1, 2])
        (fun _ _ => pure (7 : ℕ).bits) inp.1 inp.2) ∧
    (∀ n, Game.succProbability (secretRecoveryGame schnorrGroups (fun _ => PMF.pure schnorr23)
        (fun _ => 2) (fun _ => [1, 2]) (fun _ _ => pure (7 : ℕ).bits) n) ≤
      Game.succProbability (schnorrGroups.discreteLogGame (fun _ => PMF.pure schnorr23)
        (recoveryToDLWord schnorrGroups (fun _ => 2) (fun _ => [1, 2])
          (fun _ _ => pure (7 : ℕ).bits)) n) + (2 : ℝ≥0)⁻¹ ^ n) := by
  have hvalid : ∀ d' ∈ (PMF.pure schnorr23 : PMF schnorrGroups.Desc).support,
      ([1, 2] : List ℕ).length ≤ 2 ∧
        ∀ x ∈ ([1, 2] : List ℕ), (x : ZMod (schnorrGroups.order d')) ≠ 0 := by
    intro d' hd'
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd'
    subst hd'
    refine ⟨by decide, fun x hx => ?_⟩
    change (x : ZMod 11) ≠ 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  have hA : IsPPTOn (encAdvInput schnorrGroups) encBits
      (fun _ => (pure (7 : ℕ).bits : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const (7 : ℕ).bits).isPPTOn
  refine ⟨rfl, .const 2, .const _, hvalid, ?_, ?_, fun n => ?_, ?_, fun n => ?_⟩
  · change (1 : ZMod 11) ≠ 2
    decide
  · exact isPPTOn_simViewWord schnorrGroups (threshold := fun _ => 2)
      (coalition := fun _ => [1, 2]) (.const 2) (.const _)
  · exact closeTo_realWordViewDist_simViewWord schnorrGroups (fun _ => 2) (fun _ => [1, 2]) n
      schnorr23 (by decide) (hvalid schnorr23 (by simp)).2 7
  · exact isPPTOn_recoveryToDLWord schnorrGroups (.const 2) (.const _) hA
  · exact succProbability_secretRecoveryGame_le schnorrGroups (fun _ => PMF.pure schnorr23)
      (fun _ => 2) (fun _ => [1, 2]) (fun _ _ => pure (7 : ℕ).bits) n hvalid

/-- Typed-to-word view faithfulness witness (`realWordView_eq_commit_share`) on `schnorr23`. -/
example :
    ∃ (params : Shamir.Params (ZMod (schnorrGroups.order schnorr23)) (Fin 3)),
      params.threshold = 2 ∧
      ∀ (s : ZMod (schnorrGroups.order schnorr23)) (r : Shamir.Randomness params),
        realWordView schnorrGroups schnorr23 params.threshold [1, 2] s r =
          { commitments := List.ofFn fun j =>
              schnorrGroups.encode schnorr23
                (commit params (schnorrGroups.generator schnorr23) r s j)
            shares := ([0, 1] : List (Fin 3)).map fun i =>
              { node := (params.point i).val, value := (Shamir.share params r s i).val } } := by
  let params11 : Shamir.Params (ZMod 11) (Fin 3) := {
    threshold := 2
    threshold_lt_card := by decide
    point := fun i => ((i.val + 1 : ℕ) : ZMod 11)
    point_injective := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
    point_nonzero := by
      intro i
      fin_cases i <;> decide
  }
  have hpts : ([0, 1] : List (Fin 3)).map (fun i => (params11.point i).val) = [1, 2] := by decide
  refine ⟨params11, rfl, fun s r => ?_⟩
  rw [← hpts]
  exact realWordView_eq_commit_share schnorrGroups schnorr23 params11 [0, 1] s r

/-- Negative coalition-size boundary: for threshold `2`, a coalition of size `3 > 2` (`[1, 2, 3]`)
linearly recovers every secret `s` via Lagrange combination `3·y₁ - 3·y₂ + y₃ = s` for all tail
randomness `r`, so the precondition `xs.length ≤ threshold d` is necessary. -/
example (s : ZMod (schnorrGroups.order schnorr23))
    (r : Fin 2 → ZMod (schnorrGroups.order schnorr23)) :
    let sh := (realWordView schnorrGroups schnorr23 2 [1, 2, 3] s r).shares
    3 * ((sh.getD 0 ⟨0, 0⟩).value : ZMod (schnorrGroups.order schnorr23)) -
      3 * ((sh.getD 1 ⟨0, 0⟩).value : ZMod (schnorrGroups.order schnorr23)) +
      ((sh.getD 2 ⟨0, 0⟩).value : ZMod (schnorrGroups.order schnorr23)) = s := by
  simp only [realWordView, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    ZMod.natCast_zmod_val, Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.cast_ofNat,
    pow_zero, mul_one]
  ring

/-- Negative zero-node boundary: node `x = 0` directly exposes the secret `s` in `realWordView`
for any tail randomness `r`, so the nonzero-node precondition `∀ x ∈ xs, (x : ZMod q) ≠ 0` is
necessary. -/
example (s : ZMod (schnorrGroups.order schnorr23))
    (r : Fin 2 → ZMod (schnorrGroups.order schnorr23)) :
    (realWordView schnorrGroups schnorr23 2 [0] s r).shares = [{ node := 0, value := s.val }] := by
  simp [realWordView, Fin.sum_univ_succ]
