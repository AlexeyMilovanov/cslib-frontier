/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.OkamotoUchiyama.Security
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Tests for Okamoto–Uchiyama Key Generation and Security

Concrete executable `decide` checks, bounded Bertrand witness satisfiability for `hsize`, and the
assumption non-vacuity witness `not_pSubgroupHard_const` for
`CslibFrontier.Crypto.Computational.OkamotoUchiyama.KeyGen` and
`CslibFrontier.Crypto.Computational.OkamotoUchiyama.Security`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OkamotoUchiyamaSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.OkamotoUchiyama
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Executable Decision Checks -/

example :
    isValidBase 3 5 2 = true ∧
    isValidBase 3 5 17 = false ∧
    isValidBase 3 5 19 = false ∧
    isValidBase 5 7 2 = true := by decide

example :
    validMessages 0 (publicKeyOf 45 2 17) 0 2 = true ∧
    validMessages 0 (publicKeyOf 45 2 17) 3 0 = false := by decide

example :
    decrypt (secretKeyOf 3 2)
      (encNat (powMod 45 2 2 * powMod 45 (powMod 45 2 45) 7 % 45)) = encNat 2 := by
  decide

example :
    decrypt (secretKeyOf 5 2)
      (mulCiphertexts (publicKeyOf 175 2 (powMod 175 2 175))
        (encNat (powMod 175 2 2 * powMod 175 (powMod 175 2 175) 3 % 175))
        (encNat (powMod 175 2 1 * powMod 175 (powMod 175 2 175) 5 % 175))) = encNat 3 := by
  decide

example :
    extractPrimeP 3 15 = 3 ∧
    extractPrimeP 15 3 = 3 ∧
    extractPrimeP 5 35 = 5 := by decide

example :
    psEulerTest 45 17 3 15 = true ∧
    psEulerTest 45 17 3 14 = false ∧
    psEulerTest 45 19 3 15 = true ∧
    psEulerTest 45 2 3 15 = false := by decide

/-! ### Bounded Bertrand Prime Witness Satisfying `hsize` Unconditionally -/

/-- Unconditional Bertrand witness giving distinct odd primes `2 < p < q` with `2 ^ n < p`,
hence `n ≤ d.p.size`. -/
theorem exists_bounded_ouModulusDesc (n : ℕ) :
    ∃ d : ModulusDesc, n ≤ d.p.size := by
  let k := max 2 (2 ^ n)
  have hk_ne : k ≠ 0 := by omega
  obtain ⟨p, hp, hkp, _⟩ := Nat.exists_prime_lt_and_le_two_mul k hk_ne
  obtain ⟨q, hq, hpq, _⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hp2n : 2 ^ n < p := lt_of_le_of_lt (le_max_right 2 (2 ^ n)) hkp
  have hp_gt2 : 2 < p := lt_of_le_of_lt (le_max_left 2 (2 ^ n)) hkp
  have hq_gt2 : 2 < q := lt_trans hp_gt2 hpq
  exact ⟨⟨p, q, hp, hq, hpq.ne, hp_gt2, hq_gt2⟩, (Nat.lt_size.mpr hp2n.le).le⟩

/-- Noncomputable Bertrand modulus sampler witnessing joint satisfiability of `hsize`. -/
noncomputable def bertrandGen (n : ℕ) : ProbComp ModulusDesc :=
  pure (exists_bounded_ouModulusDesc n).choose

theorem size_bertrandGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (bertrandGen n)).support, n ≤ d.p.size := by
  intro d hd
  simp only [bertrandGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  exact (exists_bounded_ouModulusDesc n).choose_spec

/-- At `bertrandGen`, `PSubgroupHard` is the sole premise of `PSubgroupHard.indcpaOn`. -/
theorem bertrand_indcpaOn (hPS : PSubgroupHard fun n => ProbComp.eval (bertrandGen n)) :
    Encryption.INDCPAOn validMessages encNat (keyGenFromModulus bertrandGen) encrypt :=
  hPS.indcpaOn size_bertrandGen

/-! ### Non-Vacuity: `PSubgroupHard` Fails on Constant Modulus Distributions -/

/-- `PSubgroupHard` fails on any constant modulus distribution `fun _ => PMF.pure d` because
`PSubgroupHard.modulusFactoringHard` would make factoring `modulus d.p d.q` hard. -/
theorem not_pSubgroupHard_const (d : ModulusDesc) : ¬ PSubgroupHard (fun _ => PMF.pure d) := by
  intro h
  have hfac := h.modulusFactoringHard
  have hneg := hfac (fun _ _ => pure (d.p, d.p * d.q))
    (ComputableInPolyTime.const (d.p, d.p * d.q)).isPPTOn
  have hp1 : 1 < d.p := d.prime_p.one_lt
  have hq1 : 1 < d.q := d.prime_q.one_lt
  have hpq1 : 1 < d.p * d.q := by nlinarith
  have hmul : d.p * (d.p * d.q) = modulus d.p d.q := by
    unfold modulus
    ring
  have heval (n : ℕ) :
      modulusFactoringGame (fun k => (PMF.pure d).map fun d' => modulus d'.p d'.q)
        (fun _ _ => pure (d.p, d.p * d.q)) n = PMF.pure true := by
    simp [modulusFactoringGame, hp1, hpq1, hmul]
  simp only [heval] at hneg
  exact not_negligible_const (by simp [Game.succProbability]) hneg

end CslibFrontierTests.Crypto.OkamotoUchiyamaSecurity
