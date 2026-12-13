/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.SchnorrNIZK.PoK
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Tests for computational Schnorr NIZK proofs of knowledge under discrete log

An ordinary `module` client of `CslibFrontier.Crypto.Computational.SchnorrNIZK.PoK`:

1. **Injective word-pair hash routing (`parseHashWord`)**: exercises canonical pair decoding,
   malformed-word isolation, and non-collision between malformed and encoded queries.
2. **Verifier boundary (`schnorrNIZKWordSigma`)**: confirms that a valid transcript is accepted,
   a bad response is rejected, and a malformed `(false, w)` tag can never satisfy
   `(F.schnorrNIZKWordSigma d m).verify`.
3. **Forking resolver (`schnorrForkResolve`)**: checks table-hit, cache-miss bank-consume,
   bad-response rejection, and programmed-entry rejection over the order-`11` Schnorr group `d23`.
4. **Certified asymptotic clients (`DiscreteLog.negligible_wordNIZKPokGame`)**: certifies an
   adaptive, input-reading, parameter-growing `IsOraclePPT` native prover `nativeProver` and
   applies the discrete-log reduction over Schnorr groups and unconditionally parametrized Bertrand
   primes in `primeFields`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.SchnorrNIZK

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups

/-! ### 1. Hash-word routing and tag rejection -/

example :
    parseHashWord (encProd encBits encBits ([true, false], [true, true])) =
      ([true, false], (true, [true, true])) := by
  decide

example : parseHashWord (encProd encBits encBits ([], [])) = ([], (true, [])) := by
  decide

example : parseHashWord [true] = ([], (false, [true])) := by
  decide

example : parseHashWord [] = ([], (false, [])) := by
  decide

example :
    parseHashWord [true] ≠ parseHashWord (encProd encBits encBits ([], [true])) := by
  decide

example (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (pk w z : List Bool) (c : BitString m) :
    (F.schnorrNIZKWordSigma d m).verify pk (false, w) c z = false := by
  simp [schnorrNIZKWordSigma]

/-! ### 2. Native NIZK resolver and verifier boundary over `d23` -/

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def testPk : List Bool := Nat.bits 8

private def testCommit : List Bool := Nat.bits 9

private def testChallenge : List Bool := [true, false, true]

private def testResponse : List Bool := Nat.bits 9

-- Valid and invalid transcript instances on `schnorrNIZKWordSigma`.
example :
    schnorrGroups.encodeSchnorrVerify d23 testPk testCommit testChallenge testResponse = true ∧
      schnorrGroups.encodeSchnorrVerify d23 testPk testCommit testChallenge (Nat.bits 4) =
        false := by
  decide

-- Cached table entry with tag `1` verifies and returns `(1, challenge, response)`.
example :
    schnorrGroups.schnorrForkResolve d23 testPk [testChallenge, [false, false, false]]
      (encProd encBits encBits (testPk, testCommit)) testCommit testResponse true
      { table := [⟨encProd encBits encBits (testPk, testCommit), testChallenge, 1⟩],
        log := [], count := 1, used := 1 } =
      (1, testChallenge, testResponse) := by
  decide

-- Cache miss draws `answers[0]`, verifies, and returns tag `1`.
example :
    schnorrGroups.schnorrForkResolve d23 testPk [testChallenge]
      (encProd encBits encBits (testPk, testCommit)) testCommit testResponse true
      { table := [], log := [], count := 0, used := 0 } =
      (1, testChallenge, testResponse) := by
  decide

-- Bad response `Nat.bits 4` fails verification and returns tag `0`.
example :
    schnorrGroups.schnorrForkResolve d23 testPk [testChallenge]
      (encProd encBits encBits (testPk, testCommit)) testCommit (Nat.bits 4) true
      { table := [], log := [], count := 0, used := 0 } =
      (0, testChallenge, Nat.bits 4) := by
  decide

-- Simulated/programmed entry (`tag = 0`) cannot yield a forkable positive index.
example :
    schnorrGroups.schnorrForkResolve d23 testPk [testChallenge]
      (encProd encBits encBits (testPk, testCommit)) testCommit testResponse true
      { table := [⟨encProd encBits encBits (testPk, testCommit), testChallenge, 0⟩],
        log := [], count := 0, used := 1 } =
      (0, testChallenge, testResponse) := by
  decide

/-! ### 3. Concrete adaptive, input-reading PPT prover and discrete-log clients -/

/-- An adaptive, input-reading native NIZK prover that queries the oracle on
`encProd encBits encBits (pk, pk.reverse)`, reads the first `n` challenge bits, and returns
`(pk.reverse, challenge ++ pk)`. -/
private def nativeProver (n : ℕ) (pk : List Bool) :
    FunctionOracleComp Unit (List Bool × List Bool) := do
  let commit := pk.reverse
  let ch ← List.take n <$> ProbOracleComp.query ((), encProd encBits encBits (pk, commit))
  return (commit, ch ++ pk)

private theorem isOraclePPT_nativeProver :
    IsOraclePPT (encProd encBits encBits) nativeProver := by
  unfold IsOraclePPT nativeProver
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  fun_prop

-- Check that `nativeProver` reads `pk` and grows its output with `(n, pk)`.
example (n : ℕ) (pk : List Bool) :
    ProbOracleComp.runWith (fun _ st => PMF.pure (List.replicate n true, st))
      (nativeProver n pk) () =
      PMF.pure ((pk.reverse, List.replicate n true ++ pk), ()) := by
  simp [nativeProver, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]

example (description : ℕ → schnorrGroups.Desc)
    (hdescription : PolynomiallyBounded fun n => (schnorrGroups.encDesc (description n)).length)
    (hwq : ∀ n, 2 ^ n ≤ schnorrGroups.order (description n))
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => Game.succProbability
      (schnorrGroups.wordNIZKPokGame n (description n) n (nativeProver n)) :=
  hDL.negligible_wordNIZKPokGame hdescription (by fun_prop) hwq negligible_one_div_two_pow
    nativeProver isOraclePPT_nativeProver

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bertrandPrime (n : ℕ) : primeFields.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem two_pow_le_order_bertrandPrime (n : ℕ) :
    2 ^ n ≤ primeFields.order (bertrandPrime n) :=
  (exists_bertrandPrime n).choose_spec.2.1.le

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (primeFields.encDesc (bertrandPrime n)).length := by
  refine PolynomiallyBounded.of_forall_le 2 1 fun n => ?_
  change (exists_bertrandPrime n).choose.bits.length ≤ _
  have hle := (exists_bertrandPrime n).choose_spec.2.2
  have hsize : (exists_bertrandPrime n).choose.size ≤ n + 2 := by
    apply Nat.size_le.mpr
    have hpos := Nat.two_pow_pos n
    rw [pow_succ, pow_succ]
    omega
  rw [Nat.size_eq_bits_len, pow_one]
  omega

example (hDL : primeFields.DiscreteLog fun n => PMF.pure (bertrandPrime n)) :
    Negligible fun n => Game.succProbability
      (primeFields.wordNIZKPokGame n (bertrandPrime n) n (nativeProver n)) :=
  hDL.negligible_wordNIZKPokGame polynomiallyBounded_bertrandPrime (by fun_prop)
    two_pow_le_order_bertrandPrime negligible_one_div_two_pow
    nativeProver isOraclePPT_nativeProver

end CslibFrontierTests.Crypto.SchnorrNIZK
