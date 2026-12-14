/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LubyRackoff

/-!
# Concrete finite advantage bounds for three- and four-round Luby–Rackoff ciphers

This module supplies finite-level keyed advantage bounds for three- and four-round Luby–Rackoff
ciphers, building directly on `CslibFrontier/Crypto/Computational/LubyRackoff.lean`:

* Finite-level keyed advantage inequalities (`advantage_lubyRackoffCipher_le`,
  `advantage_lubyRackoff4Cipher_strongPRP_le`) relating `lubyRackoffCipher.prpRealGame` /
  `lubyRackoff4Cipher.strongPRPRealGame` directly to the multi-key PRF reductions and explicit
  birthday error terms (paired with `LubyRackoff.lean`'s `isQueryBounded_lubyRackoffAdversary`
  (`3 * q`) and `isQueryBounded_strongLubyRackoffAdversary` (`4 * q`)).

For asymptotic `PRP` and `StrongPRP` against uniform `IsOraclePPT` distinguishers and
external-query blowup certificates, see `CslibFrontier/Crypto/Computational/LubyRackoff.lean`.

## Main results

* `Cslib.Crypto.advantage_lubyRackoffCipher_le`,
  `Cslib.Crypto.advantage_lubyRackoff4Cipher_strongPRP_le`: finite-level keyed concrete hybrid
  bounds for `lubyRackoffCipher` and `lubyRackoff4Cipher`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 4.5, Theorem 4.9.
* [M. Luby, C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*][LubyRackoff1988].
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Finite hybrid inequalities -/

private theorem advantage_lubyRackoff_triangle {TargetAdv : Type*}
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (k : ℕ) (wrap : TargetAdv → MultiKeyDistinguisher k)
    (realGame idealGame : TargetAdv → ℕ → ProbComp Bool) (adversary : TargetAdv) (n : ℕ)
    {bd : ℝ≥0}
    (hrealEq : ProbComp.eval (realGame adversary n) =
      ProbComp.eval (prfMultiRealGame family k (wrap adversary) n))
    (hideal : Game.advantage (ProbComp.eval (prfMultiIdealGame k (wrap adversary) n))
      (ProbComp.eval (idealGame adversary n)) ≤ bd) :
    Game.advantage (ProbComp.eval (realGame adversary n)) (ProbComp.eval (idealGame adversary n)) ≤
      (∑ j ∈ Finset.range k,
        Game.advantage
          (ProbComp.eval (prfRealGame id family (prfMultiReduction family k j (wrap adversary)) n))
          (ProbComp.eval
            (prfIdealGame id id (prfMultiReduction family k j (wrap adversary)) n))) + bd := by
  have hreal : Game.advantage (ProbComp.eval (realGame adversary n))
      (ProbComp.eval (prfMultiIdealGame k (wrap adversary) n)) ≤
      ∑ j ∈ Finset.range k,
        Game.advantage
          (ProbComp.eval (prfRealGame id family (prfMultiReduction family k j (wrap adversary)) n))
          (ProbComp.eval
            (prfIdealGame id id (prfMultiReduction family k j (wrap adversary)) n)) := by
    rw [hrealEq]
    exact advantage_prfMultiRealGame_prfMultiIdealGame_le hlen (wrap adversary) n
  exact (Game.advantage_triangle _ _ _).trans (add_le_add hreal hideal)

/-- **Finite concrete three-round Luby–Rackoff PRP advantage bound**: for any length-preserving,
polynomial-time `family`, security level `n`, and `q`-query adversary, the PRP advantage of
`lubyRackoffCipher` is at most the sum of the three hybrid PRF advantages plus
`2 * q.choose 2 / 2^n + q.choose 2 / 4^n`. Each hybrid reduction makes at most `3 * q` queries. -/
theorem advantage_lubyRackoffCipher_le
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) {n q : ℕ} (hq : (adversary n []).IsQueryBounded q) :
    Game.advantage
        (ProbComp.eval ((lubyRackoffCipher family hpoly hlen).prpRealGame adversary n))
        (ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n)) ≤
      (∑ j ∈ Finset.range 3,
        Game.advantage
          (ProbComp.eval
            (prfRealGame id family (prfMultiReduction family 3 j (lubyRackoffAdversary adversary))
              n))
          (ProbComp.eval
            (prfIdealGame id id (prfMultiReduction family 3 j (lubyRackoffAdversary adversary))
              n))) +
      (2 * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) := by
  refine advantage_lubyRackoff_triangle hlen 3 lubyRackoffAdversary
    (lubyRackoffCipher family hpoly hlen).prpRealGame (prpIdealGame (fun n => 2 * n))
    adversary n (eval_prpRealGame_lubyRackoffCipher hpoly hlen adversary n) ?_
  simpa only [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_natCast, NNReal.coe_inv, NNReal.coe_pow] using
    advantage_lubyRackoffRandomRounds_prpIdealGame_le adversary n q hq

/-- **Finite concrete four-round Luby–Rackoff strong-PRP advantage bound**: for any
length-preserving, polynomial-time `family`, security level `n`, and `q`-query bidirectional
adversary, the strong-PRP advantage of `lubyRackoff4Cipher` is at most the sum of the four hybrid
PRF advantages plus `2 * q.choose 2 / 2^n + 2 * q.choose 2 / 4^n`. Each hybrid reduction makes at
most `4 * q` queries. -/
theorem advantage_lubyRackoff4Cipher_strongPRP_le
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : StrongPRPDistinguisher) {n q : ℕ} (hq : (adversary n []).IsQueryBounded q) :
    Game.advantage
        (ProbComp.eval ((lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame adversary n))
        (ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) adversary n)) ≤
      (∑ j ∈ Finset.range 4,
        Game.advantage
          (ProbComp.eval
            (prfRealGame id family
              (prfMultiReduction family 4 j (strongLubyRackoffAdversary adversary)) n))
          (ProbComp.eval
            (prfIdealGame id id
              (prfMultiReduction family 4 j (strongLubyRackoffAdversary adversary)) n))) +
      (2 * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        2 * (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) := by
  refine advantage_lubyRackoff_triangle hlen 4 strongLubyRackoffAdversary
    (lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame (strongPRPIdealGame (fun n => 2 * n))
    adversary n (eval_strongPRPRealGame_lubyRackoff4Cipher hpoly hlen adversary n) ?_
  simpa only [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_natCast, NNReal.coe_inv, NNReal.coe_pow] using
    advantage_lubyRackoff4RandomRounds_strongPRPIdealGame_le adversary n q hq

end Cslib.Crypto
