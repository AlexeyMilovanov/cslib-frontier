/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Factoring.LinearRelation
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Crypto.Computational.DiscreteLog.GroupHash
import CslibFrontier.Crypto.Computational.DiscreteLog.PohligHellman
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.Factoring.PollardRho

/-!
# Group Cryptanalysis and Factoring Linear-Relation Tests

Consolidated concrete tests for group cryptanalysis algorithms and factoring linear relations.
-/

set_option linter.privateModule false

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.FactoringLinearRelation

open Cslib.Crypto

private def challengeN : ℕ :=
  ((((720062263 * 10 ^ 60 +
  747350425279564435525583738338084451473999841826653057981916) * 10 ^ 60 +
  355690188337790423408664187663938485175264994017897083524079) * 10 ^ 60 +
  135686877441155132015188279331812309091996246361896836573643) * 10 ^ 60 +
  119174094961348524639707885238799396839230364676670221627018) * 10 ^ 60 +
  353299443241192173812729276147530748597302192751375739387929

private def challengeP : ℕ :=
  (21909849592475533092273988531583955 * 10 ^ 60 +
  898982176093344929030099423584127212078126150044721102570957) * 10 ^ 60 +
  812665127475051465088833555993294644190955293613411658629209

private def challengeQ : ℕ :=
  (32864774388713299638410982797375933 * 10 ^ 60 +
  848473264140017393545149135376190818117189240035825816494954) * 10 ^ 60 +
  711821626076210364113848440012285863311027426121370050758081

private def rsa15251 : RSADesc :=
  { p := 101, q := 151, e := 7, d := 2143, hp := by norm_num, hq := by norm_num, hpq := by decide,
    he := by decide, hed := by decide }

/-- Concrete `(a, b) = (3, 2)` factorization of `101 * 151 = 15251`, checked by evaluation. -/
example : fermatFactorLinear 3 2 (101 * 151) = (101, 151) := by
  unfold fermatFactorLinear fermatFactor factorOfTotient
  norm_num

/-- Checked via `RSADesc.fermatFactorLinear_eq_of_lt_rpow` on `rsa15251`. -/
example : fermatFactorLinear 3 2 rsa15251.modulus = (101, 151) := by
  have hlt : |(3 : ℝ) * 101 - 2 * 151| < (rsa15251.modulus : ℝ) ^ (1 / 4 : ℝ) := by
    rw [one_div, Real.lt_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (by norm_num)]
    norm_num [RSADesc.modulus, rsa15251]
  simpa [rsa15251] using
    rsa15251.fermatFactorLinear_eq_of_lt_rpow (a := 3) (b := 2) (by decide) (by decide) hlt

/-- Non-unit closeness difference `|5 * 101 - 3 * 167| = 4` still recovers `(101, 167)`. -/
example : fermatFactorLinear 5 3 (101 * 167) = (101, 167) := by
  have hlt : |(5 : ℝ) * 101 - 3 * 167| < (4 * (5 : ℝ) * 3 * 101 * 167) ^ (1 / 4 : ℝ) := by
    rw [one_div, Real.lt_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (by norm_num)]
    norm_num
  simpa using fermatFactorLinear_mul_eq (a := 5) (b := 3) (p := 101) (q := 167)
    (by decide) (by decide) hlt

/-- Real Lemma 16.4 check: `(3 * 101 + 2 * 151) / 2` lies within `< 1 / 2` of
`√((3 * 101) * (2 * 151))`. -/
example : |((3 : ℝ) * 101 + 2 * 151) / 2 - Real.sqrt ((3 * 101) * (2 * 151))| < 1 / 2 := by
  have h1 : |(3 : ℝ) * 101 - 2 * 151| < 2 := by norm_num
  have h2 : (1 : ℝ) ≤ ((3 * 101 : ℝ) * (2 * 151)) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  exact abs_add_div_two_sub_sqrt_mul_lt_half (by norm_num) (by norm_num) (by linarith)

/-- Output order tracks `b * q ≤ a * p` rather than `q ≤ p`: for `p = 7 < q = 11` with
`3 * 7 = 21 < 2 * 11 = 22`, `fermatFactorLinear 3 2 (7 * 11)` returns `(11, 7)`. -/
example : fermatFactorLinear 3 2 (7 * 11) = (11, 7) := by
  unfold fermatFactorLinear fermatFactor factorOfTotient
  norm_num

/-- Boneh–Shoup Exercise 16.14 (p. 710): the 309-digit modulus `challengeN` factors as
`challengeP * challengeQ`. -/
theorem challengeN_eq_mul : challengeP * challengeQ = challengeN := by
  norm_num [challengeP, challengeQ, challengeN]

/-- Exercise 16.14 (p. 710): `|3 * p - 2 * q| < n ^ (1 / 4)` holds for the 309-digit modulus,
so `fermatFactorLinear_mul_eq_of_lt_rpow` factors `challengeN`. -/
example : fermatFactorLinear 3 2 challengeN = (challengeQ, challengeP) := by
  have hlt : |(3 : ℝ) * challengeP - 2 * challengeQ| <
      ((challengeP : ℝ) * challengeQ) ^ (1 / 4 : ℝ) := by
    rw [one_div, Real.lt_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (by norm_num)]
    norm_num [challengeP, challengeQ]
  have hcop_a : Nat.Coprime (2 * 3) challengeQ := by norm_num [challengeQ]
  have hcop_b : Nat.Coprime (2 * 2) challengeP := by norm_num [challengeP]
  have hle : ¬ 2 * challengeQ ≤ 3 * challengeP := by norm_num [challengeP, challengeQ]
  rw [← challengeN_eq_mul,
    fermatFactorLinear_mul_eq_of_lt_rpow (by norm_num) (by norm_num) hcop_a hcop_b hlt,
    ite_eq_right hle]

/-- Exercise 16.14 (p. 710): direct `norm_num` evaluation of `fermatFactorLinear 3 2` on the
309-digit modulus `challengeN` returns `(challengeQ, challengeP)`. -/
example : fermatFactorLinear 3 2 challengeN = (challengeQ, challengeP) := by
  unfold fermatFactorLinear fermatFactor factorOfTotient
  norm_num [challengeN, challengeP, challengeQ]

/-- Necessity of `Nat.Coprime (2 * a) q`: when `a = 1`, `b = 5`, `p = 11`, `q = 2`, the other
hypotheses (`0 < a`, `0 < b`, `Nat.Coprime (2 * b) p`, and
`|a * p - b * q| < (4 * a * b * p * q) ^ (1 / 4)`) hold, yet `q ∣ 2 * a` and
`fermatFactorLinear 1 5 (11 * 2)` returns `(22, 2)`. -/
example : Nat.Coprime (2 * 5) 11 ∧ ¬ Nat.Coprime (2 * 1) 2 ∧
    |(1 : ℝ) * 11 - 5 * 2| < (4 * (1 : ℝ) * 5 * 11 * 2) ^ (1 / 4 : ℝ) ∧
    fermatFactorLinear 1 5 (11 * 2) = (22, 2) := by
  refine ⟨by decide, by decide, ?_,
    by unfold fermatFactorLinear fermatFactor factorOfTotient; norm_num⟩
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (by norm_num)]
  norm_num

/-- Necessity of `Nat.Coprime (2 * b) p`: when `a = 1`, `b = 1`, `p = 2`, `q = 3`, the other
hypotheses (`0 < a`, `0 < b`, `Nat.Coprime (2 * a) q`, and `|a * p - b * q| < (p * q) ^ (1 / 4)`)
hold, yet `p ∣ 2 * b` and `fermatFactorLinear 1 1 (2 * 3)` returns `(6, 2)`. -/
example : Nat.Coprime (2 * 1) 3 ∧ ¬ Nat.Coprime (2 * 1) 2 ∧
    |(1 : ℝ) * 2 - 1 * 3| < ((2 : ℝ) * 3) ^ (1 / 4 : ℝ) ∧
    fermatFactorLinear 1 1 (2 * 3) = (6, 2) := by
  refine ⟨by decide, by decide, ?_,
    by unfold fermatFactorLinear fermatFactor factorOfTotient; norm_num⟩
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (by norm_num)]
  norm_num

/-- Necessity of `0 < a` in `fermatFactorLinear_mul_eq_of_lt_rpow`:
for `(a, b, p, q) = (0, 1, 3, 1)`, every other hypothesis (`0 < b`, `Nat.Coprime (2 * a) q`,
`Nat.Coprime (2 * b) p`, and `|a * p - b * q| < (p * q) ^ (1 / 4)`) holds, yet
`fermatFactorLinear 0 1 (3 * 1)` returns `(3, 3)` (`Nat.gcd 0 n = n`). -/
example : 0 < (1 : ℕ) ∧ Nat.Coprime (2 * 0) 1 ∧ Nat.Coprime (2 * 1) 3 ∧
    |(0 : ℝ) * 3 - 1 * 1| < ((3 : ℝ) * 1) ^ (1 / 4 : ℝ) ∧
    fermatFactorLinear 0 1 (3 * 1) = (3, 3) := by
  refine ⟨by decide, by decide, by decide, ?_,
    by unfold fermatFactorLinear fermatFactor factorOfTotient; norm_num⟩
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (by norm_num)]
  norm_num

/-- Necessity of the closeness bound: for `a = 3`, `b = 2`, `p = 5`, `q = 53`, the positivity and
coprimality hypotheses hold (`|3 * 5 - 2 * 53| = 91`), yet `fermatFactorLinear 3 2 (5 * 53)` returns
`(1, 1)` instead of `(5, 53)` or `(53, 5)`. -/
example : Nat.Coprime (2 * 3) 53 ∧ Nat.Coprime (2 * 2) 5 ∧
    ¬ |(3 : ℝ) * 5 - 2 * 53| < (4 * (3 : ℝ) * 2 * 5 * 53) ^ (1 / 4 : ℝ) ∧
    fermatFactorLinear 3 2 (5 * 53) = (1, 1) := by
  refine ⟨by decide, by decide, ?_,
    by unfold fermatFactorLinear fermatFactor factorOfTotient; norm_num⟩
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (by norm_num)]
  norm_num

/-- Polynomial-time certificate check in a `module` client. -/
example : Turing.MultiTapeTM.ComputableInPolyTime
    (fun p : (ℕ × ℕ) × ℕ => fermatFactorLinear p.1.1 p.1.2 p.2)
    (Cslib.Encoding.encProd
      (Cslib.Encoding.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
      Turing.MultiTapeTM.encNat)
    (Cslib.Encoding.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) :=
  computableInPolyTime_fermatFactorLinear_prod

/-- Compositional `@[fun_prop]` check for fixed `(a, b) = (3, 2)`. -/
example : Turing.MultiTapeTM.ComputableInPolyTime (fun n => fermatFactorLinear 3 2 n)
    Turing.MultiTapeTM.encNat
    (Cslib.Encoding.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) := by
  fun_prop

end CslibFrontierTests.Crypto.FactoringLinearRelation

end

section

namespace CslibFrontierTests.Crypto.GroupCryptanalysis

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open scoped NNReal

/-- The Schnorr group of order `11` in `(ZMod 23)ˣ`, generated by `2`. -/
def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/- ### 1. Fixed-length discrete-logarithm hash and multi-generator hash -/

/-- With block length `L = 3` (`2 ^ 3 = 8 ≤ 11`), valid inputs to `schnorrGroups.groupHash` have
length `2 * 3 = 6`. -/
example :
    schnorrGroups.validGroupHashInput (fun _ => 3) 0 (d23, Nat.bits 8)
      (List.replicate 6 true) = true := rfl

example :
    schnorrGroups.validGroupHashInput (fun _ => 3) 0 (d23, Nat.bits 8)
      (List.replicate 5 true) = false := rfl

/-- On `d23` with `h = 2 ^ 3 mod 23 = 8` (`Nat.bits 8`) and `3`-bit blocks
`x₁ = [false, false, true]` (`ofBits x₁ = 4`) and `x₂ = [true, false, true]`
(`ofBits x₂ = 5`), `groupHash` computes `2 ^ 4 · 8 ^ 5 ≡ 3 (mod 23)` (`Nat.bits 3`). -/
example :
    schnorrGroups.groupHash (fun _ => 3) (d23, Nat.bits 8)
      [false, false, true, true, false, true] = Nat.bits 3 := by decide

/-- With the same key `(d23, Nat.bits 8)` (`α = 3`), the distinct `6`-bit message
`[false, true, false, false, true, false]` (`x₁ = 2`, `x₂ = 2`) collides with
`[false, false, true, true, false, true]` (`x₁ = 4`, `x₂ = 5`) at `Nat.bits 3`. -/
example :
    schnorrGroups.groupHash (fun _ => 3) (d23, Nat.bits 8)
      [false, true, false, false, true, false] = Nat.bits 3 := by decide

/-- `isCollisionFor` accepts the concrete `6`-bit collision pair on `(d23, Nat.bits 8)`, and
`extractNat` recovers the discrete logarithm `α = 3`. -/
example :
    isCollisionFor (Param := schnorrGroups.Desc × List Bool) (Digest := fun _ => List Bool)
      (schnorrGroups.groupHash (fun _ => 3))
      (schnorrGroups.validGroupHashInput (fun _ => 3))
      0 (d23, Nat.bits 8)
      [false, false, true, true, false, true]
      [false, true, false, false, true, false] = true ∧
    extractNat 11
      (ofBits [false, true, false]) (ofBits [false, false, true])
      (ofBits [true, false, true]) (ofBits [false, true, false]) = 3 := by decide

/-- The block length `blockLen d = Nat.log 2 (order d)` satisfies the size hypothesis of
`DiscreteLog.collisionResistantForOn_groupHash` for every Schnorr group, and is non-degenerate on
`d23` (`Nat.log 2 11 = 3`, so inputs have `6` bits). -/
example (d : schnorrGroups.Desc) :
    2 ^ Nat.log 2 (schnorrGroups.order d) ≤ schnorrGroups.order d :=
  Nat.pow_log_le_self 2 (schnorrGroups.prime_order d).ne_zero

example : Nat.log 2 (schnorrGroups.order d23) = 3 := by decide

/-- `DiscreteLog.collisionResistantForOn_groupHash` instantiated on `schnorrGroups` with the
block length `blockLen d = Nat.log 2 (order d)`, whose size hypothesis holds for every setup. -/
example (setup : ℕ → PMF schnorrGroups.Desc) (hDL : schnorrGroups.DiscreteLog setup)
    (hblockLen : ComputableInPolyTime (fun d => Nat.log 2 (schnorrGroups.order d))
      schnorrGroups.encDesc encUnary) :
    CollisionResistantForOn (Param := schnorrGroups.Desc × List Bool)
      (Digest := fun _ => List Bool)
      (encProd schnorrGroups.encDesc encBits)
      (schnorrGroups.groupHashSetup setup)
      (schnorrGroups.groupHash fun d => Nat.log 2 (schnorrGroups.order d))
      (schnorrGroups.validGroupHashInput fun d => Nat.log 2 (schnorrGroups.order d)) :=
  hDL.collisionResistantForOn_groupHash hblockLen
    (Filter.Eventually.of_forall fun _ d _ =>
      Nat.pow_log_le_self 2 (schnorrGroups.prime_order d).ne_zero)

/-- The discrete logarithms `(1, 3)` of the generators `g` and `3 • g` on `d23`. -/
def αs23 : Fin 2 → ZMod (schnorrGroups.order d23) :=
  ![1, 3]

/-- On `d23` with generators `g` and `3 • g`, the vectors `(4, 5)` and `(2, 2)` collide under
`multiGeneratorHash`, since `4 + 5 * 3 ≡ 2 + 2 * 3 (mod 11)`. -/
example :
    schnorrGroups.multiGeneratorHash d23 (fun i => αs23 i • schnorrGroups.generator d23) ![4, 5] =
      schnorrGroups.multiGeneratorHash d23 (fun i => αs23 i • schnorrGroups.generator d23)
        ![2, 2] := by
  rw [multiGeneratorHash_smul_generator_eq_iff]
  decide

/- ### 2. Pohlig-Hellman reduction and smooth/rough CRT recombination -/

/-- The generator `3` of `(ZMod 31)ˣ`, with inverse `21`. -/
def g31 : (ZMod 31)ˣ :=
  ⟨3, 21, by decide, by decide⟩

/-- The target `26 = 3 ^ 5` in `(ZMod 31)ˣ`, with inverse `6`. -/
def h31 : (ZMod 31)ˣ :=
  ⟨26, 6, by decide, by decide⟩

theorem orderOf_g31 : orderOf g31 = 30 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

/-- Katz-Lindell Example 10.5: the three subgroup instances for `q = 30 = 5 * 3 * 2` are solved
by `x₁ = 0`, `x₂ = 2`, `x₃ = 1`, and `pohligHellman_crt_modEq` shows that the CRT value `5`
agrees with every discrete logarithm of `26` modulo `30`. -/
example : (g31 ^ (30 / 5)) ^ 0 = h31 ^ (30 / 5) ∧ (g31 ^ (30 / 3)) ^ 2 = h31 ^ (30 / 3) ∧
    (g31 ^ (30 / 2)) ^ 1 = h31 ^ (30 / 2) ∧ g31 ^ 5 = h31 := by decide

example (x : ℕ) (hx : g31 ^ x = h31) : 5 ≡ x [MOD 30] :=
  pohligHellman_crt_modEq g31 h31 orderOf_g31 (by norm_num) (qs := [5, 3, 2]) (by decide) rfl hx
    (fun qi => if qi = 5 then 0 else if qi = 3 then 2 else 1) (by decide) (by decide)

/-- The digit step with `D = 1`, `p = 2` recovers the parity `1` of `x = 5`. -/
example : (g31 ^ 5 * g31 ^ (30 - 5 % 1)) ^ (30 / (1 * 2)) = (g31 ^ (30 / 2)) ^ 1 :=
  (pohligHellman_step g31 orderOf_g31 (by norm_num) (D := 1) (p := 2) (by norm_num) 5 1
    (by norm_num)).2 rfl

/-- `smoothDivisorSeq 12 1 4` extracts the `2`-smooth part `4` of `12 = 4 * 3`, and
`smoothDivisorSeq 12 2 4` extracts all of `12`. -/
example : smoothDivisorSeq 12 1 4 = 4 := rfl

example : smoothDivisorSeq 12 2 4 = 12 := rfl

/-- Concrete CRT recombination for `12 = 4 * 3` (`D = 4`, `L = 3`, `invD = 1` since
`1 * 4 ≡ 1 (mod 3)`): for every `x < 12`, `crtCombine 4 3 (x % 4) (x % 3) 1 = x`. -/
example : crtCombine 4 3 (7 % 4) (7 % 3) 1 = 7 := rfl

example :
    (List.range 12).all (fun x => crtCombine 4 3 (x % 4) (x % 3) 1 == x) = true := by decide

/-- Concrete extraction of the rough residue `7 % 3 = 1` from two transcripts modulo `12` with
`r₁ = 5, r₂ = 1, s₁ = 1, s₂ = 9` (`s₁ - s₂ ≡ 7 * (r₁ - r₂) (mod 12)`), followed by CRT
recombination with `7 % 4 = 3` to recover `x = 7`. -/
example :
    let xModL := extractModRough 12 3 1 9 1
    xModL = 7 % 3 ∧ crtCombine 4 3 (7 % 4) xModL 1 = 7 := by decide

/-- `crtCombine_extractModRough_eq` recovers `x = 7 < 12` from `7 % 4` and a rough-part transcript
collision modulo `12`. -/
example :
    crtCombine 4 3 (7 % 4) (extractModRough 12 3 1 9 1) 1 = 7 :=
  crtCombine_extractModRough_eq (q := 12) (D := 4) (L := 3) (x := 7)
    (r₁ := 5) (s₁ := 1) (r₂ := 1) (s₂ := 9) (invDiff := 1) (invD := 1)
    rfl (by decide) (by decide) (by decide) (by decide) rfl rfl

/- ### 3. Pollard's rho factoring -/

/-- A multiplicative walk on `ZMod 15` (`u ↦ 2 * u`) that cycles through `1 ↦ 2 ↦ 4 ↦ 8 ↦ 1`,
where `1` and `4` collide modulo `3` while remaining distinct modulo `15`. -/
def walk15 (u : ZMod 15) : ZMod 15 :=
  u * 2

/-- Starting from `1 : ZMod 15`, `rhoFactorLoop 15 walk15 4 1 1` discovers the nontrivial prime
factor `3` of `15 = 3 * 5` within `2` Floyd tortoise-and-hare steps. -/
example : rhoFactorLoop 15 walk15 4 1 1 = some 3 := rfl

/-- Semiprime soundness applied to the concrete run: the returned factor is `3` or `5`. -/
example : 3 = 3 ∨ 3 = 5 :=
  eq_prime_of_rhoFactorLoop_eq_some (p := 3) (q := 5) (B := 4) (F := walk15) (x := 1) (y := 1)
    (by norm_num) (by norm_num) rfl

/-- Textbook quadratic walk `x ↦ x ^ 2 + 1` on `ZMod 15` visits the non-unit `5` from `2` and
discovers the nontrivial prime factor `3` at the first Floyd step. -/
example : rhoFactorLoop 15 (fun x => x ^ 2 + 1) 1 2 2 = some 3 := rfl

end CslibFrontierTests.Crypto.GroupCryptanalysis

end
