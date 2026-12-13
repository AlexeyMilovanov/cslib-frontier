/-
Copyright (c) 2026 Contributors to the cslib-frontier Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Protocols.PietrzakVDF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level Pietrzak verifiable delay function over `(ZMod N)ˣ ⧸ {±1}`

This module instantiates the algebraic recursive-halving protocol
`Cslib.Crypto.Protocols.PietrzakVDF` over the full signed-unit quotient group
`SignedUnit N := (ZMod N)ˣ ⧸ {±1}` represented canonically by natural-number words
`absMod N x := min (x % N) (N - x % N)` satisfying `1 < N`, `x < N`, `gcd x N = 1`, and
`absMod N x = x` (`isSignedUnit N x = true`). Quotienting by `{±1}` eliminates the unconditional
order-2 element `-1 ∈ (ZMod N)ˣ`. Note that `SignedUnit N = (ZMod N)ˣ ⧸ {±1}` has order `φ(N)/2`
(for `N ≥ 3`) and is strictly larger (index 2 for odd semiprimes `N = p * q`) than the signed
quadratic-residue subgroup `QR_N^+ = QR_N / {±1}` used for Blum safe-prime moduli in Pietrzak
[2019] and Boneh–Bünz–Fisch [2018]; in particular, `SignedUnit N` still contains a nontrivial
order-2 element for every odd composite `N = p * q` (such as `4 mod 15` and `8 mod 21`), finding
which factors `N`.

## Main definitions

* `Cslib.Crypto.absMod`, `Cslib.Crypto.signSubgroup`, `Cslib.Crypto.SignedUnit`,
  `Cslib.Crypto.isSignedUnit`, `Cslib.Crypto.signedUnitOf`: canonical word representation and
  group structure of `(ZMod N)ˣ ⧸ {±1}`.
* `Cslib.Crypto.signedMul`, `Cslib.Crypto.signedPow`, `Cslib.Crypto.signedInv`: polynomial-time
  word arithmetic in `SignedUnit N`.
* `Cslib.Crypto.PietrzakVDF.VdfClaim`, `Cslib.Crypto.PietrzakVDF.VdfProof`,
  `Cslib.Crypto.PietrzakVDF.VdfChallengeQuery`, `vdfProofDecoder`:
  word-encoded claims, proofs, domain-separated random-oracle queries, and total proof decoder.
* `Cslib.Crypto.PietrzakVDF.wordIterSquare`, `wordEval`, `wordFold`, `wordProve`, `wordVerify`:
  word-level VDF evaluator, recursive prover, and recursive verifier.
* `Cslib.Crypto.PietrzakVDF.pietrzakSampleChallenges`, `wordFSProve`, `wordFSVerify`,
  `wordHashHandler`: interactive public-coin challenge sampler and Fiat–Shamir random-oracle
  prover/verifier (`FunctionOracleComp Unit`).

## Main results

* `Cslib.Crypto.PietrzakVDF.computableInPolyTime_wordVerify`: `wordVerify` is deterministic
  polynomial-time in the encoded round count `k` (`O(log T)`), claim, proof, and challenges,
  without requiring `2 ^ k` to be polynomial.
* `Cslib.Crypto.PietrzakVDF.isOraclePPTOn_wordFSVerify`: `wordFSVerify` is uniform strict oracle
  PPT in `(w, k, claim, proof)`.
* `Cslib.Crypto.PietrzakVDF.computableInPolyTime_wordEval`,
  `Cslib.Crypto.PietrzakVDF.isOraclePPTOn_wordFSProve`: when `2 ^ rounds n` is polynomially
  bounded, `wordEval` is deterministic polynomial-time and `wordFSProve` is uniform strict oracle
  PPT.
* `Cslib.Crypto.PietrzakVDF.wordVerify_wordProve`, `pietrzakInteractive_complete`,
  `wordPietrzakFS_complete`: deterministic, interactive, and Fiat–Shamir completeness.

## Scope

* Verifies evaluation, proving, interactive/Fiat–Shamir verification, `O(rounds)` verifier
  efficiency, and Fiat–Shamir soundness (in `Security.lean`).
* VDF sequentiality (lower bounds on parallel evaluation time / circuit depth `< T`,
  Rivest–Shamir–Wagner repeated-squaring time-lock assumption) is out of scope because the library
  currently lacks a parallel-depth Turing or circuit complexity model.

## References

* [K. Pietrzak, *Simple Verifiable Delay Functions*][Pietrzak2019] (metadata checked; full PDF
  not inspected directly).
* [D. Boneh, B. Bünz, B. Fisch, *A Survey of Two Verifiable Delay Functions*][BonehBunzFisch2018]
  (metadata checked; full PDF not inspected directly).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-! ### Canonical representatives for `SignedUnit N = (ZMod N)ˣ / {±1}` -/

/-- Canonical signed-quotient residue modulo `N`: `min (x % N) (N - x % N)`. Returns `0` when
`N = 0`. -/
@[expose] def absMod (N x : ℕ) : ℕ :=
  min (x % N) (N - x % N)

@[simp]
theorem absMod_zero (x : ℕ) : absMod 0 x = 0 := by
  simp [absMod]

@[simp]
theorem absMod_mod (N x : ℕ) : absMod N (x % N) = absMod N x := by
  simp [absMod]

/-- When `0 < N`, `absMod N x < N`. -/
theorem absMod_lt {N : ℕ} (hN : 0 < N) (x : ℕ) : absMod N x < N :=
  lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt x hN)

/-- Every canonical representative satisfies `2 * absMod N x ≤ N`. -/
theorem absMod_le_half (N x : ℕ) : 2 * absMod N x ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · by_cases h : x % N ≤ N - x % N
    · rw [absMod, min_eq_left h]
      omega
    · rw [absMod, min_eq_right (Nat.le_of_not_ge h)]
      have hlt := Nat.mod_lt x hN
      omega

@[simp]
theorem absMod_absMod (N x : ℕ) : absMod N (absMod N x) = absMod N x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · by_cases h : x % N ≤ N - x % N
    · have ha : absMod N x = x % N := min_eq_left h
      rw [ha, absMod_mod, ← ha]
    · have hlt := Nat.mod_lt x hN
      have hgt : N - x % N < x % N := Nat.lt_of_not_ge h
      have hsub : (N - x % N) % N = N - x % N := Nat.mod_eq_of_lt (by omega)
      have hsub' : N - (N - x % N) = x % N := Nat.sub_sub_self hlt.le
      rw [show absMod N x = N - x % N from min_eq_right hgt.le, absMod, hsub, hsub',
        min_eq_left hgt.le]

@[simp]
theorem absMod_one {N : ℕ} (hN : 1 < N) : absMod N 1 = 1 := by
  have h1 : 1 % N = 1 := Nat.mod_eq_of_lt hN
  rw [absMod, h1, min_eq_left (by omega)]

/-- Every canonical residue casts modulo `N` to `±x`. -/
theorem natCast_absMod_eq_pm {N : ℕ} (hN : 0 < N) (x : ℕ) :
    (absMod N x : ZMod N) = x ∨ (absMod N x : ZMod N) = -x := by
  have : NeZero N := ⟨hN.ne'⟩
  by_cases hle : x % N ≤ N - x % N
  · left
    rw [absMod, min_eq_left hle, ZMod.natCast_mod]
  · right
    rw [absMod, min_eq_right (Nat.le_of_not_ge hle)]
    have hxlt : x % N < N := Nat.mod_lt x hN
    rw [Nat.cast_sub hxlt.le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

/-- Exact equivalence: for `0 < N`, `absMod N x = absMod N y` if and only if `x ≡ ±y [MOD N]`. -/
theorem absMod_eq_iff {N : ℕ} (hN : 0 < N) {x y : ℕ} :
    absMod N x = absMod N y ↔ (x : ZMod N) = y ∨ (x : ZMod N) = -y := by
  have : NeZero N := ⟨hN.ne'⟩
  constructor
  · intro heq
    rcases natCast_absMod_eq_pm hN x with hx | hx <;>
      rcases natCast_absMod_eq_pm hN y with hy | hy
    · left; rw [← hx, heq, hy]
    · right; rw [← hx, heq, hy]
    · right
      have hcast : (-x : ZMod N) = y := by rw [← hx, heq, hy]
      exact neg_eq_iff_eq_neg.mp hcast
    · left
      have hcast : (-x : ZMod N) = -y := by rw [← hx, heq, hy]
      exact neg_inj.mp hcast
  · rintro (hxy | hxy)
    · have hm : x % N = y % N := by
        simpa only [ZMod.val_natCast] using congrArg ZMod.val hxy
      simp only [absMod, hm]
    · have hsum : ((x % N + y % N : ℕ) : ZMod N) = 0 := by
        push_cast
        simp only [ZMod.natCast_mod, hxy, neg_add_cancel]
      have hdvd : N ∣ x % N + y % N := (ZMod.natCast_eq_zero_iff _ _).mp hsum
      have hxlt := Nat.mod_lt x hN
      have hylt := Nat.mod_lt y hN
      rcases Nat.eq_zero_or_pos (x % N) with hx0 | hxpos
      · have hy0 : y % N = 0 := by
          obtain ⟨k, hk⟩ := hdvd
          rcases k with _ | k
          · omega
          · nlinarith
        simp only [absMod, hx0, hy0]
      · have hsum_eq : x % N + y % N = N := by
          obtain ⟨k, hk⟩ := hdvd
          rcases k with _ | _ | k
          · omega
          · omega
          · nlinarith
        have h1 : N - x % N = y % N := by omega
        have h2 : N - y % N = x % N := by omega
        simp only [absMod, h1, h2, Nat.min_comm]

/-- The `{±1}` subgroup of `(ZMod N)ˣ`. -/
@[expose] def signSubgroup (N : ℕ) : Subgroup (ZMod N)ˣ where
  carrier := {u | u = 1 ∨ u = -1}
  mul_mem' {a b} ha hb := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  one_mem' := .inl rfl
  inv_mem' {a} ha := by rcases ha with rfl | rfl <;> simp

@[simp]
theorem mem_signSubgroup_iff {N : ℕ} {u : (ZMod N)ˣ} :
    u ∈ signSubgroup N ↔ u = 1 ∨ u = -1 :=
  Iff.rfl

/-- The full signed-unit quotient group `(ZMod N)ˣ ⧸ {±1}` (distinct from the index-2 subgroup
`QR_N^+ = QR_N / {±1}` of signed quadratic residues for odd composite `N = p * q`). -/
abbrev SignedUnit (N : ℕ) : Type :=
  (ZMod N)ˣ ⧸ signSubgroup N

/-- Equality of cosets in `SignedUnit N` corresponds to equality modulo `{±1}` in `ZMod N`. -/
theorem signedUnit_mk_eq_iff {N : ℕ} {a b : (ZMod N)ˣ} :
    (QuotientGroup.mk a : SignedUnit N) = QuotientGroup.mk b ↔
      (a : ZMod N) = b ∨ (a : ZMod N) = -b := by
  rw [QuotientGroup.eq]
  change a⁻¹ * b = 1 ∨ a⁻¹ * b = -1 ↔ _
  constructor
  · rintro (h | h)
    · left
      have heq : b = a := (inv_mul_eq_iff_eq_mul.mp h).trans (mul_one a)
      simp [heq]
    · right
      have heq : b = -a := by simpa [mul_neg_one] using inv_mul_eq_iff_eq_mul.mp h
      exact (by simp [heq] : (a : ZMod N) = -(b : ZMod N))
  · rintro (h | h)
    · left
      have heq : a = b := Units.ext h
      subst heq
      simp
    · right
      have heq : b = -a := Units.ext (by simp [h])
      subst heq
      simp

/-- Word-level multiplication in `SignedUnit N`. -/
@[expose] def signedMul (N x y : ℕ) : ℕ :=
  absMod N (x * y)

/-- Word-level exponentiation in `SignedUnit N`. -/
@[expose] def signedPow (N x e : ℕ) : ℕ :=
  absMod N (powMod N x e)

/-- Word-level inversion in `SignedUnit N` via extended Euclidean modular inverse. -/
@[expose] def signedInv (N x : ℕ) : ℕ :=
  absMod N (BinaryGcd.modInv x N)

/-- Canonical membership predicate for `SignedUnit N` representatives (`1 < N`, `x < N`,
`gcd x N = 1`, and `absMod N x = x`). -/
@[expose] def isSignedUnit (N x : ℕ) : Bool :=
  decide (1 < N ∧ x < N ∧ Nat.gcd x N = 1 ∧ absMod N x = x)

theorem isSignedUnit_one_lt {N x : ℕ} (hx : isSignedUnit N x = true) : 1 < N := by
  simpa only [isSignedUnit, decide_eq_true_eq] using (decide_eq_true_eq.mp hx).1

theorem isSignedUnit_lt {N x : ℕ} (hx : isSignedUnit N x = true) : x < N := by
  simpa only [isSignedUnit, decide_eq_true_eq] using (decide_eq_true_eq.mp hx).2.1

theorem isSignedUnit_gcd {N x : ℕ} (hx : isSignedUnit N x = true) : Nat.gcd x N = 1 := by
  simpa only [isSignedUnit, decide_eq_true_eq] using (decide_eq_true_eq.mp hx).2.2.1

theorem isSignedUnit_absMod {N x : ℕ} (hx : isSignedUnit N x = true) : absMod N x = x := by
  simpa only [isSignedUnit, decide_eq_true_eq] using (decide_eq_true_eq.mp hx).2.2.2

theorem isSignedUnit_one {N : ℕ} (hN : 1 < N) : isSignedUnit N 1 = true := by
  simp only [isSignedUnit, decide_eq_true_eq]
  exact ⟨hN, hN, Nat.gcd_one_left N, absMod_one hN⟩

private theorem coprime_absMod {N x : ℕ} (hN : 0 < N) (hx : Nat.gcd x N = 1) :
    Nat.gcd (absMod N x) N = 1 := by
  have hmod : Nat.Coprime (x % N) N := by
    rw [Nat.Coprime, (Nat.mod_modEq x N).gcd_eq]
    exact hx
  by_cases h : x % N ≤ N - x % N
  · rw [absMod, min_eq_left h]
    exact hmod
  · rw [absMod, min_eq_right (Nat.le_of_not_ge h)]
    have hlt := Nat.mod_lt x hN
    exact Nat.Coprime.symm ((Nat.coprime_self_sub_right hlt.le).mpr hmod.symm)

theorem isSignedUnit_absMod_of_coprime {N x : ℕ} (hN : 1 < N) (hx : Nat.gcd x N = 1) :
    isSignedUnit N (absMod N x) = true := by
  simp only [isSignedUnit, decide_eq_true_eq]
  exact ⟨hN, absMod_lt (by omega) x, coprime_absMod (by omega) hx, absMod_absMod N x⟩

theorem isSignedUnit_signedMul {N x y : ℕ} (hx : isSignedUnit N x = true)
    (hy : isSignedUnit N y = true) : isSignedUnit N (signedMul N x y) = true := by
  have hN := isSignedUnit_one_lt hx
  have hcop : Nat.gcd (x * y) N = 1 :=
    (Nat.Coprime.mul_left (isSignedUnit_gcd hx) (isSignedUnit_gcd hy))
  exact isSignedUnit_absMod_of_coprime hN hcop

theorem isSignedUnit_signedPow {N x : ℕ} (hx : isSignedUnit N x = true) (e : ℕ) :
    isSignedUnit N (signedPow N x e) = true := by
  have hN := isSignedUnit_one_lt hx
  exact isSignedUnit_absMod_of_coprime hN (coprime_powMod (isSignedUnit_gcd hx) e)

theorem isSignedUnit_signedInv {N x : ℕ} (hx : isSignedUnit N x = true) :
    isSignedUnit N (signedInv N x) = true := by
  have hN := isSignedUnit_one_lt hx
  have hmod := BinaryGcd.mul_modInv_modEq_one (a := x) (m := N) (by omega) (isSignedUnit_gcd hx)
  have h1 : Nat.gcd (x * BinaryGcd.modInv x N) N = 1 :=
    hmod.gcd_eq.trans (Nat.gcd_one_left N)
  have hcop : Nat.gcd (BinaryGcd.modInv x N) N = 1 :=
    (Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_left _ _) h1).gcd_eq_one
  exact isSignedUnit_absMod_of_coprime hN hcop

/-- Embed a canonical word (`isSignedUnit N x = true`) into `SignedUnit N`. -/
@[expose] def signedUnitOf (N x : ℕ) (hx : isSignedUnit N x = true) : SignedUnit N :=
  QuotientGroup.mk (ZMod.unitOfCoprime x (isSignedUnit_gcd hx))

/-- Extract the canonical word representative of any `u : SignedUnit N`. -/
noncomputable def ofSignedUnit (N : ℕ) (u : SignedUnit N) : ℕ :=
  absMod N ((Quotient.out u : (ZMod N)ˣ) : ZMod N).val

/-- Proof-irrelevant congruence for `signedUnitOf` along equality of canonical words. -/
theorem signedUnitOf_congr {N a b : ℕ} (ha : isSignedUnit N a = true)
    (hb : isSignedUnit N b = true) (hab : a = b) :
    signedUnitOf N a ha = signedUnitOf N b hb := by
  subst hab; rfl

theorem signedUnitOf_inj {N x y : ℕ} (hx : isSignedUnit N x = true)
    (hy : isSignedUnit N y = true) (h : signedUnitOf N x hx = signedUnitOf N y hy) :
    x = y := by
  rw [signedUnitOf, signedUnitOf, signedUnit_mk_eq_iff, ZMod.coe_unitOfCoprime,
    ZMod.coe_unitOfCoprime, ← absMod_eq_iff (by have := isSignedUnit_one_lt hx; omega)] at h
  rwa [isSignedUnit_absMod hx, isSignedUnit_absMod hy] at h

theorem signedUnitOf_one {N : ℕ} (hN : 1 < N) :
    signedUnitOf N 1 (isSignedUnit_one hN) = 1 := by
  rw [signedUnitOf]
  change QuotientGroup.mk (ZMod.unitOfCoprime 1 _) = QuotientGroup.mk 1
  rw [signedUnit_mk_eq_iff]
  left
  simp [ZMod.coe_unitOfCoprime]

theorem signedUnitOf_signedMul {N x y : ℕ} (hx : isSignedUnit N x = true)
    (hy : isSignedUnit N y = true) :
    signedUnitOf N (signedMul N x y) (isSignedUnit_signedMul hx hy) =
      signedUnitOf N x hx * signedUnitOf N y hy := by
  have hN := isSignedUnit_one_lt hx
  have hcast : ((signedMul N x y : ℕ) : ZMod N) = (x : ZMod N) * y ∨
      ((signedMul N x y : ℕ) : ZMod N) = -((x : ZMod N) * y) := by
    simpa [signedMul, Nat.cast_mul] using natCast_absMod_eq_pm (by omega) (x * y)
  change QuotientGroup.mk _ = QuotientGroup.mk (_ * _)
  rw [signedUnit_mk_eq_iff]
  simpa [ZMod.coe_unitOfCoprime] using hcast

theorem signedUnitOf_signedPow {N x : ℕ} (hx : isSignedUnit N x = true) (e : ℕ) :
    signedUnitOf N (signedPow N x e) (isSignedUnit_signedPow hx e) =
      (signedUnitOf N x hx) ^ e := by
  have hN := isSignedUnit_one_lt hx
  have hpos : 0 < N := by omega
  have hpow : (powMod N x e : ZMod N) = (x : ZMod N) ^ e := by
    rw [powMod_of_ne_zero (by omega), ZMod.natCast_mod, Nat.cast_pow]
  have hcast : ((signedPow N x e : ℕ) : ZMod N) = (x : ZMod N) ^ e ∨
      ((signedPow N x e : ℕ) : ZMod N) = -((x : ZMod N) ^ e) := by
    simpa [signedPow, hpow] using natCast_absMod_eq_pm hpos (powMod N x e)
  change QuotientGroup.mk _ = QuotientGroup.mk (_ ^ e)
  rw [signedUnit_mk_eq_iff]
  simpa [ZMod.coe_unitOfCoprime] using hcast

theorem signedUnitOf_signedInv {N x : ℕ} (hx : isSignedUnit N x = true) :
    signedUnitOf N (signedInv N x) (isSignedUnit_signedInv hx) =
      (signedUnitOf N x hx)⁻¹ := by
  have hN := isSignedUnit_one_lt hx
  have hpos : 0 < N := by omega
  have hmul : signedMul N x (signedInv N x) = 1 := by
    have hmod := BinaryGcd.mul_modInv_modEq_one (a := x) (m := N) hpos (isSignedUnit_gcd hx)
    have hcast : ((x * BinaryGcd.modInv x N : ℕ) : ZMod N) = 1 := by
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    have hpm := natCast_absMod_eq_pm hpos (BinaryGcd.modInv x N)
    rw [signedMul, ← absMod_one hN, absMod_eq_iff hpos, Nat.cast_mul, Nat.cast_one]
    unfold signedInv
    rcases hpm with h | h
    · left; rw [h, ← Nat.cast_mul, hcast]
    · right; rw [h, mul_neg, ← Nat.cast_mul, hcast]
  have h1 : signedUnitOf N 1 (isSignedUnit_one hN) =
      signedUnitOf N (signedMul N x (signedInv N x))
        (isSignedUnit_signedMul hx (isSignedUnit_signedInv hx)) := by
    simp_rw [hmul]
  rw [signedUnitOf_one hN, signedUnitOf_signedMul hx (isSignedUnit_signedInv hx)] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

theorem isSignedUnit_ofSignedUnit {N : ℕ} (hN : 1 < N) (u : SignedUnit N) :
    isSignedUnit N (ofSignedUnit N u) = true := by
  have : NeZero N := ⟨by omega⟩
  have hu : Nat.gcd (((Quotient.out u : (ZMod N)ˣ) : ZMod N).val) N = 1 :=
    (ZMod.val_coe_unit_coprime (Quotient.out u))
  exact isSignedUnit_absMod_of_coprime hN hu

theorem signedUnitOf_ofSignedUnit {N : ℕ} (hN : 1 < N) (u : SignedUnit N) :
    signedUnitOf N (ofSignedUnit N u) (isSignedUnit_ofSignedUnit hN u) = u := by
  have : NeZero N := ⟨by omega⟩
  have hpos : 0 < N := by omega
  let r : (ZMod N)ˣ := Quotient.out u
  have hout : (QuotientGroup.mk r : SignedUnit N) = u := Quotient.out_eq u
  rw [← hout, signedUnitOf, signedUnit_mk_eq_iff, ZMod.coe_unitOfCoprime]
  simpa [ofSignedUnit, r] using natCast_absMod_eq_pm hpos ((r : ZMod N).val)

/-! ### Polynomial-time certificates for `SignedUnit N` word arithmetic -/

@[fun_prop]
theorem computableInPolyTime_absMod {α : Type} {input : α ↪ List Bool} {N x : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) (hx : ComputableInPolyTime x input encNat) :
    ComputableInPolyTime (fun a => absMod (N a) (x a)) input encNat := by
  unfold absMod
  exact ComputableInPolyTime.binary_min' (by polytime) (by polytime)

@[fun_prop]
theorem computableInPolyTime_signedMul {α : Type} {input : α ↪ List Bool} {N x y : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) (hx : ComputableInPolyTime x input encNat)
    (hy : ComputableInPolyTime y input encNat) :
    ComputableInPolyTime (fun a => signedMul (N a) (x a) (y a)) input encNat := by
  polytime [signedMul]

@[fun_prop]
theorem computableInPolyTime_signedPow {α : Type} {input : α ↪ List Bool} {N x e : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) (hx : ComputableInPolyTime x input encNat)
    (he : ComputableInPolyTime e input encNat) :
    ComputableInPolyTime (fun a => signedPow (N a) (x a) (e a)) input encNat :=
  computableInPolyTime_absMod hN (computableInPolyTime_powMod hN hx he)

@[fun_prop]
theorem computableInPolyTime_signedInv {α : Type} {input : α ↪ List Bool} {N x : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) (hx : ComputableInPolyTime x input encNat) :
    ComputableInPolyTime (fun a => signedInv (N a) (x a)) input encNat := by
  polytime [signedInv]

@[fun_prop]
theorem computableInPolyTime_isSignedUnit {α : Type} {input : α ↪ List Bool} {N x : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) (hx : ComputableInPolyTime x input encNat) :
    ComputableInPolyTime (fun a => isSignedUnit (N a) (x a)) input encBool := by
  polytime [isSignedUnit]

/-! ### Word-level Pietrzak VDF claims, proofs, queries, and decoders -/

namespace PietrzakVDF

open Cslib.Crypto.Protocols.PietrzakVDF

/-- Word-level VDF claim `(N, x, y)` asserting `y ≡ x ^ (2 ^ (2 ^ k)) [SignedUnit N]`. -/
structure VdfClaim where
  /-- RSA or unknown-order modulus `N`. -/
  modulus : ℕ
  /-- Input group element `x`. -/
  x : ℕ
  /-- Claimed output group element `y`. -/
  y : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `VdfClaim`: framed binary `(modulus, x, y)`. -/
enc_structure encVdfClaim : VdfClaim where
  modulus : encNat, x : encNat, y : encNat

/-- Word-level Pietrzak VDF proof consisting of recursive halving midpoints `μ₀, …, μ_{k-1}`. -/
structure VdfProof where
  /-- Recursive halving midpoints `μ₀, …, μ_{k-1}`. -/
  midpoints : List ℕ
  deriving DecidableEq

/-- Bit-string encoding of `VdfProof`: framed list of binary midpoint residues. -/
enc_structure encVdfProof : VdfProof where
  midpoints : (encList encNat)

/-- Domain-separated Fiat–Shamir query `(modulus, round, x, y, midpoint)` binding the
modulus, round index `j`, current halving instance `(x, y)`, and submitted midpoint `μ_j`. -/
structure VdfChallengeQuery where
  /-- Group modulus `N`. -/
  modulus : ℕ
  /-- Halving round index `j < k`. -/
  round : ℕ
  /-- Current sub-instance input `x_j`. -/
  x : ℕ
  /-- Current sub-instance output `y_j`. -/
  y : ℕ
  /-- Submitted halving midpoint `μ_j`. -/
  midpoint : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `VdfChallengeQuery`: `(modulus, round, x, y, midpoint)`. -/
enc_structure encVdfChallengeQuery : VdfChallengeQuery where
  modulus : encNat, round : encUnary, x : encNat, y : encNat, midpoint : encNat

/-- Total polynomial-time decoder for `encVdfProof`. -/
def vdfProofDecoder : Decoder encVdfProof where
  decode w := ⟨(Decoder.list Decoder.nat).decode w⟩
  decode_enc p := by
    rw [encVdfProof_apply]
    have hd := (Decoder.list Decoder.nat).decode_enc p.midpoints
    change ({ midpoints := _ } : VdfProof) = p
    rw [hd]
  computable := by
    have hl := (Decoder.list Decoder.nat).computableInPolyTime
    exact (encVdfProof_mk_polyTime hl).exists_degree

/-! ### Word-level evaluation, halving, prover, and verifier -/

/-- Iterative squaring in `SignedUnit N` for `t` steps starting at `absMod N x`. -/
@[expose] def wordIterSquare (N x t : ℕ) : ℕ :=
  (fun a => signedMul N a a)^[t] (absMod N x)

/-- Word-level Pietrzak VDF evaluation for `2 ^ k` squarings modulo `{±1}`. -/
@[expose] def wordEval (N k x : ℕ) : ℕ :=
  wordIterSquare N x (2 ^ k)

/-- Word-level Pietrzak halving step `(x^r * μ, μ^r * y)` in `SignedUnit N`. -/
@[expose] def wordFold (N : ℕ) (cur : ℕ × ℕ) (μ r : ℕ) : ℕ × ℕ :=
  (signedMul N (signedPow N cur.1 r) μ, signedMul N (signedPow N μ r) cur.2)

@[fun_prop]
theorem computableInPolyTime_wordFold {α : Type} {input : α ↪ List Bool}
    {N : α → ℕ} {cur : α → ℕ × ℕ} {μ r : α → ℕ}
    (hN : ComputableInPolyTime N input encNat)
    (hcur : ComputableInPolyTime cur input (encProd encNat encNat))
    (hμ : ComputableInPolyTime μ input encNat) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => wordFold (N a) (cur a) (μ a) (r a)) input
      (encProd encNat encNat) := by
  polytime [wordFold]

/-- Both coordinates of `wordFold` are bounded above by the modulus `N`. -/
theorem wordFold_le_modulus (N : ℕ) (cur : ℕ × ℕ) (μ r : ℕ) :
    (wordFold N cur μ r).1 ≤ N ∧ (wordFold N cur μ r).2 ≤ N := by
  have h1 := absMod_le_half N (signedPow N cur.1 r * μ)
  have h2 := absMod_le_half N (signedPow N μ r * cur.2)
  exact ⟨by unfold wordFold signedMul; omega, by unfold wordFold signedMul; omega⟩

private theorem wordIterSquare_le (N x t : ℕ) : wordIterSquare N x t ≤ N := by
  induction t with
  | zero => exact by have := absMod_le_half N x; unfold wordIterSquare; dsimp; omega
  | succ t ih =>
    rw [wordIterSquare, Function.iterate_succ_apply']
    have := absMod_le_half N (wordIterSquare N x t * wordIterSquare N x t)
    unfold wordIterSquare signedMul at *
    omega

/-- Iterative squaring runs in polynomial time in `(encNat N, encNat x, encUnary t)`. -/
@[fun_prop]
theorem computableInPolyTime_wordIterSquare :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => wordIterSquare p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encUnary) encNat := by
  let encIn := encProd (encProd encNat encNat) encUnary
  refine ComputableInPolyTime.iterateWith (step := fun N a => signedMul N a a)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (bound := fun p => (encIn p).length) PolyBounded.self fun p i _ => ?_
  have hle : (encNat ((fun a => signedMul p.1.1 a a)^[i] (absMod p.1.1 p.1.2))).length ≤
      (encNat p.1.1).length := length_encNat_mono (wordIterSquare_le p.1.1 p.1.2 i)
  enc_len [encIn]

private theorem computableInPolyTime_wordIterSquare' {α : Type} {input : α ↪ List Bool}
    {N x t : α → ℕ} (hN : ComputableInPolyTime N input encNat)
    (hx : ComputableInPolyTime x input encNat) (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a => wordIterSquare (N a) (x a) (t a)) input encNat :=
  computableInPolyTime_wordIterSquare.comp
    (by polytime : ComputableInPolyTime (fun a => ((N a, x a), t a)) input _)

attribute [local fun_prop] computableInPolyTime_wordIterSquare'

/-- Word-level Pietrzak VDF evaluation `wordEval N (rounds n) x` is deterministic polynomial-time
when `2 ^ rounds n` is polynomially bounded. -/
theorem computableInPolyTime_wordEval {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => wordEval p.2.1 (rounds p.1) p.2.2)
      (encProd encUnary (encProd encNat encNat)) encNat := by
  have hpow_budget : PolyBounded
      (fun p : ℕ × (ℕ × ℕ) => (encProd encUnary (encProd encNat encNat) p).length)
      (fun p : ℕ × (ℕ × ℕ) => 2 ^ rounds p.1) := by
    obtain ⟨c, d, hle⟩ := hbudget.exists_le
    refine PolyBounded.of_forall_le c d fun p => (hle p.1).trans ?_
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len [id_eq]) d)
  have hpow : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) => 2 ^ rounds p.1)
      (encProd encUnary (encProd encNat encNat)) encUnary :=
    ComputableInPolyTime.two_pow_unary (by polytime) hpow_budget
  polytime [wordEval]

/-- Recursive word-level prover producing `k` halving midpoints from `x` and challenges `r`. -/
@[expose] def wordProve (N : ℕ) : (k : ℕ) → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, x, r =>
    let μ := wordIterSquare N x (2 ^ k)
    μ :: wordProve N k (signedMul N (signedPow N x (r.headD 0)) μ) r.tail

theorem wordProve_length (N k x : ℕ) (r : List ℕ) : (wordProve N k x r).length = k := by
  induction k generalizing x r with
  | zero => rfl
  | succ k ih => simp only [wordProve, List.length_cons, ih]

/-- Word-level deterministic Pietrzak verifier checking canonical unit membership, lengths,
and `k` recursive halving steps against `final.2 = signedMul N final.1 final.1`. -/
@[expose] def wordVerify (k : ℕ) (claim : VdfClaim) (proof : VdfProof)
    (challenges : List ℕ) : Bool :=
  isSignedUnit claim.modulus claim.x &&
  isSignedUnit claim.modulus claim.y &&
  decide (proof.midpoints.length = k) &&
  decide (challenges.length = k) &&
  proof.midpoints.all (isSignedUnit claim.modulus) &&
  let final := (proof.midpoints.zip challenges).foldl
    (fun cur p => wordFold claim.modulus cur p.1 p.2)
    (absMod claim.modulus claim.x, absMod claim.modulus claim.y)
  decide (final.2 = signedMul claim.modulus final.1 final.1)

private theorem foldl_wordFold_le (N : ℕ) (init : ℕ × ℕ)
    (hinit : init.1 ≤ N ∧ init.2 ≤ N) (pairs : List (ℕ × ℕ)) :
    (pairs.foldl (fun cur p => wordFold N cur p.1 p.2) init).1 ≤ N ∧
      (pairs.foldl (fun cur p => wordFold N cur p.1 p.2) init).2 ≤ N := by
  induction pairs generalizing init with
  | nil => exact hinit
  | cons p ps ih => exact ih _ (wordFold_le_modulus N init p.1 p.2)

private theorem length_encProd_nat_le {a b N : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    (encProd encNat encNat (a, b)).length ≤ 3 * (encNat N).length + 1 := by
  have h1 := length_encNat_mono ha
  have h2 := length_encNat_mono hb
  enc_len

private theorem computableInPolyTime_wordVerifyFold :
    ComputableInPolyTime
      (fun p : (ℕ × VdfClaim) × (VdfProof × List ℕ) =>
        (p.2.1.midpoints.zip p.2.2).foldl
          (fun cur q => wordFold p.1.2.modulus cur q.1 q.2)
          (absMod p.1.2.modulus p.1.2.x, absMod p.1.2.modulus p.1.2.y))
      (encProd (encProd encUnary encVdfClaim) (encProd encVdfProof (encList encNat)))
      (encProd encNat encNat) := by
  let encIn := encProd (encProd encUnary encVdfClaim) (encProd encVdfProof (encList encNat))
  refine ComputableInPolyTime.foldlWith (encA := encProd encNat encNat)
    (step := fun N cur (q : ℕ × ℕ) => wordFold N cur q.1 q.2)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (B := fun p => 3 * (encIn p).length + 1) (by growth_poly) fun p i _ => ?_
  have hbd := foldl_wordFold_le p.1.2.modulus
    (absMod p.1.2.modulus p.1.2.x, absMod p.1.2.modulus p.1.2.y)
    ⟨by have := absMod_le_half p.1.2.modulus p.1.2.x; omega,
     by have := absMod_le_half p.1.2.modulus p.1.2.y; omega⟩
    ((p.2.1.midpoints.zip p.2.2).take i)
  have hlen : (encProd encNat encNat (((p.2.1.midpoints.zip p.2.2).take i).foldl
      (fun cur q => wordFold p.1.2.modulus cur q.1 q.2)
      (absMod p.1.2.modulus p.1.2.x, absMod p.1.2.modulus p.1.2.y))).length ≤
      3 * (encNat p.1.2.modulus).length + 1 :=
    length_encProd_nat_le hbd.1 hbd.2
  have hNle : (encNat p.1.2.modulus).length ≤ (encIn p).length := by
    enc_len [encIn, encVdfClaim_apply]
  omega

/-- **Exponential verification speedup (`O(log T)` / linear in round count `k`)**: `wordVerify` is
computable in deterministic polynomial time in the unary round count `k`, claim, proof, and
challenge list without requiring `2 ^ k` to be polynomial. -/
@[fun_prop]
theorem computableInPolyTime_wordVerify :
    ComputableInPolyTime
      (fun p : (ℕ × VdfClaim) × (VdfProof × List ℕ) =>
        wordVerify p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encVdfClaim) (encProd encVdfProof (encList encNat))) encBool := by
  have hfinal := computableInPolyTime_wordVerifyFold
  polytime [wordVerify]

/-! ### Algebraic bridge to `Cslib.Crypto.Protocols.PietrzakVDF` -/

theorem wordIterSquare_eq_signedPow {N x : ℕ} (hx : isSignedUnit N x = true) (t : ℕ) :
    wordIterSquare N x t = signedPow N x (2 ^ t) := by
  have hstep (k : ℕ) : isSignedUnit N (wordIterSquare N x k) = true ∧
      signedUnitOf N (wordIterSquare N x k) (by
        induction k with
        | zero => simpa [wordIterSquare, isSignedUnit_absMod hx] using hx
        | succ m hm =>
          rw [wordIterSquare, Function.iterate_succ_apply']
          exact isSignedUnit_signedMul hm hm) =
        iterSquare (signedUnitOf N x hx) k := by
    induction k with
    | zero =>
      have hx0 : wordIterSquare N x 0 = x := by
        simpa [wordIterSquare] using isSignedUnit_absMod hx
      refine ⟨by simpa [wordIterSquare, isSignedUnit_absMod hx] using hx, ?_⟩
      simp only [signedUnitOf, iterSquare]
      rw [signedUnit_mk_eq_iff, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, hx0]
      exact .inl rfl
    | succ m ih =>
      obtain ⟨hm_u, hm_eq⟩ := ih
      have hsucc_u : isSignedUnit N (wordIterSquare N x (m + 1)) = true := by
        rw [wordIterSquare, Function.iterate_succ_apply']
        exact isSignedUnit_signedMul hm_u hm_u
      refine ⟨hsucc_u, ?_⟩
      have heq_mul : wordIterSquare N x (m + 1) =
          signedMul N (wordIterSquare N x m) (wordIterSquare N x m) := by
        rw [wordIterSquare, Function.iterate_succ_apply']; rfl
      have hrep : signedUnitOf N (wordIterSquare N x (m + 1)) hsucc_u =
          signedUnitOf N (wordIterSquare N x m) hm_u *
            signedUnitOf N (wordIterSquare N x m) hm_u := by
        simp_rw [heq_mul]
        exact signedUnitOf_signedMul hm_u hm_u
      have hiter : ∀ (g : SignedUnit N) (k : ℕ),
          iterSquare (g * g) k = iterSquare g k * iterSquare g k := by
        intro g k
        induction k generalizing g with
        | zero => rfl
        | succ k ihk => simp only [iterSquare]; rw [← ihk]
      rw [hrep, hm_eq, iterSquare, hiter]
  have h1 := (hstep t).1
  have h2 := (hstep t).2
  rw [iterSquare_eq_eval, eval, ← signedUnitOf_signedPow hx (2 ^ t)] at h2
  exact signedUnitOf_inj h1 (isSignedUnit_signedPow hx (2 ^ t)) h2

/-- Iterative squaring preserves canonical signed-unit membership. -/
theorem isSignedUnit_wordIterSquare {N x : ℕ} (hx : isSignedUnit N x = true) (t : ℕ) :
    isSignedUnit N (wordIterSquare N x t) = true := by
  rw [wordIterSquare_eq_signedPow hx]
  exact isSignedUnit_signedPow hx _

private theorem iterSquare_signedUnitOf_two_pow {N x t : ℕ} (hx : isSignedUnit N x = true)
    (hμ : isSignedUnit N (wordIterSquare N x (2 ^ t)) = true) :
    iterSquare (signedUnitOf N x hx) (2 ^ t) = signedUnitOf N (wordIterSquare N x (2 ^ t)) hμ := by
  rw [iterSquare_eq_eval, eval, ← signedUnitOf_signedPow hx (2 ^ (2 ^ t))]
  exact signedUnitOf_congr _ hμ (wordIterSquare_eq_signedPow hx (2 ^ t)).symm

/-- Exact bridge from `wordProve` to `Protocols.PietrzakVDF.prove` over `SignedUnit N`. -/
theorem wordProve_spec {N k x : ℕ} (hx : isSignedUnit N x = true) (r : List ℕ)
    (hr : r.length = k) :
    (∀ μ ∈ wordProve N k x r, isSignedUnit N μ = true) ∧
      ∀ (i : Fin k) (hμ : isSignedUnit N ((wordProve N k x r)[i.val]'(by
          rw [wordProve_length]; exact i.isLt)) = true),
        signedUnitOf N _ hμ =
          prove k (signedUnitOf N x hx) (fun j => r.getD j.val 0) i := by
  induction k generalizing x r with
  | zero =>
    refine ⟨(fun _ h => by cases h), (fun i _ => Fin.elim0 i)⟩
  | succ k ih =>
    cases r with
    | nil => simp at hr
    | cons r0 rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hr
      let μ0 := wordIterSquare N x (2 ^ k)
      have hμ0 : isSignedUnit N μ0 = true := isSignedUnit_wordIterSquare hx _
      let x' := signedMul N (signedPow N x r0) μ0
      have hx' : isSignedUnit N x' = true :=
        isSignedUnit_signedMul (isSignedUnit_signedPow hx r0) hμ0
      obtain ⟨ih_u, ih_eq⟩ := ih hx' rs hr
      refine ⟨(fun μ hmem => ?_), (fun i hμ => ?_)⟩
      · simp only [wordProve, List.headD_cons, List.tail_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact hμ0
        · exact ih_u μ hmem
      · rcases i with ⟨_ | j, hj⟩
        · have h0 : (wordProve N (k + 1) x (r0 :: rs))[0]'(by
              rw [wordProve_length]; exact hj) = μ0 := rfl
          have hfin : (⟨0, hj⟩ : Fin (k + 1)) = 0 := rfl
          rw [signedUnitOf_congr hμ hμ0 h0, prove, hfin, Fin.cons_zero]
          exact (iterSquare_signedUnitOf_two_pow hx hμ0).symm
        · have htail : Fin.tail (fun m : Fin (k + 1) => (r0 :: rs).getD m.val 0) =
              fun m : Fin k => rs.getD m.val 0 := rfl
          have h0_r : (r0 :: rs).getD (0 : Fin (k + 1)).val 0 = r0 := rfl
          have hsucc_lt : j < (wordProve N k x' rs).length := by
            rw [wordProve_length]; exact Nat.lt_of_succ_lt_succ hj
          have hsucc_val : (wordProve N (k + 1) x (r0 :: rs))[j + 1]'(by
              rw [wordProve_length]; exact hj) = (wordProve N k x' rs)[j]'hsucc_lt := rfl
          have hx'eq : signedUnitOf N x' hx' =
              signedUnitOf N x hx ^ r0 * iterSquare (signedUnitOf N x hx) (2 ^ k) := by
            dsimp only [x']
            rw [iterSquare_signedUnitOf_two_pow hx hμ0, ← signedUnitOf_signedPow hx r0,
              ← signedUnitOf_signedMul _ hμ0]
          have hfin : (⟨j + 1, hj⟩ : Fin (k + 1)) = Fin.succ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := rfl
          rw [signedUnitOf_congr hμ (ih_u _ (List.getElem_mem hsucc_lt)) hsucc_val,
            prove, hfin, Fin.cons_succ, h0_r, htail, ← hx'eq]
          exact ih_eq ⟨j, Nat.lt_of_succ_lt_succ hj⟩ _

private theorem wordVerify_iff_aux {N k : ℕ} (π r : List ℕ)
    (hπlen : π.length = k) (hrlen : r.length = k)
    (hπu : ∀ μ ∈ π, isSignedUnit N μ = true) (init : ℕ × ℕ) (hi1 : isSignedUnit N init.1 = true)
    (hi2 : isSignedUnit N init.2 = true) :
    (let final := (π.zip r).foldl (fun cur p => wordFold N cur p.1 p.2) init
     final.2 = signedMul N final.1 final.1) ↔
      verify k ⟨signedUnitOf N init.1 hi1, signedUnitOf N init.2 hi2⟩
        (fun j : Fin k => r.getD j.val 0)
        (fun j : Fin k =>
          signedUnitOf N (π[j.val]'(by rw [hπlen]; exact j.isLt))
            (hπu _ (List.getElem_mem (by rw [hπlen]; exact j.isLt)))) := by
  induction k generalizing π r init hi1 hi2 with
  | zero =>
    cases π with
    | cons => simp at hπlen
    | nil =>
      cases r with
      | cons => simp at hrlen
      | nil =>
        simp only [List.zip_nil_left, List.foldl_nil, verify, sq]
        rw [← signedUnitOf_signedMul hi1 hi1]
        exact ⟨fun h => by simp [h],
          fun h => signedUnitOf_inj hi2 (isSignedUnit_signedMul hi1 hi1) h⟩
  | succ k ih =>
    cases π with
    | nil => simp at hπlen
    | cons μ π' =>
      cases r with
      | nil => simp at hrlen
      | cons r0 r' =>
        simp only [List.length_cons, Nat.succ.injEq] at hπlen hrlen
        have hμ : isSignedUnit N μ = true := hπu μ (List.mem_cons_self ..)
        have hπ'u : ∀ m ∈ π', isSignedUnit N m = true :=
          fun m hm => hπu m (List.mem_cons_of_mem _ hm)
        let next := wordFold N init μ r0
        have hn1 : isSignedUnit N next.1 = true :=
          isSignedUnit_signedMul (isSignedUnit_signedPow hi1 r0) hμ
        have hn2 : isSignedUnit N next.2 = true :=
          isSignedUnit_signedMul (isSignedUnit_signedPow hμ r0) hi2
        have hfold_eq : foldInstance ⟨signedUnitOf N init.1 hi1, signedUnitOf N init.2 hi2⟩
            (signedUnitOf N μ hμ) r0 = ⟨signedUnitOf N next.1 hn1, signedUnitOf N next.2 hn2⟩ := by
          simp only [foldInstance, next, wordFold, VdfInstance.mk.injEq]
          exact ⟨by rw [← signedUnitOf_signedPow hi1 r0, ← signedUnitOf_signedMul _ hμ],
            by rw [← signedUnitOf_signedPow hμ r0, ← signedUnitOf_signedMul _ hi2]⟩
        have htail_r : Fin.tail (fun j : Fin (k + 1) => (r0 :: r').getD j.val 0) =
            fun j : Fin k => r'.getD j.val 0 := rfl
        have htail_π : Fin.tail (fun j : Fin (k + 1) =>
            signedUnitOf N ((μ :: π')[j.val]'(by simp only [List.length_cons, hπlen]; exact j.isLt))
              (hπu _ (List.getElem_mem (by simp only [List.length_cons, hπlen]; exact j.isLt)))) =
            fun j : Fin k =>
              signedUnitOf N (π'[j.val]'(by rw [hπlen]; exact j.isLt))
                (hπ'u _ (List.getElem_mem (by rw [hπlen]; exact j.isLt))) := rfl
        have h0_r : (r0 :: r').getD (0 : Fin (k + 1)).val 0 = r0 := rfl
        have h0_eq : ∀ hpf,
            signedUnitOf N ((μ :: π')[(0 : Fin (k + 1)).val]'hpf)
              (hπu _ (List.getElem_mem hpf)) = signedUnitOf N μ hμ := fun _ => rfl
        simp only [List.zip_cons_cons, List.foldl_cons, verify]
        rw [htail_r, htail_π, h0_r, h0_eq, hfold_eq]
        exact ih π' r' hπlen hrlen hπ'u next hn1 hn2

/-- Exact equivalence between `wordVerify` and `Protocols.PietrzakVDF.verify` over
`SignedUnit N`. -/
theorem wordVerify_iff {k : ℕ} {claim : VdfClaim} {proof : VdfProof} {r : List ℕ} :
    wordVerify k claim proof r = true ↔
      ∃ (hx : isSignedUnit claim.modulus claim.x = true)
        (hy : isSignedUnit claim.modulus claim.y = true)
        (hπlen : proof.midpoints.length = k)
        (_hrlen : r.length = k)
        (hπu : ∀ μ ∈ proof.midpoints, isSignedUnit claim.modulus μ = true),
        verify k ⟨signedUnitOf claim.modulus claim.x hx, signedUnitOf claim.modulus claim.y hy⟩
          (fun j : Fin k => r.getD j.val 0)
          (fun j : Fin k =>
            signedUnitOf claim.modulus
              (proof.midpoints[j.val]'(by rw [hπlen]; exact j.isLt))
              (hπu _ (List.getElem_mem (by rw [hπlen]; exact j.isLt)))) := by
  unfold wordVerify
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨hx, hy⟩, hπlen⟩, hrlen⟩, hπu⟩, hfin⟩
    have hinit : (absMod claim.modulus claim.x, absMod claim.modulus claim.y) =
        (claim.x, claim.y) :=
      Prod.ext (isSignedUnit_absMod hx) (isSignedUnit_absMod hy)
    rw [hinit] at hfin
    refine ⟨hx, hy, hπlen, hrlen, hπu, ?_⟩
    exact (wordVerify_iff_aux proof.midpoints r hπlen hrlen hπu
      (claim.x, claim.y) hx hy).mp hfin
  · rintro ⟨hx, hy, hπlen, hrlen, hπu, hver⟩
    refine ⟨⟨⟨⟨⟨hx, hy⟩, hπlen⟩, hrlen⟩, hπu⟩, ?_⟩
    have hinit : (absMod claim.modulus claim.x, absMod claim.modulus claim.y) =
        (claim.x, claim.y) :=
      Prod.ext (isSignedUnit_absMod hx) (isSignedUnit_absMod hy)
    rw [hinit]
    exact (wordVerify_iff_aux proof.midpoints r hπlen hrlen hπu
      (claim.x, claim.y) hx hy).mpr hver

/-- **Deterministic completeness**: for every canonical unit `x`, round count `k`, and challenge
list `r` of length `k`, `wordProve` is accepted by `wordVerify` on `wordEval N k x`. -/
theorem wordVerify_wordProve {N k x : ℕ} (hx : isSignedUnit N x = true)
    {r : List ℕ} (hr : r.length = k) :
    wordVerify k ⟨N, x, wordEval N k x⟩ ⟨wordProve N k x r⟩ r = true := by
  have hy : isSignedUnit N (wordEval N k x) = true := isSignedUnit_wordIterSquare hx _
  obtain ⟨hπu, hπeq⟩ := wordProve_spec hx r hr
  refine wordVerify_iff.mpr ⟨hx, hy, wordProve_length N k x r, hr, hπu, ?_⟩
  have hy_eval : signedUnitOf N (wordEval N k x) hy = eval (signedUnitOf N x hx) (2 ^ k) := by
    rw [eval, ← signedUnitOf_signedPow hx (2 ^ (2 ^ k))]
    exact signedUnitOf_congr hy _ (wordIterSquare_eq_signedPow hx (2 ^ k))
  have hπ_vec : (fun j : Fin k =>
      signedUnitOf N ((wordProve N k x r)[j.val]'(by rw [wordProve_length]; exact j.isLt))
        (hπu _ (List.getElem_mem (by rw [wordProve_length]; exact j.isLt)))) =
      prove k (signedUnitOf N x hx) (fun j => r.getD j.val 0) := by
    funext j; exact hπeq j _
  rw [hy_eval, hπ_vec]
  exact verify_prove k (signedUnitOf N x hx) (fun j => r.getD j.val 0)

/-! ### Interactive public-coin verifier and Fiat–Shamir ROM prover/verifier -/

/-- Sample `k` uniform `w`-bit challenges decoded to `ℕ` via `ofBits`. -/
@[expose] noncomputable def pietrzakSampleChallenges (w k : ℕ) : ProbComp (List ℕ) :=
  OracleComp.replicate k ((fun bits => ofBits (List.ofFn bits)) <$> ProbComp.uniform (BitString w))

/-- **Interactive public-coin completeness**: sampling `k` uniform `w`-bit challenges and running
`wordProve` produces a proof accepted by `wordVerify` with probability `1`. -/
theorem pietrzakInteractive_complete (w k : ℕ) {N x : ℕ} (hx : isSignedUnit N x = true) :
    ProbComp.eval (do
      let r ← pietrzakSampleChallenges w k
      let π := wordProve N k x r
      return wordVerify k ⟨N, x, wordEval N k x⟩ ⟨π⟩ r) = PMF.pure true := by
  rw [ProbComp.eval_bind]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
    fun r hr => ?_).trans (PMF.bind_const _ _)
  rw [pietrzakSampleChallenges, ProbComp.mem_support_replicate_iff] at hr
  simp only [wordVerify_wordProve hx hr.1, ProbComp.eval_pure]

/-- Single-channel word random oracle lazy handler returning `w`-bit challenge words from
`Protocols.ROMSignature.oracle (BitString w)`. -/
@[expose] noncomputable def wordHashHandler (w : ℕ) :
    Unit × List Bool → StateT (List (List Bool × BitString w)) PMF (List Bool)
  | (_, query) => List.ofFn <$> Protocols.ROMSignature.oracle (BitString w) query

/-- Query the single-channel word random oracle with a bounded `w`-bit take and decode the reply
to `ℕ` via `ofBits`. -/
@[expose] def challengeQueryWord (w : ℕ) (queryWord : List Bool) : FunctionOracleComp Unit ℕ :=
  (fun reply => ofBits (reply.take w)) <$> ProbOracleComp.query ((), queryWord)

/-- One Fiat–Shamir verification halving step on `(round, (x, y))`. -/
@[expose] def wordFSVerifyStep (w N : ℕ) (proof : VdfProof) :
    ℕ × (ℕ × ℕ) → FunctionOracleComp Unit (ℕ × (ℕ × ℕ))
  | (roundIdx, cur) => do
    let μ := proof.midpoints.getD roundIdx 0
    let r ← challengeQueryWord w (encVdfChallengeQuery ⟨N, roundIdx, cur.1, cur.2, μ⟩)
    return (roundIdx + 1, wordFold N cur μ r)

/-- Fiat–Shamir non-interactive verifier (`wordFSVerify`): checks canonical unit membership and
midpoint count first, then queries `H` sequentially at `encVdfChallengeQuery`
and checks the base squaring relation after `k` halvings. -/
@[expose] def wordFSVerify (w k : ℕ) (claim : VdfClaim) (proof : VdfProof) :
    FunctionOracleComp Unit Bool :=
  if isSignedUnit claim.modulus claim.x &&
      isSignedUnit claim.modulus claim.y &&
      decide (proof.midpoints.length = k) &&
      proof.midpoints.all (isSignedUnit claim.modulus) then do
    let (_, (finalX, finalY)) ← OracleComp.iterate k (wordFSVerifyStep w claim.modulus proof)
      (0, (absMod claim.modulus claim.x, absMod claim.modulus claim.y))
    return decide (finalY = signedMul claim.modulus finalX finalX)
  else
    return false

/-- One Fiat–Shamir prover halving step on `((round, (x, y)), midpoints)`. -/
@[expose] def wordFSProveStep (w k N : ℕ) :
    (ℕ × (ℕ × ℕ)) × List ℕ → FunctionOracleComp Unit ((ℕ × (ℕ × ℕ)) × List ℕ)
  | ((j, (curX, curY)), midpoints) => do
    let μ := wordIterSquare N curX (2 ^ (k - 1 - j))
    let r ← challengeQueryWord w (encVdfChallengeQuery ⟨N, j, curX, curY, μ⟩)
    return ((j + 1, wordFold N (curX, curY) μ r), midpoints ++ [μ])

/-- Fiat–Shamir non-interactive prover (`wordFSProve`): initializes `y = wordEval N k x` and
iterates `k` halving rounds via `wordFSProveStep`. -/
@[expose] def wordFSProve (w k N x : ℕ) : FunctionOracleComp Unit VdfProof := do
  let y := wordEval N k x
  let res ← OracleComp.iterate k (wordFSProveStep w k N) ((0, (absMod N x, y)), [])
  return ⟨res.2⟩

/-! ### Efficiency certificates and Fiat–Shamir completeness -/

private theorem isQueryBounded_wordFSVerifyStep (w N : ℕ) (proof : VdfProof)
    (st : ℕ × (ℕ × ℕ)) : ProbOracleComp.IsQueryBounded (wordFSVerifyStep w N proof st) 1 := by
  rcases st with ⟨roundIdx, cur⟩
  unfold wordFSVerifyStep challengeQueryWord
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)).bind
    fun _ => OracleComp.IsCostBounded.pure _ 0

theorem wordFSVerify_queryBound (w k : ℕ) (claim : VdfClaim) (proof : VdfProof) :
    ProbOracleComp.IsQueryBounded (wordFSVerify w k claim proof) k := by
  unfold wordFSVerify
  split_ifs
  · simpa only [Nat.mul_one, Nat.add_zero] using
      (OracleComp.IsCostBounded.iterate
        (isQueryBounded_wordFSVerifyStep w claim.modulus proof) k _).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0
  · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le k)

private theorem isOraclePPTOn_challengeQueryWord {α : Type} {encIn : α ↪ List Bool}
    {w : α → ℕ} {q : α → List Bool}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hq : ComputableInPolyTime q encIn encBits) :
    IsOraclePPTOn encIn encNat (fun a => challengeQueryWord (w a) (q a)) :=
  (IsOraclePPTOn.query_take () hq hw).map ComputableInPolyTime.bitsToNat

attribute [local fun_prop] isOraclePPTOn_challengeQueryWord

private theorem isOraclePPTOn_wordFSVerifyStep :
    IsOraclePPTOn
      (encProd (encProd (encProd encUnary encUnary) (encProd encVdfClaim encVdfProof))
        (encProd encUnary (encProd encNat encNat)))
      (encProd encUnary (encProd encNat encNat))
      (fun p => wordFSVerifyStep p.1.1.1 p.1.2.1.modulus p.1.2.2 p.2) := by
  realize_ppt [wordFSVerifyStep]

private theorem isOraclePPTOn_wordFSVerifyLoop :
    IsOraclePPTOn (encProd (encProd encUnary encUnary) (encProd encVdfClaim encVdfProof))
      (encProd encUnary (encProd encNat encNat))
      (fun p => OracleComp.iterate p.1.2 (wordFSVerifyStep p.1.1 p.2.1.modulus p.2.2)
        (0, (absMod p.2.1.modulus p.2.1.x, absMod p.2.1.modulus p.2.1.y))) := by
  let encIn := encProd (encProd encUnary encUnary) (encProd encVdfClaim encVdfProof)
  refine (IsOraclePPTOn.iterateWith_spec (by polytime) (by polytime) isOraclePPTOn_wordFSVerifyStep
    (fun a i st => i ≤ a.1.2 ∧ st.1 = i ∧ st.2.1 ≤ a.2.1.modulus ∧ st.2.2 ≤ a.2.1.modulus)
    (fun a => ⟨Nat.zero_le _, rfl,
      by have := absMod_le_half a.2.1.modulus a.2.1.x; dsimp only; omega,
      by have := absMod_le_half a.2.1.modulus a.2.1.y; dsimp only; omega⟩)
    (fun a i st hi ⟨_, h1, _⟩ next hnext => by
      rcases st with ⟨roundIdx, cur⟩
      simp only [wordFSVerifyStep] at hnext
      supp_cases hnext with ⟨r, -, rfl⟩
      have hbd := wordFold_le_modulus a.2.1.modulus cur (a.2.2.midpoints.getD roundIdx 0) r
      exact ⟨hi, by omega, hbd.1, hbd.2⟩)
    (size := fun a => 6 * ((encIn a).length + 1)) (by growth_poly)
    (fun a i st hi ⟨_, h1, h2, h3⟩ => by
      have := length_encNat_mono h2
      have := length_encNat_mono h3
      enc_len [encIn, encVdfClaim_apply, h1])).1

/-- Uniform strict oracle PPT certificate for `wordFSVerify` (polynomial in `(w, k, claim, proof)`,
with no bound on `2 ^ k`). -/
@[fun_prop]
theorem isOraclePPTOn_wordFSVerify :
    IsOraclePPTOn (encProd (encProd encUnary encUnary) (encProd encVdfClaim encVdfProof)) encBool
      (fun p => wordFSVerify p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hloop := isOraclePPTOn_wordFSVerifyLoop
  realize_ppt [wordFSVerify]

private theorem length_encList_nat_le (l : List ℕ) (N : ℕ) (h : ∀ m ∈ l, m ≤ N) :
    (encList encNat l).length ≤ l.length * (2 * (encNat N).length + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_delimit, List.length_cons]
    have ha := length_encNat_mono (h a (List.mem_cons_self ..))
    have hl := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
    nlinarith

private theorem computableInPolyTime_wordFSProve_exp {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × (ℕ × ℕ)) × List ℕ) =>
        2 ^ (rounds p.1.1.1 - 1 - p.2.1.1))
      (encProd (encProd (encProd encUnary encUnary) (encProd encNat encNat))
        (encProd (encProd encUnary (encProd encNat encNat)) (encList encNat)))
      encUnary := by
  let encIn := encProd (encProd (encProd encUnary encUnary) (encProd encNat encNat))
    (encProd (encProd encUnary (encProd encNat encNat)) (encList encNat))
  obtain ⟨c, d, hle⟩ := hbudget.exists_le
  refine ComputableInPolyTime.two_pow_unary (by polytime) (PolyBounded.of_forall_le c d fun p => ?_)
  refine (Nat.pow_le_pow_right (by decide) (by omega)).trans ((hle p.1.1.1).trans ?_)
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len [encIn, id_eq]) d)

private theorem isOraclePPTOn_wordFSProveStep {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    IsOraclePPTOn
      (encProd (encProd (encProd encUnary encUnary) (encProd encNat encNat))
        (encProd (encProd encUnary (encProd encNat encNat)) (encList encNat)))
      (encProd (encProd encUnary (encProd encNat encNat)) (encList encNat))
      (fun p => wordFSProveStep p.1.1.2 (rounds p.1.1.1) p.1.2.1 p.2) := by
  have hexp := computableInPolyTime_wordFSProve_exp hrounds hbudget
  have hexp' := hexp.comp (ComputableInPolyTime.fst _ encNat)
  realize_ppt [wordFSProveStep]

private theorem isOraclePPTOn_wordFSProveLoop {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    IsOraclePPTOn (encProd (encProd encUnary encUnary) (encProd encNat encNat))
      (encProd (encProd encUnary (encProd encNat encNat)) (encList encNat))
      (fun p => OracleComp.iterate (rounds p.1.1) (wordFSProveStep p.1.2 (rounds p.1.1) p.2.1)
        ((0, (absMod p.2.1 p.2.2, wordEval p.2.1 (rounds p.1.1) p.2.2)), [])) := by
  let encIn := encProd (encProd encUnary encUnary) (encProd encNat encNat)
  have heval := computableInPolyTime_wordEval hrounds hbudget
  have hcount : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => rounds p.1.1) encIn encUnary :=
    by polytime
  have hsize : PolyBounded (fun a => (encIn a).length)
      (fun a => 4 * rounds a.1.1 + 12 * (encIn a).length +
        rounds a.1.1 * (2 * (encIn a).length + 1) + 8) := by
    growth_poly
  refine (IsOraclePPTOn.iterateWith_spec hcount (by polytime)
    (isOraclePPTOn_wordFSProveStep hrounds hbudget)
    (fun a i st => i ≤ rounds a.1.1 ∧ st.1.1 = i ∧
      st.1.2.1 ≤ a.2.1 ∧ st.1.2.2 ≤ a.2.1 ∧ st.2.length = i ∧ ∀ m ∈ st.2, m ≤ a.2.1)
    (fun a => ⟨Nat.zero_le _, rfl,
      by have := absMod_le_half a.2.1 a.2.2; dsimp only; omega,
      wordIterSquare_le _ _ _, rfl, fun _ h => by cases h⟩)
    (fun a i st hi ⟨_, h1, _, _, hlen, hm⟩ next hnext => by
      rcases st with ⟨⟨j, cur⟩, mids⟩
      dsimp only [wordFSProveStep] at hnext
      supp_cases hnext with ⟨r, -, rfl⟩
      dsimp only at h1 hlen hm
      have hμ := wordIterSquare_le a.2.1 cur.1 (2 ^ (rounds a.1.1 - 1 - j))
      have hbd := wordFold_le_modulus a.2.1 cur
        (wordIterSquare a.2.1 cur.1 (2 ^ (rounds a.1.1 - 1 - j))) r
      refine ⟨hi, by simp [h1], hbd.1, hbd.2, by simp [hlen], fun m hmem => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hm m hmem
      · exact hμ)
    hsize fun a i st hi ⟨_, h1, h2, h3, hlen, hm⟩ => by
      have hNle : (encNat a.2.1).length ≤ (encIn a).length := by enc_len [encIn]
      have hpair : (encProd encNat encNat st.1.2).length ≤ 3 * (encNat a.2.1).length + 1 :=
        length_encProd_nat_le h2 h3
      have hlist : (encList encNat st.2).length ≤ rounds a.1.1 * (2 * (encIn a).length + 1) :=
        (length_encList_nat_le st.2 a.2.1 hm).trans
          (Nat.mul_le_mul (by omega) (by omega))
      have hst : (encProd (encProd encUnary (encProd encNat encNat)) (encList encNat) st).length ≤
          4 * st.1.1 + 2 * (encProd encNat encNat st.1.2).length +
            (encList encNat st.2).length + 3 := by
        enc_len
      omega).1

/-- Uniform strict oracle PPT certificate for `wordFSProve` when `2 ^ rounds n` is polynomially
bounded. -/
theorem isOraclePPTOn_wordFSProve {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    IsOraclePPTOn (encProd (encProd encUnary encUnary) (encProd encNat encNat)) encVdfProof
      (fun p => wordFSProve p.1.2 (rounds p.1.1) p.2.1 p.2.2) := by
  have hloop := isOraclePPTOn_wordFSProveLoop hrounds hbudget
  realize_ppt [wordFSProve]

private theorem runWith_challengeQueryWord_mem {w : ℕ} {q : List Bool}
    {c c' : List (List Bool × BitString w)} {r : ℕ}
    (h : (r, c') ∈ (ProbOracleComp.runWith (wordHashHandler w)
      (challengeQueryWord w q) c).support) :
    (∀ q' d', c.lookup q' = some d' → c'.lookup q' = some d') ∧
      ∃ bits : BitString w, c'.lookup q = some bits ∧ r = ofBits (List.ofFn bits) := by
  change (r, c') ∈ (PMF.map (Prod.map (fun word => ofBits (word.take w)) id)
    (PMF.map (Prod.map List.ofFn id)
      ((Protocols.ROMSignature.oracle (BitString w) q).run c))).support at h
  supp_cases h with ⟨⟨word, c''⟩, ⟨⟨bits, c'''⟩, hor, h1⟩, h2⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  have hmono_lu :
      (∀ q' d', @List.lookup _ _ instBEqOfDecidableEq q' c = some d' →
        @List.lookup _ _ instBEqOfDecidableEq q' c''' = some d') ∧
      @List.lookup _ _ instBEqOfDecidableEq q c''' = some bits := by
    cases hlookup : @List.lookup _ _ instBEqOfDecidableEq q c with
    | some d =>
      rw [Protocols.ROMSignature.run_oracle_of_lookup_eq_some hlookup] at hor
      supp_cases hor
      exact ⟨fun _ _ h => h, hlookup⟩
    | none =>
      rw [Protocols.ROMSignature.run_oracle_of_lookup_eq_none hlookup] at hor
      supp_cases hor
      refine ⟨fun q' d' hq' => ?_, by simp⟩
      by_cases hqq' : q' = q
      · simp [hqq', hlookup] at hq'
      · simpa [List.lookup_cons, @beq_false_of_ne (List Bool) instBEqOfDecidableEq _ q' q hqq']
          using hq'
  simp only [List.lookup_beq_congr List.instBEq instBEqOfDecidableEq, id_eq]
  exact ⟨hmono_lu.1, bits, hmono_lu.2, by simp [List.take_of_length_le]⟩

private theorem runWith_challengeQueryWord_of_lookup {w : ℕ} {q : List Bool}
    {c : List (List Bool × BitString w)} {bits : BitString w} (hlu : c.lookup q = some bits) :
    ProbOracleComp.runWith (wordHashHandler w) (challengeQueryWord w q) c =
      PMF.pure (ofBits (List.ofFn bits), c) := by
  change (PMF.map (Prod.map (fun word : List Bool => ofBits (word.take w)) id)
    (PMF.map (Prod.map List.ofFn id)
      ((Protocols.ROMSignature.oracle (BitString w) q).run c))) = _
  have hlu' : @List.lookup _ _ instBEqOfDecidableEq q c = some bits := by
    simpa only [List.lookup_beq_congr List.instBEq instBEqOfDecidableEq] using hlu
  rw [Protocols.ROMSignature.run_oracle_of_lookup_eq_some hlu', PMF.pure_map, PMF.pure_map]
  simp [List.take_of_length_le]

private theorem runWith_wordFSProve_step_tail (k N x m : ℕ)
    (hm : m + 1 ≤ k) (st0 : (ℕ × (ℕ × ℕ)) × List ℕ)
    (rList : List ℕ) (htail0 : ∀ rTail : List ℕ, rTail.length = k - m →
      st0.2 ++ wordProve N (k - m) st0.1.2.1 rTail = wordProve N k x (rList ++ rTail))
    (rm : ℕ) (rTail : List ℕ) (hrTail : rTail.length = k - (m + 1)) :
    let μ_m := wordIterSquare N st0.1.2.1 (2 ^ (k - 1 - m))
    (st0.2 ++ [μ_m]) ++ wordProve N (k - (m + 1))
        (wordFold N st0.1.2 μ_m rm).1 rTail =
      wordProve N k x ((rList ++ [rm]) ++ rTail) := by
  have hsub : k - m = (k - (m + 1)) + 1 := by omega
  have hexp : k - (m + 1) = k - 1 - m := by omega
  have hpr := htail0 (rm :: rTail) (by simp [hrTail]; omega)
  rw [hsub] at hpr
  simp only [wordProve, List.headD_cons, List.tail_cons, hexp] at hpr
  rw [hexp]
  simpa only [List.append_assoc, List.singleton_append, wordFold] using hpr

private theorem runWith_wordFSProve_invariant (w k N x : ℕ) (hx : isSignedUnit N x = true)
    (m : ℕ) (hm : m ≤ k) (c : List (List Bool × BitString w))
    (st : (ℕ × (ℕ × ℕ)) × List ℕ) (c' : List (List Bool × BitString w))
    (h : (st, c') ∈ (ProbOracleComp.runWith (wordHashHandler w)
      (OracleComp.iterate m (wordFSProveStep w k N)
        ((0, (absMod N x, wordEval N k x)), [])) c).support) :
    (∀ q d, c.lookup q = some d → c'.lookup q = some d) ∧
      st.1.1 = m ∧ st.2.length = m ∧
      (∀ μ ∈ st.2, isSignedUnit N μ = true) ∧
      isSignedUnit N st.1.2.1 = true ∧ isSignedUnit N st.1.2.2 = true ∧
      (∃ r : List ℕ, r.length = m ∧
        (∀ rTail : List ℕ, rTail.length = k - m →
          st.2 ++ wordProve N (k - m) st.1.2.1 rTail = wordProve N k x (r ++ rTail)) ∧
        st.1.2 = (st.2.zip r).foldl (fun cur p => wordFold N cur p.1 p.2) (x, wordEval N k x)) ∧
      (∀ (extra : List ℕ) (cFinal : List (List Bool × BitString w)),
        (∀ q d, c'.lookup q = some d → cFinal.lookup q = some d) →
        ProbOracleComp.runWith (wordHashHandler w)
          (OracleComp.iterate m (wordFSVerifyStep w N ⟨st.2 ++ extra⟩) (0, (x, wordEval N k x)))
          cFinal = PMF.pure ((m, st.1.2), cFinal)) := by
  have hy0 : isSignedUnit N (wordEval N k x) = true := isSignedUnit_wordIterSquare hx _
  induction m generalizing st c' with
  | zero =>
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure] at h
    supp_cases h
    refine ⟨fun _ _ hd => hd, rfl, rfl, (fun _ hmem => by cases hmem),
      by simpa [isSignedUnit_absMod hx] using hx, hy0,
      ⟨[], rfl, fun _ _ => by simp [isSignedUnit_absMod hx],
        Prod.ext (isSignedUnit_absMod hx) rfl⟩,
      fun _ _ _ => by simp [OracleComp.iterate_zero, isSignedUnit_absMod hx]⟩
  | succ m ih =>
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind] at h
    supp_cases h with ⟨⟨⟨⟨j0, x0, y0⟩, mids0⟩, c0⟩, h0, hstep⟩
    obtain ⟨hmono0, hm0, hlen0, hμs0, hx0, hy_0, ⟨r0, hrlen0, htail0, hfold0⟩, hver0⟩ :=
      ih (Nat.le_of_succ_le hm) _ c0 h0
    simp only [wordFSProveStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] at hstep
    supp_cases hstep with ⟨⟨r_m, c1⟩, hq, heq_st⟩
    rcases heq_st with ⟨rfl, rfl⟩
    obtain ⟨hmono1, bits_m, hlu_m, hr_eq⟩ := runWith_challengeQueryWord_mem hq
    let μ_m := wordIterSquare N x0 (2 ^ (k - 1 - j0))
    have hμm : isSignedUnit N μ_m = true := isSignedUnit_wordIterSquare hx0 _
    dsimp only at hm0 hlen0
    refine ⟨fun q d hd => hmono1 q d (hmono0 q d hd), by simp [hm0], by simp [hlen0], ?_,
      isSignedUnit_signedMul (isSignedUnit_signedPow hx0 _) hμm,
      isSignedUnit_signedMul (isSignedUnit_signedPow hμm _) hy_0,
      ⟨r0 ++ [r_m], by simp [hrlen0],
        fun rTail hrTail => by
          simpa only [hm0] using runWith_wordFSProve_step_tail k N x m hm
            ((j0, (x0, y0)), mids0) r0 htail0 r_m rTail hrTail,
        by
          rw [List.zip_append (by rw [hlen0, hrlen0]), List.foldl_append, ← hfold0]
          simp [wordFold]⟩,
      fun extra cFinal hcFinal => ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hμs0 z hz
      · exact (List.mem_singleton.mp hz) ▸ hμm
    · rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind,
        show mids0 ++ [μ_m] ++ extra = mids0 ++ (μ_m :: extra) by simp [List.append_assoc],
        hver0 (μ_m :: extra) cFinal fun q d hd => hcFinal q d (hmono1 q d hd), PMF.pure_bind]
      simp only [wordFSVerifyStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
      have hgetD : (mids0 ++ (μ_m :: extra)).getD m 0 = μ_m := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen0]
        simp
      have hlu_final : cFinal.lookup (encVdfChallengeQuery ⟨N, m, x0, y0, μ_m⟩) = some bits_m := by
        simpa only [hm0, μ_m] using hcFinal _ _ hlu_m
      rw [hm0, hgetD, runWith_challengeQueryWord_of_lookup hlu_final, ← hr_eq, PMF.pure_bind]
      dsimp only
      rw [← hm0]

/-- **Fiat–Shamir random-oracle completeness**: running `wordFSProve` and then `wordFSVerify`
sequentially against the shared lazy random oracle `wordHashHandler w` accepts with probability
`1`. -/
theorem wordPietrzakFS_complete (w k N x : ℕ) (hx : isSignedUnit N x = true)
    (cache : List (List Bool × BitString w)) :
    (do
      let (prf, cache') ← ProbOracleComp.runWith (wordHashHandler w) (wordFSProve w k N x) cache
      let (acc, _) ← ProbOracleComp.runWith (wordHashHandler w)
        (wordFSVerify w k ⟨N, x, wordEval N k x⟩ prf) cache'
      return acc) = PMF.pure true := by
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
    fun ⟨prf, cache'⟩ hprf => ?_).trans (PMF.bind_const _ _)
  simp only [wordFSProve, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] at hprf
  supp_cases hprf with ⟨⟨st, c1⟩, hloop, heq⟩
  rcases heq with ⟨rfl, rfl⟩
  obtain ⟨_, _, hlen, hμs, _, _, ⟨r, hrlen, htail, hfold⟩, hver⟩ :=
    runWith_wordFSProve_invariant w k N x hx k le_rfl cache st cache' hloop
  have hprf_eq : st.2 = wordProve N k x r := by
    simpa [Nat.sub_self, wordProve] using htail [] (by simp)
  have hy_val : isSignedUnit N (wordEval N k x) = true := isSignedUnit_wordIterSquare hx _
  have hcond : (isSignedUnit N x && isSignedUnit N (wordEval N k x) &&
      decide (st.2.length = k) && st.2.all (isSignedUnit N)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨hx, hy_val⟩, hlen⟩, hμs⟩
  have hacc := wordVerify_wordProve hx hrlen
  simp only [← hprf_eq, wordVerify, Bool.and_eq_true, decide_eq_true_eq, isSignedUnit_absMod hx,
    isSignedUnit_absMod hy_val, ← hfold] at hacc
  have hloop_ver := by simpa only [List.append_nil] using hver [] cache' (fun _ _ hd => hd)
  simp only [wordFSVerify, hcond, ↓reduceIte, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, isSignedUnit_absMod hx, isSignedUnit_absMod hy_val,
    hloop_ver, PMF.pure_bind, hacc.2, decide_true]

end PietrzakVDF

end Cslib.Crypto
