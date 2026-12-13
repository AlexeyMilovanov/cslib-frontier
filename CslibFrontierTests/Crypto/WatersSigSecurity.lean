/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.WatersSig
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.Pairing

/-!
# Waters (2005) Standard-Model Signatures: Clients and Boundary Tests

An ordinary `module` client of `CslibFrontier.Crypto.Computational.WatersSig`:

1. **Decodable pairing fixture:** reuses `primeDecodablePairing` (`DecodablePairingGroupFamily`)
   and `d7` from `CslibFrontierTests.Crypto.Pairing` (`PrimeFieldGroups`), with `G₁ = G₀.self`.
2. **Hashing and verification rejection boundaries:** checks concrete `watersHashWord` and
   `watersVerify` acceptance over `ZMod 7` alongside rejection of wrong messages, wrong lengths,
   tampered signatures, non-canonical bitstrings, and out-of-range residues.
3. **Waters counting bounds:** checks concrete `watersF`, `watersJMod`, and
   `inv_le_prob_watersGood`.
4. **Adaptive forger:** certifies an adaptive `IsOraclePPT` forger (`watersAdaptiveForger`)
   over `primeDecodablePairing` and `d7`.
-/

set_option linter.privateModule false

noncomputable section

namespace CslibFrontierTests.Crypto.WatersSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DecodablePairingGroupFamily
open Cslib.Crypto.Waters Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped ENNReal NNReal

/-! ### Decodable symmetric pairing fixture setup -/

private theorem primeDecodablePairing_sym :
    primeDecodablePairing.G₁ = primeDecodablePairing.G₀.self := rfl

private abbrev constD7 : ℕ → primeDecodablePairing.G₀.Desc := fun _ => d7

/-! ### Wire verification, concrete `ZMod 7` checks, and boundary rejections -/

-- Concrete Waters parameters over `ZMod 7`:
-- `n = 2`, `a = 2`, `b = 3` (`sk = 6`), `α' = 1`, `αs = [2, 4]`.
-- On `msg = [true, false]`, `H_W(msg) = 1 + 2 = 3`; with `r = 5`, `σ = (0, 5)` satisfies
-- `e(σ₁, 1) = 0 = 2 * 3 + 3 * 5 = e(g₁, g₂) + e(H_W(msg), σ₂)` modulo `7`.
private def pkD7 : List Bool :=
  (watersKeyPairOfExps primeDecodablePairing 2 d7 2 3 1 [2, 4]).1

private theorem pkD7_eq :
    pkD7 = encWatersPK ⟨2,
      primeDecodablePairing.G₀.encode d7 (2 : ZMod 7),
      primeDecodablePairing.G₀.encode d7 (3 : ZMod 7),
      primeDecodablePairing.G₀.encode d7 (1 : ZMod 7),
      [(2 : ZMod 7), (4 : ZMod 7)].map (primeDecodablePairing.G₀.encode d7)⟩ := by
  have hs (k : ℕ) : primeSMul (d7, k, (ZMod.val (1 : ZMod 7)).bits) =
      ((k : ZMod 7).val).bits := by
    have h := primeDecodablePairing.G₀.smul_encode d7 k (1 : ZMod 7)
    change primeSMul (d7, k, (ZMod.val (1 : ZMod 7)).bits) =
      (((k : ZMod 7) * (1 : ZMod 7)).val).bits at h
    simpa only [mul_one] using h
  change encWatersPK ⟨2,
      primeSMul (d7, 2, (ZMod.val (1 : ZMod 7)).bits),
      primeSMul (d7, 3, (ZMod.val (1 : ZMod 7)).bits),
      primeSMul (d7, 1, (ZMod.val (1 : ZMod 7)).bits),
      [primeSMul (d7, 2, (ZMod.val (1 : ZMod 7)).bits),
       primeSMul (d7, 4, (ZMod.val (1 : ZMod 7)).bits)]⟩ = _
  rw [hs 2, hs 3, hs 1, hs 4]
  rfl

private def sigD7Valid : List Bool :=
  encWatersSig ⟨primeDecodablePairing.G₀.encode d7 (0 : ZMod 7),
    primeDecodablePairing.G₀.encode d7 (5 : ZMod 7)⟩

example : watersHashWord primeDecodablePairing d7
    (primeDecodablePairing.G₀.encode d7 (1 : ZMod 7))
    ([(2 : ZMod 7), (4 : ZMod 7)].map (primeDecodablePairing.G₀.encode d7))
    [true, false] = primeDecodablePairing.G₀.encode d7 (3 : ZMod 7) := by
  rw [watersHashWord_encode_eq]
  congr 1

example : watersVerify primeDecodablePairing constD7 pkD7 [true, false] sigD7Valid = true := by
  rw [pkD7_eq]
  refine (watersVerify_eq_true_iff primeDecodablePairing primeDecodablePairing_sym constD7 2
    (2 : ZMod 7) (3 : ZMod 7) (1 : ZMod 7) [(2 : ZMod 7), (4 : ZMod 7)]
    [true, false] sigD7Valid).mpr ?_
  refine ⟨rfl, 0, 5, rfl, 2, 3, 3, by decide, by decide, by decide, 0, 5, by decide, by decide,
    by decide⟩

private theorem pkD7_verify_iff (msg sigWord : List Bool) :
    watersVerify primeDecodablePairing constD7 pkD7 msg sigWord = true ↔
      msg.length = 2 ∧
      ∃ σ₁ σ₂ : ZMod 7,
        sigWord = encWatersSig ⟨primeDecodablePairing.G₀.encode d7 σ₁,
          primeDecodablePairing.G₀.encode d7 σ₂⟩ ∧
        σ₁ = (2 : ZMod 7) * 3 +
          watersHashElem primeDecodablePairing d7 (1 : ZMod 7) [(2 : ZMod 7), (4 : ZMod 7)] msg *
            σ₂ := by
  have hv : watersVerify primeDecodablePairing constD7 (encWatersPK ⟨2,
      primeDecodablePairing.G₀.encode d7 (2 : ZMod 7),
      primeDecodablePairing.G₀.encode d7 (3 : ZMod 7),
      primeDecodablePairing.G₀.encode d7 (1 : ZMod 7),
      [(2 : ZMod 7), (4 : ZMod 7)].map (primeDecodablePairing.G₀.encode d7)⟩) msg sigWord = true ↔
      msg.length = [(2 : ZMod 7), 4].length ∧
      ∃ σ₁ σ₂ : ZMod 7,
        sigWord = encWatersSig ⟨primeDecodablePairing.G₀.encode d7 σ₁,
          primeDecodablePairing.G₀.encode d7 σ₂⟩ ∧
        ∃ sg₁ sg₂ sg₀ : ZMod 7,
          (2 : ZMod 7) = sg₁ • (1 : ZMod 7) ∧
          (3 : ZMod 7) = sg₂ • (1 : ZMod 7) ∧
          watersHashElem primeDecodablePairing d7 (1 : ZMod 7)
            [(2 : ZMod 7), (4 : ZMod 7)] msg = sg₀ • (1 : ZMod 7) ∧
          ∃ s₁ s₂ : ZMod 7,
            σ₁ = s₁ • (1 : ZMod 7) ∧
            σ₂ = s₂ • (1 : ZMod 7) ∧
            s₁ = sg₁ * sg₂ + sg₀ * s₂ :=
    watersVerify_eq_true_iff primeDecodablePairing primeDecodablePairing_sym constD7 2
      (2 : ZMod 7) (3 : ZMod 7) (1 : ZMod 7) [(2 : ZMod 7), (4 : ZMod 7)] msg sigWord
  rw [pkD7_eq, hv]
  constructor
  · rintro ⟨hlen, σ₁, σ₂, hsig, sg₁, sg₂, sg₀, hg₁, hg₂, hh, s₁, s₂, hs₁, hs₂, heq⟩
    refine ⟨hlen, σ₁, σ₂, hsig, ?_⟩
    rw [smul_eq_mul, mul_one] at hg₁ hg₂ hh hs₁ hs₂
    subst hg₁ hg₂ hs₁ hs₂
    rw [← hh] at heq
    exact heq
  · rintro ⟨hlen, σ₁, σ₂, hsig, heq⟩
    exact ⟨hlen, σ₁, σ₂, hsig, 2, 3,
      watersHashElem primeDecodablePairing d7 1 [2, 4] msg,
      by decide, by decide, by simp only [smul_eq_mul, mul_one],
      σ₁, σ₂, by simp only [smul_eq_mul, mul_one], by simp only [smul_eq_mul, mul_one], heq⟩

-- Negative boundary checks: wrong message, wrong message length, tampered signature,
-- non-canonical bitstring `[true, false]` (= 1), out-of-range residue `Nat.bits 8`, and unframed
-- signature word `[]` are all rejected.
example : watersVerify primeDecodablePairing constD7 pkD7 [false, true] sigD7Valid = false := by
  rw [Bool.eq_false_iff, ne_eq, pkD7_verify_iff]
  rintro ⟨_, σ₁, σ₂, hsig, heq⟩
  rcases WatersSig.mk.inj (encWatersSig.injective hsig) with ⟨h1, h2⟩
  have hσ₁ := primeDecodablePairing.G₀.encode_injective d7 h1
  have hσ₂ := primeDecodablePairing.G₀.encode_injective d7 h2
  subst hσ₁ hσ₂
  revert heq
  decide

example : watersVerify primeDecodablePairing constD7 pkD7 [true] sigD7Valid = false := by
  rw [Bool.eq_false_iff, ne_eq, pkD7_verify_iff]
  rintro ⟨hlen, _⟩
  contradiction

example : watersVerify primeDecodablePairing constD7 pkD7 [true, false]
    (encWatersSig ⟨primeDecodablePairing.G₀.encode d7 (1 : ZMod 7),
      primeDecodablePairing.G₀.encode d7 (5 : ZMod 7)⟩) = false := by
  rw [Bool.eq_false_iff, ne_eq, pkD7_verify_iff]
  rintro ⟨_, σ₁, σ₂, hsig, heq⟩
  rcases WatersSig.mk.inj (encWatersSig.injective hsig) with ⟨h1, h2⟩
  have hσ₁ := primeDecodablePairing.G₀.encode_injective d7 h1
  have hσ₂ := primeDecodablePairing.G₀.encode_injective d7 h2
  subst hσ₁ hσ₂
  revert heq
  decide

example : watersVerify primeDecodablePairing constD7 pkD7 [true, false]
    (encWatersSig ⟨Nat.bits 0, [true, false]⟩) = false := by
  rw [Bool.eq_false_iff, ne_eq, pkD7_verify_iff]
  rintro ⟨_, σ₁, σ₂, hsig, _⟩
  have hsig2 : [true, false] = (σ₂.val).bits :=
    congrArg WatersSig.sig2Word (encWatersSig.injective hsig)
  have hne : ∀ m < 7, m.bits ≠ [true, false] := by decide
  exact hne σ₂.val (ZMod.val_lt σ₂) hsig2.symm

example : watersVerify primeDecodablePairing constD7 pkD7 [true, false]
    (encWatersSig ⟨Nat.bits 8, Nat.bits 5⟩) = false := by
  rw [Bool.eq_false_iff, ne_eq, pkD7_verify_iff]
  rintro ⟨_, σ₁, σ₂, hsig, _⟩
  have hsig1 : Nat.bits 8 = (σ₁.val).bits :=
    congrArg WatersSig.sig1Word (encWatersSig.injective hsig)
  have hne : ∀ m < 7, m.bits ≠ Nat.bits 8 := by decide
  exact hne σ₁.val (ZMod.val_lt σ₁) hsig1.symm

example : watersVerify primeDecodablePairing constD7 pkD7 [true, false] [] = false := by
  rw [Bool.eq_false_iff, ne_eq, pkD7_verify_iff]
  rintro ⟨_, σ₁, σ₂, hsig, _⟩
  have hlen : (encWatersSig ⟨primeDecodablePairing.G₀.encode d7 σ₁,
      primeDecodablePairing.G₀.encode d7 σ₂⟩).length = 0 := by
    rw [← hsig]
    rfl
  simp only [encWatersSig_apply, length_encProd, encBits_apply] at hlen
  omega

-- Algebraic CDH consequence of `watersVerify_eq_true_iff` on a canonical `d7` instance when the
-- Waters exponent sum evaluates to `0`.
example (a b r : ZMod 7) :
    let pkWord := encWatersPK ⟨2, primeDecodablePairing.G₀.encode d7 (a • (1 : ZMod 7)),
      primeDecodablePairing.G₀.encode d7 (b • (1 : ZMod 7)),
      primeDecodablePairing.G₀.encode d7 ((0 : ZMod 7) • (1 : ZMod 7)),
      [(0 : ZMod 7) • (1 : ZMod 7), (1 : ZMod 7) • (1 : ZMod 7)].map
        (primeDecodablePairing.G₀.encode d7)⟩
    let sigWord := encWatersSig ⟨primeDecodablePairing.G₀.encode d7 (a * b),
      primeDecodablePairing.G₀.encode d7 r⟩
    watersVerify primeDecodablePairing constD7 pkWord [true, false] sigWord = true := by
  intro pkWord sigWord
  refine (watersVerify_eq_true_iff primeDecodablePairing primeDecodablePairing_sym constD7 2
    (a • (1 : ZMod 7)) (b • (1 : ZMod 7)) ((0 : ZMod 7) • (1 : ZMod 7))
    [(0 : ZMod 7) • (1 : ZMod 7), (1 : ZMod 7) • (1 : ZMod 7)] [true, false] sigWord).mpr ?_
  refine ⟨rfl, a * b, r, rfl, a, b, 0, rfl, rfl, ?_, a * b, r, ?_, ?_, by ring⟩
  · simp only [watersHashElem, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
      List.foldl_nil, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_one, add_zero]
  · change a * b = (a * b) * 1
    ring
  · change r = r * 1
    ring

/-! ### Waters counting bounds -/

example : watersF 4 1 1 [1, 2] [true, true] = 0 := by decide

example : watersF 4 2 1 [1, 3] [true, true] = -3 := by decide

example : watersJMod 3 [2, 4] 7 [true, false] = 5 := by decide

example :
    ((1 : ℝ) / (2 * 4 * 4)) ≤
      Pr[(PMF.uniformOfFintype (Fin 4)).bind fun k =>
        (PMF.uniformOfFintype (Fin 4)).bind fun x' =>
          (PMF.uniformOfFintype (Fin 2 → Fin 4)).bind fun x =>
            PMF.pure (decide (watersF 4 k.val x'.val (List.ofFn fun i => (x i).val)
                [true, false] = 0 ∧
              ∀ M ∈ [[false, false], [false, true]],
                watersF 4 k.val x'.val (List.ofFn fun i => (x i).val) M ≠ 0))] :=
  inv_le_prob_watersGood (n := 2) (K := 4) (m := 4) (by decide)
    (Mstar := [true, false]) (by decide) (queried := [[false, false], [false, true]])
    (fun M hM => by
      rcases List.mem_cons.mp hM with rfl | hM'
      · decide
      · rw [List.mem_singleton.mp hM']
        decide)
    (by decide) (by decide)

/-! ### Adaptive `IsOraclePPT` forger -/

/-- Adaptive 1-query forger: requests a 1-bit-truncated signature on `0ⁿ` and outputs `(1ⁿ, sig)`.
-/
private def watersAdaptiveForger (n : ℕ) (_pk : List Bool) :
    FunctionOracleComp Unit (List Bool × List Bool) := do
  let sig ← List.take 1 <$> ProbOracleComp.query ((), List.replicate n false)
  return (List.replicate n true, sig)

private theorem isOraclePPT_watersAdaptiveForger :
    IsOraclePPT (encProd encBits encBits) watersAdaptiveForger := by
  unfold IsOraclePPT watersAdaptiveForger
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · fun_prop
  · fun_prop

end CslibFrontierTests.Crypto.WatersSigSecurity
