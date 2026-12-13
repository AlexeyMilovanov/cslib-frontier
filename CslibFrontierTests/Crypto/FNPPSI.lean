/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.FNPPSI.Security
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked witnesses for FNP private set intersection over Paillier

* At `N = 15 = 3 · 5`, `X = {1}` and `y = 4 ∉ X`, the value `P_X(4) = 3` is a zero divisor, and
  every server response to `4` decrypts to a plaintext congruent to `1` modulo `3`. So the response
  is not uniform, and the domain guard `fnpUnitGuard` cannot be dropped.
* At `N = 35 = 5 · 7` (`gcd(35, φ(35)) = 1`), `X = {1, 2}` and `Y = {2, 3}`, the correctness
  results apply. The response to `2` always decrypts to `2`, and the response to `3` decrypts into
  `X` with probability exactly `2 / 35`. Every run outputs a superset of `X ∩ Y = {2}`, and the
  output differs from `{2}` with probability at most `2 / 35 < 1`.
* For the word-encoded client message (`CslibFrontier.Crypto.Protocols.FNPPSI.Security`), checked
  boundary witnesses verify `fnpRootCoeffs` (including zero padding and the `N = 0` boundary),
  `fnpValidClientSets` rejection of oversized sets and zero moduli, and non-vacuity of
  `INDCPAOn (fnpValidClientSets (fun _ => 2))` on the constant modulus `N = 35` via an explicit
  strict-PPT decrypting adversary with advantage `1`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.Protocols.FNPPSI
  Cslib.Probability Turing.MultiTapeTM
open scoped Encryption

private theorem coprime_totient_15 : Nat.Coprime 15 (Nat.totient 15) := by
  rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_prime Nat.prime_three, Nat.totient_prime Nat.prime_five]
  decide

private theorem eval_fnpRootPoly_15 : (fnpRootPoly ({1} : Finset (ZMod 15))).eval 4 = 3 := by
  rw [fnpRootPoly_eval, Finset.prod_singleton]
  decide

/-- At `N = 15`, `X = {1}`, `y = 4`: `4 ∉ X`, the guard fails, and `r · P_X(4) + 4 ≡ 1 (mod 3)`
for every `r`. -/
example :
    (4 : ZMod 15) ∉ ({1} : Finset (ZMod 15)) ∧ ¬ fnpUnitGuard ({1} : Finset (ZMod 15)) 4 ∧
      ∀ r : ZMod 15, (r * (fnpRootPoly ({1} : Finset (ZMod 15))).eval 4 + 4).val % 3 = 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [fnpUnitGuard, eval_fnpRootPoly_15]
    intro h
    have h' : IsUnit ((3 : ℕ) : ZMod 15) := by exact_mod_cast h
    have := (ZMod.isUnit_iff_coprime 3 15).1 h'
    norm_num at this
  · rw [eval_fnpRootPoly_15]
    decide

/-- In the protocol at `N = 15`, `X = {1}`, every response to `y = 4` decrypts to a plaintext
congruent to `1` modulo `3`, so it leaks `y mod 3`. -/
example {c : Fin 2 → (ZMod (15 ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg 1 ({1} : Finset (ZMod 15)))).support)
    {ct : (ZMod (15 ^ 2))ˣ} (hct : ct ∈ (ProbComp.eval (fnpServerRespOne c 4)).support) :
    (paillierDecrypt 15 (Nat.totient 15) ct).val % 3 = 1 := by
  rw [eval_fnpServerRespOne hc (by decide) 4, PMF.mem_support_bind_iff] at hct
  obtain ⟨r, -, hct⟩ := hct
  rw [paillierDecrypt_of_mem_support coprime_totient_15 hct, eval_fnpRootPoly_15]
  clear hct
  revert r
  decide

private theorem coprime_totient_35 : Nat.Coprime 35 (Nat.totient 35) := by
  rw [show (35 : ℕ) = 5 * 7 from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_prime Nat.prime_five, Nat.totient_prime (by norm_num : Nat.Prime 7)]
  decide

private theorem fnpUnitGuard_35 : fnpUnitGuard ({1, 2} : Finset (ZMod 35)) 3 :=
  fnpUnitGuard_of_lt_min_prime (p := 5) (q := 7) Nat.prime_five (by norm_num) rfl (by decide)
    (by decide)

private theorem card_35 : ({1, 2} : Finset (ZMod 35)).card = 2 := by decide

/-- At `N = 35`, `X = {1, 2}`: the response to `2 ∈ X` always decrypts to `2`, and the response
to `3 ∉ X` decrypts into `X` with probability exactly `2 / 35`. -/
example :
    (ProbComp.eval (fnpClientMsg 2 ({1, 2} : Finset (ZMod 35)))).support.Nonempty ∧
    ∀ c ∈ (ProbComp.eval (fnpClientMsg 2 ({1, 2} : Finset (ZMod 35)))).support,
      (ProbComp.eval (fnpServerRespOne c 2)).map (paillierDecrypt 35 (Nat.totient 35)) =
          PMF.pure 2 ∧
        ((ProbComp.eval (fnpServerRespOne c 3)).map
          (paillierDecrypt 35 (Nat.totient 35))).toOuterMeasure
            ↑({1, 2} : Finset (ZMod 35)) = 2 / 35 := by
  refine ⟨PMF.support_nonempty _, fun c hc => ⟨?_, ?_⟩⟩
  · exact map_paillierDecrypt_fnpServerRespOne_of_mem coprime_totient_35 hc card_35.le
      (by decide)
  · rw [toOuterMeasure_map_paillierDecrypt_fnpServerRespOne coprime_totient_35 hc card_35.le
      fnpUnitGuard_35, card_35]
    norm_num

/-- At `N = 35`, `X = {1, 2}`, `Y = {2, 3}`: every run outputs a superset of `X ∩ Y = {2}`, and
the output differs from `{2}` with probability at most `2 / 35 < 1`. -/
example :
    (∀ out ∈ (ProbComp.eval (fnpRun 2 ({1, 2} : Finset (ZMod 35)) ![2, 3])).support,
      ({2} : Finset (ZMod 35)) ⊆ out) ∧
    (ProbComp.eval (fnpRun 2 ({1, 2} : Finset (ZMod 35)) ![2, 3])).toOuterMeasure
      {out | out ≠ ({1, 2} : Finset (ZMod 35)) ∩ Finset.univ.image ![2, 3]} ≤ 2 / 35 ∧
    (2 / 35 : ENNReal) < 1 := by
  refine ⟨fun out hout => ?_, ?_,
    (ENNReal.div_lt_iff (by norm_num) (by norm_num)).2 (by norm_num)⟩
  · have h := inter_image_subset_of_mem_support_fnpRun coprime_totient_35 card_35.le ![2, 3] hout
    have hI : ({1, 2} : Finset (ZMod 35)) ∩ Finset.univ.image ![2, 3] = {2} := by decide
    rwa [hI] at h
  · have hguard : ∀ j, ![(2 : ZMod 35), 3] j ∉ ({1, 2} : Finset (ZMod 35)) →
        fnpUnitGuard ({1, 2} : Finset (ZMod 35)) (![2, 3] j) := by
      intro j hj
      fin_cases j
      · exact absurd (by decide) hj
      · exact fnpUnitGuard_35
    refine (toOuterMeasure_fnpRun_ne_inter_le coprime_totient_35 card_35.le ![2, 3]
      hguard).trans_eq ?_
    have hS : (Finset.univ.filter fun j => ![(2 : ZMod 35), 3] j ∉
        ({1, 2} : Finset (ZMod 35))).card = 1 := by decide
    rw [hS, card_35]
    norm_num

/-! ### Word-encoded client message: boundary and non-vacuity witnesses -/

/-- Boundary checks on `fnpRootCoeffs` and `fnpValidClientSets`: `(T - 1)(T - 2) = 2 + 32T + T²`
modulo `35`, shorter sets are zero-padded to length `nX + 1`, `N = 0` returns zeros, and
oversized client sets or zero-modulus public keys are rejected. -/
example :
    fnpRootCoeffs 35 2 [1, 2] = [2, 32, 1] ∧
    fnpRootCoeffs 35 2 [1] = [34, 1, 0] ∧
    fnpRootCoeffs 0 2 [1, 2] = [0, 0, 0] ∧
    fnpValidClientSets (fun _ => 2) 0 (encNat 35) [1, 2] [3] = true ∧
    fnpValidClientSets (fun _ => 2) 0 (encNat 35) [1, 2, 3] [1] = false ∧
    fnpValidClientSets (fun _ => 2) 0 (encNat 0) [1] [2] = false := by
  decide

private def sk35 : List Bool :=
  encProd encNat encNat (35, 24)

/-- Explicit strict-PPT adversary breaking `fnpWordClientMsg (fun _ => 2)` at the fixed modulus
`N = 35` by decrypting the constant-term ciphertext with the hardcoded secret key `sk35`. -/
private noncomputable def breakFNP35 : AdversaryOf (List ℕ) where
  choose _ _ := pure { msg₀ := [1], msg₁ := [2], state := [] }
  guess _ _ ct :=
    pure (decide (Paillier.decrypt sk35 (((Decoder.list Decoder.bits).decode ct).headD []) =
      encNat 33))

private theorem isPPT_breakFNP35 : breakFNP35.IsPPT (encList encNat) := by
  have harg : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        (sk35, ((Decoder.list Decoder.bits).decode x.2.2).headD []))
      encGuessInput (encProd encBits encBits) := by
    realize_ppt
  have hdec : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        Paillier.decrypt sk35 (((Decoder.list Decoder.bits).decode x.2.2).headD []))
      encGuessInput encBits := by
    simpa only [Function.comp_def] using Paillier.computableInPolyTime_decrypt.comp harg
  constructor
  · realize_ppt [breakFNP35]
  · realize_ppt [breakFNP35]

/-- Non-vacuity of `INDCPAOn (fnpValidClientSets (fun _ => 2))`: with a fixed modulus `N = 35`,
`breakFNP35` distinguishes `[1]` from `[2]` with advantage `1` at every security parameter. -/
example :
    ∃ d : BalancedModulus.Desc,
      ¬ INDCPAOn (fnpValidClientSets (fun _ => 2)) (encList encNat)
          (Paillier.keyGen fun _ => pure d) (fnpWordClientMsg fun _ => 2) := by
  let desc35 : BalancedModulus.Desc :=
    ⟨(5, 7), Nat.prime_five, by norm_num, by decide, by decide, by decide, rfl⟩
  refine ⟨desc35, fun hsec => ?_⟩
  have hneg := hsec breakFNP35 isPPT_breakFNP35
  have hmod35 : desc35.modulus = 35 := rfl
  have htot35 : desc35.totient = 24 := rfl
  have hof35 : ofBits (encNat 35) = 35 := rfl
  have hkeys (n : ℕ) : (encNat 35, sk35) ∈
      (ProbComp.eval (Paillier.keyGen (fun _ => pure desc35) n)).support := by
    simp [Paillier.keyGen, sk35, hmod35, htot35]
  have hbit (n : ℕ) (b : Bool) :
      ProbComp.eval (gameOn (fnpValidClientSets fun _ => 2)
        (Paillier.keyGen fun _ => pure desc35) (fnpWordClientMsg fun _ => 2) breakFNP35 b n) =
        PMF.pure b := by
    have hv : fnpValidClientSets (fun _ => 2) n (encNat 35) [1] [2] = true := by
      simp only [fnpValidClientSets, hof35]
      decide
    simp only [gameOn, Paillier.keyGen, breakFNP35, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, hmod35, hv, ↓reduceIte]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    have hdec := decrypt_fnpWordClientMsg (hkeys n) (if b then [2] else [1]) hct
    cases hlist : (Decoder.list Decoder.bits).decode ct with
    | nil =>
      have := congrArg List.length hdec
      simp [hlist] at this
    | cons c cs =>
      rw [hlist, hof35, List.map_cons] at hdec
      cases b
      · have h34 : Paillier.decrypt sk35 c = encNat 34 := by
          simpa [show fnpRootCoeffs 35 2 [1] = [34, 1, 0] by decide] using
            congrArg (·.headD []) hdec
        simp [h34]
      · have h33 : Paillier.decrypt sk35 c = encNat 33 := by
          simpa [show fnpRootCoeffs 35 2 [2] = [33, 1, 0] by decide] using
            congrArg (·.headD []) hdec
        simp [h33]
  have hadv : (fun n => Encryption.advantage (gameOn (fnpValidClientSets fun _ => 2)
      (Paillier.keyGen fun _ => pure desc35) (fnpWordClientMsg fun _ => 2) breakFNP35) n) =
      fun _ => 1 := funext fun n => by
    simp [Encryption.advantage, Game.advantage, hbit, Game.succProbability]
  rw [hadv] at hneg
  exact not_negligible_const one_ne_zero hneg
