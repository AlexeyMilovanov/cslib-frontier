/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.LogUp.Security
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import Mathlib.NumberTheory.Bertrand

/-!
# Computational security and concrete boundary tests for grand products and LogUp

Exercises the word-level algorithms, interactive reductions, word verifiers, `IP` membership,
asymptotic `Negligible` soundness bounds, Fiat–Shamir ROM bounds, and boundary counterexamples
defined in `CslibFrontier.Crypto.Computational.LogUp.Scheme` and
`CslibFrontier.Crypto.Computational.LogUp.Security`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.LogUpSecurity

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Crypto.LogUp Cslib.Crypto.Protocols.LogUp
open Cslib.Interactive Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete word-level evaluation and validation -/

example : grandProdCheckWord 11 5 [1, 2, 3] [3, 1, 2] = true := by decide

example : grandProdCheckWord 11 2 [1, 2] [1, 3] = false := by decide

example : logUpMultsWord 11 [1, 2, 1] [3, 2, 1] = [0, 1, 2] := by decide

example : logUpMultsWord 3 [0, 3, 1] [0, 1, 2] = [2, 1, 0] := by decide

example : logUpFracCheckWord 11 5 [1, 2, 1] [3, 2, 1] [0, 1, 2] = true := by
  have hp : Nat.Prime 11 := by decide
  have h6 : (6 : ZMod 11)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 11 6 2 (by decide)
  have h7 : (7 : ZMod 11)⁻¹ = 8 := ZMod.inv_eq_of_mul_eq_one 11 7 8 (by decide)
  have hne1 : (5 : ZMod 11) + (1 : ℕ) ≠ 0 := by decide
  have hne2 : (5 : ZMod 11) + (2 : ℕ) ≠ 0 := by decide
  have hne3 : (5 : ZMod 11) + (3 : ℕ) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨hp⟩
  refine (logUpFracCheckWord_iff hp (by decide : [0, 1, 2].length = [3, 2, 1].length)).mpr
    ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hne1
    · exact hne2
    · exact hne1
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact hne3
    · exact hne2
    · exact hne1
  · have hl : logUpWitnessEval ([1, 2, 1].map (Nat.cast : ℕ → ZMod 11)) 5 = 1 := by
      simp only [logUpWitnessEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.cast_one, Nat.cast_ofNat]
      rw [show (5 : ZMod 11) + 1 = 6 by rfl, show (5 : ZMod 11) + 2 = 7 by rfl, h6, h7]
      rfl
    have hr : logUpTableEval ([3, 2, 1].map (Nat.cast : ℕ → ZMod 11))
        (fun j => [0, 1, 2].getD j.val 0) 5 = 1 := by
      change (∑ j : Fin 3, _) = 1
      rw [Fin.sum_univ_three]
      change (0 : ZMod 11) * _ + 1 * (5 + 2)⁻¹ + 2 * (5 + 1)⁻¹ = 1
      rw [zero_mul, zero_add, one_mul, show (5 : ZMod 11) + 2 = 7 by rfl,
        show (5 : ZMod 11) + 1 = 6 by rfl, h7, h6]
      rfl
    exact hl.trans hr.symm

example : logUpFracCheckWord 11 10 [1, 2] [1, 3] [1, 0] = false := by decide

example : logUpFracCheckWord 11 5 [1, 2, 9] [1, 2, 3] [1, 1, 0] = false := by
  have hp : Nat.Prime 11 := by decide
  have h6 : (6 : ZMod 11)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 11 6 2 (by decide)
  have h7 : (7 : ZMod 11)⁻¹ = 8 := ZMod.inv_eq_of_mul_eq_one 11 7 8 (by decide)
  have h3 : (3 : ZMod 11)⁻¹ = 4 := ZMod.inv_eq_of_mul_eq_one 11 3 4 (by decide)
  have hne310 : (3 : ZMod 11) ≠ 10 := by decide
  have : Fact (Nat.Prime 11) := ⟨hp⟩
  refine Bool.eq_false_iff.mpr fun h => ?_
  have heq := (logUpFracCheckWord_iff hp (by decide : [1, 1, 0].length = [1, 2, 3].length)).mp
    h |>.2.2
  rw [show ((5 : ℕ) : ZMod 11) = 5 from rfl] at heq
  have hl : logUpWitnessEval ([1, 2, 9].map (Nat.cast : ℕ → ZMod 11)) 5 = 3 := by
    simp only [logUpWitnessEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_one, Nat.cast_ofNat]
    rw [show (5 : ZMod 11) + 1 = 6 by rfl, show (5 : ZMod 11) + 2 = 7 by rfl,
      show (5 : ZMod 11) + 9 = 3 by rfl, h6, h7, h3]
    rfl
  have hr : logUpTableEval ([1, 2, 3].map (Nat.cast : ℕ → ZMod 11))
      (fun j => [1, 1, 0].getD j.val 0) 5 = 10 := by
    change (∑ j : Fin 3, _) = 10
    rw [Fin.sum_univ_three]
    change (1 : ZMod 11) * (5 + 1)⁻¹ + 1 * (5 + 2)⁻¹ + 0 * _ = 10
    rw [one_mul, zero_mul, add_zero, show (5 : ZMod 11) + 1 = 6 by rfl,
      show (5 : ZMod 11) + 2 = 7 by rfl, h6, h7]
    rfl
  rw [hl, hr] at heq
  exact hne310 heq

example : logUpWellFormedWord ⟨11, [1, 2, 1], [3, 2, 1]⟩ = true := by decide

example : logUpWellFormedWord ⟨11, [1, 2], [3, 3]⟩ = false := by decide

example : logUpWellFormedWord ⟨3, [1, 2, 0], [0, 1, 2]⟩ = false := by decide

/-! ### Asymptotic `Negligible` soundness on Bertrand primes -/

private theorem exists_bertrand_prime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bPrime (n : ℕ) : ℕ :=
  (exists_bertrand_prime (n + 1)).choose

private theorem bPrime_prime (n : ℕ) : (bPrime n).Prime :=
  (exists_bertrand_prime (n + 1)).choose_spec.1

private theorem bPrime_gt (n : ℕ) : 2 ^ (n + 1) < bPrime n :=
  (exists_bertrand_prime (n + 1)).choose_spec.2.1

private theorem bPrime_le (n : ℕ) : bPrime n ≤ 2 * 2 ^ (n + 1) :=
  (exists_bertrand_prime (n + 1)).choose_spec.2.2

private theorem two_lt_bPrime (n : ℕ) : 2 < bPrime n := by
  have h1 : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) 2
  exact lt_of_le_of_lt h1 (bPrime_gt n)

private theorem inv_bPrime_negligible : Negligible fun n => (1 / (bPrime n : ℝ≥0)) := by
  refine negligible_of_le negligible_one_div_two_pow fun n => ?_
  have hle_pow : 2 ^ n ≤ bPrime n :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans (bPrime_gt n).le
  have hgt : (2 ^ n : ℝ≥0) ≤ bPrime n := by exact_mod_cast hle_pow
  exact one_div_le_one_div_of_le (pow_pos (by norm_num) n) hgt

private theorem bPrime_div_width_negligible :
    Negligible fun n => (bPrime n : ℝ≥0) / 2 ^ (2 * n + 4) := by
  refine negligible_of_le negligible_one_div_two_pow fun n => ?_
  have hmul : (bPrime n : ℝ≥0) * 2 ^ n ≤ 2 ^ (2 * n + 4) := by
    have hnat : bPrime n * 2 ^ n ≤ 2 ^ (2 * n + 4) := by
      have h1 := Nat.mul_le_mul_right (2 ^ n) (bPrime_le n)
      calc bPrime n * 2 ^ n
        _ ≤ 2 * 2 ^ (n + 1) * 2 ^ n := h1
        _ = 2 ^ (2 * n + 2) := by
            rw [pow_succ, show 2 * n + 2 = (n + 2) + n by omega, pow_add]
            ring
        _ ≤ 2 ^ (2 * n + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  have hpos : (0 : ℝ≥0) < 2 ^ (2 * n + 4) := pow_pos (by norm_num) _
  exact (div_le_div_iff₀ hpos (pow_pos (by norm_num) n)).mpr (by simpa [one_mul] using hmul)

private theorem two_ne_zero_zmod_bPrime (n : ℕ) : (2 : ZMod (bPrime n)) ≠ 0 := by
  intro h
  have hcast : ((2 : ℕ) : ZMod (bPrime n)) = 0 := by simpa using h
  have : NeZero (bPrime n) := ⟨(bPrime_prime n).ne_zero⟩
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (two_lt_bPrime n), ZMod.val_zero] at hv
  omega

private theorem two_ne_one_zmod_bPrime (n : ℕ) : (2 : ZMod (bPrime n)) ≠ 1 := by
  intro h
  have hcast : ((2 : ℕ) : ZMod (bPrime n)) = ((1 : ℕ) : ZMod (bPrime n)) := by simpa using h
  have : NeZero (bPrime n) := ⟨(bPrime_prime n).ne_zero⟩
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (two_lt_bPrime n),
    ZMod.val_natCast_of_lt (by have := two_lt_bPrime n; omega)] at hv
  omega

example (P : ℕ → Complexity.Prover Unit) :
    Negligible fun n =>
      (Complexity.acceptProb
        (grandProdWordVerifier (2 * n + 4) ⟨bPrime n, [0, 1], [0, 2]⟩) (P n)).toNNReal := by
  refine grandProdWordVerifier_negligible_sound (coinWidth := fun n => 2 * n + 4)
    (inst := fun n => ⟨bPrime n, [0, 1], [0, 2]⟩) bPrime_prime (fun n h => ?_)
    (by dsimp; exact PolynomiallyBounded.const 2) (by dsimp; exact PolynomiallyBounded.const 2)
    inv_bPrime_negligible bPrime_div_width_negligible P
  rcases h with ⟨_, hmult⟩
  have hmem : (2 : ZMod (bPrime n)) ∈
      Multiset.ofList ([0, 2].map (Nat.cast : ℕ → ZMod (bPrime n))) := by
    simp
  rw [← hmult] at hmem
  simp only [List.map_cons, List.map_nil, Nat.cast_zero, Nat.cast_one, Multiset.mem_coe,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h20 | h21
  · exact two_ne_zero_zmod_bPrime n h20
  · exact two_ne_one_zmod_bPrime n h21

example (P : ℕ → Complexity.Prover Unit) :
    Negligible fun n =>
      (Complexity.acceptProb
        (logUpWordVerifier (2 * n + 4) ⟨bPrime n, List.replicate (n + 1) 2, [0, 1]⟩)
        (P n)).toNNReal := by
  refine logUpWordVerifier_negligible_sound (coinWidth := fun n => 2 * n + 4)
    (inst := fun n => ⟨bPrime n, List.replicate (n + 1) 2, [0, 1]⟩) bPrime_prime
    (fun n h => ?_) ?_ inv_bPrime_negligible bPrime_div_width_negligible P
  · rcases h with ⟨_, hsub⟩
    have h2 := hsub 2 (List.mem_replicate.mpr ⟨Nat.succ_ne_zero n, rfl⟩)
    simp only [List.map_cons, List.map_nil, Nat.cast_zero, Nat.cast_one, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    rcases h2 with h20 | h21
    · exact two_ne_zero_zmod_bPrime n (by simpa using h20)
    · exact two_ne_one_zmod_bPrime n (by simpa using h21)
  · simpa [List.length_replicate] using
      (PolynomiallyBounded.id.add (PolynomiallyBounded.const 3))

/-! ### Non-interactive Fiat–Shamir ROM adaptive soundness -/

private noncomputable def adaptiveFSGrandProdAdv :
    ProbOracleComp (fun _ : FSGrandProdQuery 101 => ZMod 101) (FSGrandProdQuery 101) := do
  let r ← ProbOracleComp.query ([(0 : ZMod 101)], [(1 : ZMod 101)])
  let _ ← ProbOracleComp.query ([r, 0], [r, 1])
  return ([r, 0], [r, 1])

private theorem adaptiveFSGrandProdAdv_bounded : adaptiveFSGrandProdAdv.IsQueryBounded 2 :=
  ((OracleComp.IsCostBounded.query (spec := _)
    (cost := Sum.elim (fun _ => 0) (fun _ => 1))
    (.inr ([(0 : ZMod 101)], [(1 : ZMod 101)]))).bind_on_support fun r _ =>
      (OracleComp.IsCostBounded.query (spec := _)
        (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (.inr ([r, 0], [r, 1]))).bind fun _ => .pure _ 0).mono (by simp)

example :
    (ProbOracleComp.runWith
      (memoize fun _ : FSGrandProdQuery 101 => PMF.uniformOfFintype (ZMod 101))
      (fsGrandProdGame 101 2 adaptiveFSGrandProdAdv) []).toOuterMeasure {r | r.1 = true} ≤
      (3 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 101) := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  simpa only [Nat.cast_ofNat, show ((2 : ℝ≥0∞) + 1) = 3 by norm_num] using
    fsGrandProd_sound_rom_le 101 2 adaptiveFSGrandProdAdv_bounded

section Prime101

private theorem nat_prime_101 : Nat.Prime 101 := by decide

local instance : Fact (Nat.Prime 101) := ⟨nat_prime_101⟩

private noncomputable def adaptiveFSLogUpAdv :
    ProbOracleComp (fun _ : FSLogUpQuery 101 => ZMod 101) (FSLogUpQuery 101) := do
  let _ ← ProbOracleComp.query (([(1 : ZMod 101), 2], [(1 : ZMod 101)]), [1])
  return (([(1 : ZMod 101), 2], [(1 : ZMod 101)]), [1])

private theorem adaptiveFSLogUpAdv_bounded : adaptiveFSLogUpAdv.IsQueryBounded 1 :=
  ((OracleComp.IsCostBounded.query (spec := _)
    (cost := Sum.elim (fun _ => 0) (fun _ => 1))
    (.inr (([(1 : ZMod 101), 2], [(1 : ZMod 101)]), [1]))).bind
      fun _ => .pure _ 0).mono (by simp)

example :
    (ProbOracleComp.runWith
      (memoize fun _ : FSLogUpQuery 101 => PMF.uniformOfFintype (ZMod 101))
      (fsLogUpGame 101 3 adaptiveFSLogUpAdv) []).toOuterMeasure {r | r.1 = true} ≤
      (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 101) := by
  have hs := fsLogUp_sound_rom_le 101 3 adaptiveFSLogUpAdv_bounded
  have h3 : (3 : ℝ≥0∞) - 1 = 2 := by
    have hsub := ENNReal.add_sub_cancel_right (a := (2 : ℝ≥0∞)) (b := (1 : ℝ≥0∞)) (by norm_num)
    simpa only [show (2 : ℝ≥0∞) + 1 = 3 by norm_num] using hsub
  simpa only [Nat.cast_one, Nat.cast_ofNat, show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h3] using hs

end Prime101

/-! ### Boundary counterexamples -/

/-- Distinct multisets `[0, 1]` and `[0, 2]` modulo `3` collide at `γ = 0`, illustrating that
statistical soundness allows per-challenge root collisions even on distinct multisets. -/
theorem grandProdCheckWord_collision_witness :
    grandProdCheckWord 3 0 [0, 1] [0, 2] = true ∧
      ¬ GrandProdInstance.Valid ⟨3, [0, 1], [0, 2]⟩ := by
  refine ⟨by decide, ?_⟩
  intro ⟨_, hmult⟩
  have hmem : (1 : ZMod 3) ∈ Multiset.ofList ([0, 1].map (Nat.cast : ℕ → ZMod 3)) := by decide
  rw [hmult] at hmem
  revert hmem
  decide

/-- Without `f.length < q`, characteristic-`3` wraparound `1 + 1 + 1 = 0` allows a witness
`[1, 1, 1]` outside well-formedness to satisfy the algebraic fractional identity against
`t = [1]`, `m = [0]`. -/
theorem logUp_wraparound_boundary :
    logUpFracCheckWord 3 1 [1, 1, 1] [1] [0] = true ∧
      logUpWellFormedWord ⟨3, [1, 1, 1], [1]⟩ = false := by
  have hp : Nat.Prime 3 := by decide
  have hcast : (1 : ZMod 3) + 1 = 2 := by decide
  have h2 : (2 : ZMod 3)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 3 2 2 (by decide)
  have h2ne : (1 : ZMod 3) + (1 : ℕ) ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp⟩
  have hev : logUpWitnessEval ([1, 1, 1].map (Nat.cast : ℕ → ZMod 3)) 1 =
      logUpTableEval ([1].map (Nat.cast : ℕ → ZMod 3)) (fun j => [0].getD j.val 0) 1 := by
    have hl : logUpWitnessEval ([1, 1, 1].map (Nat.cast : ℕ → ZMod 3)) 1 = 0 := by
      simp only [logUpWitnessEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.cast_one, hcast, h2]
      rfl
    have hr : logUpTableEval ([1].map (Nat.cast : ℕ → ZMod 3))
        (fun j => [0].getD j.val 0) 1 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases j with ⟨_ | k, _⟩ <;> simp
    exact hl.trans hr.symm
  refine ⟨(logUpFracCheckWord_iff hp (by decide : [0].length = [1].length)).mpr
    ⟨?_, ?_, hev⟩, by decide⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact h2ne
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    exact h2ne

/-- Without pole avoidance (`(β + x) % q ≠ 0`), Lean's `0⁻¹ = 0` convention lets `f = [1, 2]`
agree algebraically with `t = [1]`, `m = [1]` at `β = 1` over `ZMod 3`, whereas `logUpFracCheckWord`
correctly rejects the pole. -/
theorem logUp_pole_collision_boundary :
    logUpWitnessEval ([1, 2].map (Nat.cast : ℕ → ZMod 3)) 1 =
        logUpTableEval ([1].map (Nat.cast : ℕ → ZMod 3)) (fun _ => 1) 1 ∧
      logUpFracCheckWord 3 1 [1, 2] [1] [1] = false := by
  have hp : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · simp only [logUpWitnessEval, logUpTableEval, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.cast_one, one_mul]
    have hpole : (1 : ZMod 3) + 2 = 0 := rfl
    simp [hpole]
  · refine Bool.eq_false_iff.mpr fun h => ?_
    have hbad := (logUpFracCheckWord_iff hp rfl).mp h |>.1 2 (by simp)
    exact absurd (rfl : ((1 : ZMod 3) + (2 : ℕ) = 0)) hbad

end CslibFrontierTests.Crypto.LogUpSecurity
