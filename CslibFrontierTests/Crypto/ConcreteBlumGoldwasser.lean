/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.BlumGoldwasser.Concrete
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Tests for Concrete Blum–Goldwasser Security and Breaks

Exercises the concrete declarations in
`CslibFrontier.Crypto.Computational.BlumGoldwasser.Security` (`eval_gameOn_blumGoldwasser`,
`bgIdealPadGame`, `advantage_gameOn_bgIdealPadGame_le`, `advantage_blumGoldwasser_le`) and
`CslibFrontier.Crypto.Computational.BlumGoldwasser.Concrete`, including concrete `< 1` bounds on an
explicit `4`-bit Blum modulus (`p = 11`, `q = 19`) at `n = 4, k = 0` and for arbitrary `n` via
`Nat.forall_exists_prime_gt_and_modEq`, `k = 0` sharpness and `0`-query fixed-modulus breaks on
`N = 21` and `N = 77`, and the exact `5 / 8` partial-leakage break of `partialStateOneAdv` on
`N = 21` at `n = 0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteBlumGoldwasser

open Cslib Cslib.Crypto Cslib.Crypto.BlumGoldwasser Cslib.Crypto.Encryption
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def d21 : BlumDesc where
  p := 3
  q := 7
  hp := by decide
  hq := by decide
  hpq := by decide
  hp3 := by decide
  hq3 := by decide

private def d77 : BlumDesc where
  p := 7
  q := 11
  hp := by decide
  hq := by decide
  hpq := by decide
  hp3 := by decide
  hq3 := by decide

private def d11_19 : BlumDesc where
  p := 11
  q := 19
  hp := by decide
  hq := by decide
  hpq := by decide
  hp3 := by decide
  hq3 := by decide

private noncomputable def constGen21 : ℕ → ProbComp BlumDesc := fun _ => pure d21

private noncomputable def constGen77 : ℕ → ProbComp BlumDesc := fun _ => pure d77

private noncomputable def constGen11_19 : ℕ → ProbComp BlumDesc := fun _ => pure d11_19

private def queryWithin : ℕ → ℕ → WordAdversary → Prop :=
  fun _ q A => ∀ m x s ct, (A.choose m x).IsQueryBounded q ∧ (A.guess m s ct).IsQueryBounded q

/-! ### 1. Concrete `n = 4` numerical bounds and `Nat.forall_exists_prime_gt_and_modEq` family -/

private def constFalseAdv (k : ℕ) : WordAdversary where
  choose := fun _ _ => pure
    { msg₀ := List.replicate k false, msg₁ := List.replicate k true, state := [] }
  guess := fun _ _ _ => pure false

example :
    Game.advantage
      (ProbComp.eval (gameOn (validMessages 0) (keyGen constGen11_19) encrypt
        (constFalseAdv 0) true 4))
      (bgIdealPadGame 0 constGen11_19 (constFalseAdv 0) 4) ≤ 5 / 16 ∧
    Encryption.advantage
      (gameOn (validMessages 0) (keyGen constGen11_19) encrypt (constFalseAdv 0)) 4 ≤ 5 / 8 ∧
    (5 / 8 : ℝ≥0) < 1 := by
  have hsize4 : ∀ d ∈ (ProbComp.eval (constGen11_19 4)).support,
      4 ≤ d.p.size ∧ 4 ≤ d.q.size := by
    intro d hd
    simp only [constGen11_19, ProbComp.eval_pure, _root_.PMF.support_pure,
      Set.mem_singleton_iff] at hd
    subst hd
    decide
  have h1 := advantage_gameOn_bgIdealPadGame_le 0 constGen11_19 hsize4 (constFalseAdv 0) true
  have h2 := advantage_blumGoldwasser_le 0 constGen11_19 hsize4 (constFalseAdv 0)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1 h2
  refine ⟨h1.trans_eq (by norm_num), h2.trans_eq (by norm_num), by norm_num⟩

example : ∀ n : ℕ, ∃ d : BlumDesc,
    n ≤ d.p.size ∧ n ≤ d.q.size ∧
    Encryption.advantage
      (gameOn (validMessages 0) (keyGen fun _ => pure d) encrypt (constFalseAdv 0)) n ≤
      10 / 2 ^ n := by
  intro n
  obtain ⟨p, hpn, hp, hp3⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 ^ n) (q := 4) (a := 3) (by decide) (by decide)
  obtain ⟨q, hqp, hq, hq3⟩ :=
    Nat.forall_exists_prime_gt_and_modEq p (q := 4) (a := 3) (by decide) (by decide)
  have hp_mod : p % 4 = 3 := hp3
  have hq_mod : q % 4 = 3 := hq3
  let d : BlumDesc := ⟨p, q, hp, hq, hqp.ne, hp_mod, hq_mod⟩
  have hps : n ≤ d.p.size := (Nat.lt_size.mpr hpn.le).le
  have hqs : n ≤ d.q.size := (Nat.lt_size.mpr (show 2 ^ n ≤ q by omega)).le
  have hbound := advantage_blumGoldwasser_le 0 (fun _ => pure d) (n := n)
    (fun d' hd' => by
      simp only [ProbComp.eval_pure, _root_.PMF.support_pure, Set.mem_singleton_iff] at hd'
      subst hd'
      exact ⟨hps, hqs⟩)
    (constFalseAdv 0)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, add_zero] at hbound
  exact ⟨d, hps, hqs, hbound⟩

example :
    bgIdealPadGame 0 constGen21 (constFalseAdv 0) 0 = _root_.PMF.pure false ∧
    ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt
      (constFalseAdv 1) false 0) = _root_.PMF.pure false := by
  refine ⟨?_, ?_⟩
  · unfold bgIdealPadGame constGen21 constFalseAdv
    simp only [ProbComp.eval_pure, _root_.PMF.pure_bind,
      validMessages, List.length_replicate, and_self, decide_true, ↓reduceIte,
      _root_.PMF.bind_const]
  · rw [eval_gameOn_blumGoldwasser]
    simp only [constGen21, constFalseAdv, ProbComp.eval_pure, _root_.PMF.pure_bind,
      validMessages, List.length_replicate, and_self,
      decide_true, ↓reduceIte, _root_.PMF.bind_const]

/-! ### 2. Fixed-modulus breaks (`N = 21` and `N = 77`), `k = 0` sharpness, and refutation -/

example :
    WordAdversary.IsPPT (fixedModulusAdv d21 4) ∧
    (∀ n, Encryption.advantage (gameOn (validMessages 4) (keyGen constGen21) encrypt
      (fixedModulusAdv d21 4)) n = 1) ∧
    ¬ INDCPAOn (validMessages 4) encBits (keyGen constGen21) encrypt ∧
    Encryption.advantage (gameOn (validMessages 0) (keyGen constGen21) encrypt
      (fixedModulusAdv d21 0)) 0 = 0 := by
  refine ⟨isPPT_fixedModulusAdv d21 4,
    fun n => advantage_gameOn_fixedModulusAdv (d := d21) (k := 4) (by decide) n,
    not_indcpaOn_blumGoldwasserGL_fixedLen_fixedModulus (d := d21) (k := 4) (by decide), ?_⟩
  rw [Encryption.advantage, eval_gameOn_blumGoldwasser, eval_gameOn_blumGoldwasser]
  simp only [fixedModulusAdv, ProbComp.eval_pure, _root_.PMF.pure_bind,
    List.replicate_zero, ite_self, Game.advantage_self]

example :
    (ProbComp.eval (gameOn (validMessages 2) (keyGen constGen77) encrypt
      (fixedModulusAdv d77 2) true 0)) true = 1 ∧
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval
        (gameOn (validMessages 2) (keyGen constGen77) encrypt A false m))
      (fun A m => ProbComp.eval
        (gameOn (validMessages 2) (keyGen constGen77) encrypt A true m))
      queryWithin (fun _ _ => 99 / 100) := by
  refine ⟨?_, ?_⟩
  · unfold constGen77
    rw [eval_gameOn_fixedModulusAdv (d := d77) (k := 2) (by decide) true 0]
    simp
  · refine Game.IndistinguishableWithin.not_of_lt 0 0 (fixedModulusAdv d77 2)
      (fun _ _ _ _ => ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩) ?_
    unfold constGen77
    rw [← Encryption.advantage, advantage_gameOn_fixedModulusAdv (d := d77) (k := 2) (by decide) 0]
    norm_num

/-! ### 3. Exact `5 / 8` partial-leakage witness on the unablated scheme (`N = 21`, `n = 0`) -/

private theorem advantage_partialStateOneAdv_d21_zero :
    Encryption.advantage (gameOn (validMessages 1) (keyGen constGen21) encrypt
      partialStateOneAdv) 0 = 5 / 8 := by
  rw [advantage_gameOn_partialStateOneAdv]
  dsimp only [constGen21]
  rw [ProbComp.eval_pure, _root_.PMF.pure_bind]
  have hlen : (encNat d21.modulus).length = 5 := by decide
  rw [hlen, zero_add, ProbComp.eval_sampleModNat, _root_.PMF.map_comp]
  apply NNReal.eq
  have hreal : (Game.succProbability ((Probability.PMF.uniformOfFintype (Fin (2 ^ 5))).map
      (fun x : Fin (2 ^ 5) => decide (powMod d21.modulus (unitOrOne d21.modulus
        (x.val % d21.modulus)) 2 = 1))) : ℝ) = 5 / 8 := by
    change (((Probability.PMF.uniformOfFintype (Fin (2 ^ 5))).map _) true).toReal = 5 / 8
    rw [Probability.PMF.toReal_uniformOfFintype_map_apply_true, Finset.dens_eq_card_div_card]
    have hcard : ({x : Fin (2 ^ 5) | decide (powMod d21.modulus (unitOrOne d21.modulus
        (x.val % d21.modulus)) 2 = 1) = true} : Finset (Fin (2 ^ 5))).card = 20 := by
      decide
    rw [hcard, Fintype.card_fin]
    norm_num
  simpa only [Function.comp_def, NNReal.coe_div, NNReal.coe_ofNat] using hreal

example :
    WordAdversary.IsPPT partialStateOneAdv ∧
    ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt
      partialStateOneAdv false 0) = _root_.PMF.pure false ∧
    Game.succProbability ((ProbComp.eval (constGen21 0)).bind fun d =>
      (ProbComp.eval (ProbComp.sampleModNat (0 + (encNat d.modulus).length) d.modulus)).map
        fun r => decide (powMod d.modulus (unitOrOne d.modulus r) 2 = 1)) = 5 / 8 ∧
    ((ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21) encrypt
      partialStateOneAdv true 0) true).toNNReal : ℝ) = 5 / 8 ∧
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval
        (gameOn (validMessages 1) (keyGen constGen21) encrypt A false m))
      (fun A m => ProbComp.eval
        (gameOn (validMessages 1) (keyGen constGen21) encrypt A true m))
      queryWithin (fun _ _ => 1 / 2) := by
  refine ⟨isPPT_partialStateOneAdv, eval_gameOn_partialStateOneAdv_false constGen21 0, ?_, ?_, ?_⟩
  · rw [← advantage_gameOn_partialStateOneAdv constGen21 0]
    exact advantage_partialStateOneAdv_d21_zero
  · have hsucc : Game.succProbability (ProbComp.eval (gameOn (validMessages 1) (keyGen constGen21)
        encrypt partialStateOneAdv true 0)) = 5 / 8 := by
      rw [eval_gameOn_partialStateOneAdv_true, ← advantage_gameOn_partialStateOneAdv constGen21 0]
      exact advantage_partialStateOneAdv_d21_zero
    simpa [Game.succProbability] using congrArg ((↑) : ℝ≥0 → ℝ) hsucc
  · refine Game.IndistinguishableWithin.not_of_lt 0 0 partialStateOneAdv
      (fun _ _ _ _ => ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩) ?_
    rw [← Encryption.advantage, advantage_partialStateOneAdv_d21_zero]
    norm_num

end CslibFrontierTests.Crypto.ConcreteBlumGoldwasser
