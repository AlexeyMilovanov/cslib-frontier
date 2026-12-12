/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
public import Mathlib.NumberTheory.Real.GoldenRatio
import CslibFrontier.Tactic.LinarithCast

/-!
# The Avis–Chvátal exponential lower bound for Bland's rule

This module proves the exponential pivot lower bound of
[Avis and Chvátal][AvisChvatal1978] for Bland's smallest-index pivoting rule
(`Cslib.Algorithms.Lean.Simplex.Dictionary.run`): on the `n`-dimensional perturbed cube with
ratio parameter `0 < α` and right-hand-side base `β > 2 * α` (`n ≥ 1`, over any linearly ordered
field `K`), started from its slack dictionary, Bland's rule takes **exactly**
`2 * Nat.fib (n + 1) - 1` pivots before stopping at the optimal dictionary.

## The programs

For parameters `α, β : K`, the `n`-dimensional perturbed-cube program (`avisChvatalMatrix α n`,
`avisChvatalRhs β n`, `avisChvatalObj α n`) and its closed-form vertex dictionary family
(`AvisChvatal.dict α β n N`) live in `CslibFrontier.Algorithms.Lean.Simplex.KleeMinty` (which
specializes them to `α = 10`, `β = 100` for Dantzig's rule). Two important cases are:
* `α = ε` (`0 < ε < 1 / 2`) and `β = 1` (all-ones right-hand side `fun _ => 1`, the original
  [AvisChvatal1978] unit-RHS formulation, whose optimum for `n + 1` variables is `1`);
* `α = 10` and `β = 100`, which is definitionally the Klee–Minty program.

## Proof outline

Building on the general toggle pivot theorem (`AvisChvatal.pivot_dict_toggle`) and ratio test
(`AvisChvatal.blandLeaving_dict`) from `KleeMinty.lean`:

1. **Bland trajectory (`AvisChvatal.nextBit`):**
   Since original variables `x_p = castAdd n p` precede slack variables `w_k = natAdd n k` in
   `Fin (n + n)`, Bland's rule either enters the smallest `p < n` whose bits `p` and `p + 1` are
   both `0` (complementing `0..p` via `toggle N p`), or—when no such `p` exists—enters the slack
   of the lowest zero bit `j`, moving to `toggle N j = N + 1`.
2. **Fibonacci recurrence:**
   Mutual induction on `m ≥ 1` tracks `(nextBit m false)^[k] 0` (`2 * Nat.fib (m + 1) - 1` steps)
   and `(nextBit m true)^[k] 0` (`2 * Nat.fib (m + 2) - 3` steps), giving both the exact pivot
   count `2 * Nat.fib (n + 1) - 1` and the bounds `2 ^ (n / 2) ≤ 2 * Nat.fib (n + 1) - 1` and
   `Real.goldenRatio ^ n ≤ 2 * Nat.fib (n + 1) - 1` (`n ≥ 2`).

## Main definitions

* `Cslib.Algorithms.Lean.Simplex.AvisChvatal.nextBit`: next vertex reached by Bland's rule inside
  `Fin m` when bit `m` has fixed value `high`.

## Main results

* `Cslib.Algorithms.Lean.Simplex.blandRun_avisChvatalGen`,
  `Cslib.Algorithms.Lean.Simplex.blandRun_avisChvatal`,
  `Cslib.Algorithms.Lean.Simplex.blandRun_kleeMinty`: exact vertex trajectory and
  `2 * Nat.fib (n + 1) - 1` pivot count for Bland's rule.
* `Cslib.Algorithms.Lean.Simplex.exists_run_avisChvatal_eq_outOfFuel_iff`,
  `Cslib.Algorithms.Lean.Simplex.exists_run_kleeMinty_eq_outOfFuel_iff`: exact `outOfFuel` iff
  `f < 2 * Nat.fib (n + 1) - 1`.
* `Cslib.Algorithms.Lean.Simplex.isGreatest_avisChvatalGen`,
  `Cslib.Algorithms.Lean.Simplex.isGreatest_avisChvatal`: optimum `β ^ n` (and `1` for `β = 1`).
* `Cslib.Algorithms.Lean.Simplex.AvisChvatal.objConst_dict_lt_of_run`,
  `Cslib.Algorithms.Lean.Simplex.AvisChvatal.pairwise_distinct_bases_run`: strictly increasing
  objective values and pairwise distinct bases along the run.
* `Cslib.Algorithms.Lean.Simplex.two_pow_half_le_two_mul_fib_sub_one`,
  `Cslib.Algorithms.Lean.Simplex.goldenRatio_pow_le_two_mul_fib_sub_one`: exponential
  `2^{Ω(n)}` / `φ^n` lower bounds on `2 * Nat.fib (n + 1) - 1`.

## References

* [D. Avis and V. Chvátal, *Notes on Bland's Pivoting Rule*][AvisChvatal1978]
* [R. G. Bland, *New finite pivoting rules for the simplex method*][Bland1977]
* [V. Chvátal, *Linear Programming*][Chvatal1983]
* [V. Klee and G. J. Minty, *How good is the simplex algorithm?*][KleeMinty1972]
-/

public section

namespace Cslib.Algorithms.Lean.Simplex

open Matrix

namespace AvisChvatal

open KleeMinty (flipped pair isX var Basic pair_castAdd pair_natAdd isX_castAdd pair_var
  not_basic_var_not)

section BitCombinatorics

private theorem testBit_two_pow_add_of_lt {M m l : ℕ} (hM : M < 2 ^ m) :
    (2 ^ m + M).testBit l = if l < m then M.testBit l else decide (l = m) := by
  rw [← mul_one (2 ^ m), Nat.testBit_two_pow_mul_add _ hM]
  split_ifs with hl
  · rfl
  · by_cases hm : l = m
    · subst hm
      simp only [tsub_self, Nat.testBit_one_zero, decide_true]
    · have hlt : 1 < 2 ^ (l - m) := lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ l - m))
      rw [Nat.testBit_lt_two_pow hlt, decide_eq_false hm]

private theorem toggle_two_pow_add {M m j : ℕ} (hM : M < 2 ^ m) (hj : j < m) :
    toggle (2 ^ m + M) j = 2 ^ m + toggle M j := by
  refine Nat.eq_of_testBit_eq fun l => ?_
  have ht := toggle_lt_two_pow hM hj
  rw [testBit_toggle, testBit_two_pow_add_of_lt hM, testBit_two_pow_add_of_lt ht, testBit_toggle]
  by_cases hl : l < m
  · simp [hl]
  · simp [hl, show ¬l ≤ j by omega]

/-- Alternating-bit integer sequence `0, 1, 2, 5, 10, 21, 42, …` reached during Case A toggles. -/
private def altSeq : ℕ → ℕ
  | 0 => 0
  | k + 1 => toggle (altSeq k) k

private theorem testBit_altSeq (k l : ℕ) :
    (altSeq k).testBit l = if l < k then decide (l % 2 ≠ k % 2) else false := by
  induction k generalizing l with
  | zero => simp [altSeq]
  | succ k ih =>
    rw [altSeq, testBit_toggle, ih]
    rcases lt_trichotomy l k with hlk | rfl | hkl
    · simp only [show l ≤ k by omega, ↓reduceIte, hlk, show l < k + 1 by omega]
      cases h : decide (l % 2 ≠ k % 2) <;> simp at h ⊢ <;> omega
    · simp [Nat.add_mod]
      omega
    · simp [show ¬l ≤ k by omega, show ¬l < k by omega, show ¬l < k + 1 by omega]

private theorem altSeq_lt_two_pow (k : ℕ) : altSeq k < 2 ^ k := by
  induction k with
  | zero => simp [altSeq]
  | succ k ih =>
    rw [altSeq]
    exact toggle_lt_two_pow (ih.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)))
      (Nat.lt_succ_self k)

private theorem altSeq_add_one_eq_two_pow_add {m : ℕ} (hm : 1 ≤ m) :
    altSeq (m + 1) = 2 ^ m + altSeq (m - 1) := by
  refine Nat.eq_of_testBit_eq fun l => ?_
  rw [testBit_altSeq, testBit_two_pow_add_of_lt
    ((altSeq_lt_two_pow (m - 1)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
    testBit_altSeq]
  rcases lt_trichotomy l (m - 1) with h1 | h1 | h1
  · simp [h1, show l < m by omega, show l < m + 1 by omega]
    omega
  · subst h1
    have hlt : m - 1 < m := by omega
    simp [hlt, show m - 1 < m + 1 by omega]
    omega
  · by_cases hlm : l = m
    · subst hlm
      simp [Nat.add_mod]
      omega
    · simp [show ¬l < m by omega, hlm, show ¬l < m + 1 by omega]

private theorem altSeq_lt_succ (k : ℕ) : altSeq k < altSeq (k + 1) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp [altSeq, toggle]
  · rw [altSeq_add_one_eq_two_pow_add hk]
    have := altSeq_lt_two_pow k
    omega

/-- Next vertex reached by Bland's rule inside `Fin m` when bit `m` has fixed value `high`. -/
noncomputable def nextBit (m : ℕ) (high : Bool) (M : ℕ) : ℕ :=
  open Classical in
  if h : ∃ p, p < m ∧ M.testBit p = false ∧
      (if p + 1 = m then high else M.testBit (p + 1)) = false then
    toggle M (Nat.find h)
  else M + 1

private theorem nextBit_eq_toggle_of_exists {m : ℕ} {high : Bool} {M : ℕ}
    (h : ∃ p < m, M.testBit p = false ∧
      (if p + 1 = m then high else M.testBit (p + 1)) = false)
    {p : ℕ} (hp : p < m) (hp0 : M.testBit p = false)
    (hp1 : (if p + 1 = m then high else M.testBit (p + 1)) = false)
    (hmin : ∀ l < p, M.testBit l = true ∨
      (if l + 1 = m then high else M.testBit (l + 1)) = true) :
    nextBit m high M = toggle M p := by
  unfold nextBit
  rw [dite_eq_left_of_eq_true (eq_true h)]
  congr 1
  apply le_antisymm
  · exact Nat.find_min' _ ⟨hp, hp0, hp1⟩
  · by_contra hlt
    have hsp := Nat.find_spec (of_eq_true (eq_true h))
    rcases hmin _ (Nat.lt_of_not_ge hlt) with ht | ht
    · exact Bool.false_ne_true (hsp.2.1.symm.trans ht)
    · exact Bool.false_ne_true (hsp.2.2.symm.trans ht)

private theorem nextBit_eq_succ_of_not_exists {m : ℕ} {high : Bool} {M : ℕ}
    (h : ¬∃ p < m, M.testBit p = false ∧
      (if p + 1 = m then high else M.testBit (p + 1)) = false) :
    nextBit m high M = M + 1 := by
  unfold nextBit
  exact dite_eq_right_of_eq_false (eq_false h)

private theorem nextBit_altSeq {m k : ℕ} (hk : k < m) :
    nextBit m false (altSeq k) = altSeq (k + 1) := by
  rw [altSeq]
  refine nextBit_eq_toggle_of_exists ⟨k, hk, ?_, ?_⟩ hk ?_ ?_ ?_
  · simp [testBit_altSeq]
  · split_ifs <;> simp [testBit_altSeq]
  · simp [testBit_altSeq]
  · split_ifs <;> simp [testBit_altSeq]
  · intro l hl
    by_cases hodd : l % 2 = k % 2
    · right
      rw [ite_eq_right (by omega), testBit_altSeq, ite_eq_left (by omega)]
      simp [show (l + 1) % 2 ≠ k % 2 by omega]
    · left
      rw [testBit_altSeq, ite_eq_left hl]
      simp [hodd]

private theorem nextBit_congr_add {m₁ m₂ : ℕ} {h₁ h₂ : Bool} {M₁ M₂ c : ℕ}
    (hpred : ∀ p, (p < m₁ ∧ M₁.testBit p = false ∧
        (if p + 1 = m₁ then h₁ else M₁.testBit (p + 1)) = false) ↔
      (p < m₂ ∧ M₂.testBit p = false ∧
        (if p + 1 = m₂ then h₂ else M₂.testBit (p + 1)) = false))
    (htog : ∀ p < m₂, M₂.testBit p = false →
      (if p + 1 = m₂ then h₂ else M₂.testBit (p + 1)) = false →
      toggle M₁ p = c + toggle M₂ p)
    (hsucc : M₁ + 1 = c + (M₂ + 1)) :
    nextBit m₁ h₁ M₁ = c + nextBit m₂ h₂ M₂ := by
  unfold nextBit
  by_cases ex2 : ∃ p, p < m₂ ∧ M₂.testBit p = false ∧
      (if p + 1 = m₂ then h₂ else M₂.testBit (p + 1)) = false
  · have ex1 : ∃ p, p < m₁ ∧ M₁.testBit p = false ∧
        (if p + 1 = m₁ then h₁ else M₁.testBit (p + 1)) = false :=
      ex2.imp fun _ hp => (hpred _).mpr hp
    rw [dite_eq_left_of_eq_true (eq_true ex1), dite_eq_left_of_eq_true (eq_true ex2)]
    have h1 : ∃ p, p < m₁ ∧ M₁.testBit p = false ∧
        (if p + 1 = m₁ then h₁ else M₁.testBit (p + 1)) = false := of_eq_true (eq_true ex1)
    have h2 : ∃ p, p < m₂ ∧ M₂.testBit p = false ∧
        (if p + 1 = m₂ then h₂ else M₂.testBit (p + 1)) = false := of_eq_true (eq_true ex2)
    have hfind : Nat.find h1 = Nat.find h2 := by
      apply le_antisymm
      · exact Nat.find_min' h1 ((hpred _).mpr (Nat.find_spec h2))
      · exact Nat.find_min' h2 ((hpred _).mp (Nat.find_spec h1))
    have hsp := Nat.find_spec h2
    rw [hfind]
    exact htog _ hsp.1 hsp.2.1 hsp.2.2
  · have ex1 : ¬∃ p, p < m₁ ∧ M₁.testBit p = false ∧
        (if p + 1 = m₁ then h₁ else M₁.testBit (p + 1)) = false :=
      fun ⟨p, hp⟩ => ex2 ⟨p, (hpred p).mp hp⟩
    rw [dite_eq_right_of_eq_false (eq_false ex1), dite_eq_right_of_eq_false (eq_false ex2)]
    exact hsucc

private theorem nextBit_succ_add_two_pow (b : Bool) {m M : ℕ} (hM : M < 2 ^ m - 1) :
    nextBit (m + 1) b (2 ^ m + M) = 2 ^ m + nextBit m true M := by
  have hMlt : M < 2 ^ m := hM.trans_le (Nat.sub_le _ _)
  refine nextBit_congr_add (fun p => ?_) (fun p hp _ _ => toggle_two_pow_add hMlt hp) (by omega)
  rcases lt_trichotomy p m with hpm | rfl | hmp
  · have hp1 : p + 1 ≠ m + 1 := by omega
    rw [ite_eq_right hp1, testBit_two_pow_add_of_lt hMlt, ite_eq_left hpm,
      testBit_two_pow_add_of_lt hMlt]
    by_cases h1 : p + 1 < m
    · simp [h1, hpm, show p + 1 ≠ m by omega, show p < m + 1 by omega]
    · simp [show p + 1 = m by omega, hpm, show p < m + 1 by omega]
  · simp [testBit_two_pow_add_of_lt hMlt]
  · constructor <;> rintro ⟨h, _⟩ <;> omega

private theorem nextBit_succ_true_of_lt {m M : ℕ} (hM : M < 2 ^ m - 1) :
    nextBit (m + 1) true M = nextBit m false M := by
  have hMlt : M < 2 ^ m := hM.trans_le (Nat.sub_le _ _)
  rw [← zero_add (nextBit m false M)]
  refine nextBit_congr_add (fun p => ?_) (fun _ _ _ _ => (zero_add _).symm)
    (zero_add (M + 1)).symm
  rcases lt_trichotomy p m with hpm | rfl | hmp
  · have hp1 : p + 1 ≠ m + 1 := by omega
    rw [ite_eq_right hp1]
    by_cases h1 : p + 1 = m
    · rw [ite_eq_left h1, h1, Nat.testBit_lt_two_pow hMlt]
      simp [hpm, show p < m + 1 by omega]
    · simp [h1, hpm, show p < m + 1 by omega]
  · simp [Nat.testBit_lt_two_pow hMlt]
  · constructor <;> rintro ⟨h, _⟩ <;> omega

private theorem nextBit_succ_true_top (m : ℕ) :
    nextBit (m + 1) true (2 ^ m - 1) = 2 ^ m := by
  have hno : ¬∃ p < m + 1, (2 ^ m - 1).testBit p = false ∧
      (if p + 1 = m + 1 then true else (2 ^ m - 1).testBit (p + 1)) = false := by
    rintro ⟨p, hp, h0, h1⟩
    rw [Nat.testBit_two_pow_sub_one] at h0
    by_cases hpm : p < m
    · simp [hpm] at h0
    · obtain rfl : p = m := by omega
      simp at h1
  rw [nextBit_eq_succ_of_not_exists hno]
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-- Mutual induction invariant for `(nextBit m false)^[k] 0` and `(nextBit m true)^[k] 0`. -/
private structure NextBitInv (m : ℕ) : Prop where
  fLt : ∀ k < 2 * Nat.fib (m + 1) - 1, (nextBit m false)^[k] 0 < 2 ^ m - 1
  fEnd : (nextBit m false)^[2 * Nat.fib (m + 1) - 1] 0 = 2 ^ m - 1
  fAlt : ∀ k ≤ m, (nextBit m false)^[k] 0 = altSeq k
  fInc : ∀ k < 2 * Nat.fib (m + 1) - 1, (nextBit m false)^[k] 0 < (nextBit m false)^[k + 1] 0
  tLt : ∀ k < 2 * Nat.fib (m + 2) - 3, (nextBit m true)^[k] 0 < 2 ^ m - 1
  tEnd : (nextBit m true)^[2 * Nat.fib (m + 2) - 3] 0 = 2 ^ m - 1
  tAlt : ∀ k ≤ m - 1, (nextBit m true)^[k] 0 = altSeq k
  tInc : ∀ k < 2 * Nat.fib (m + 2) - 3, (nextBit m true)^[k] 0 < (nextBit m true)^[k + 1] 0

private theorem le_two_mul_fib_sub_one {m : ℕ} (hm : 1 ≤ m) :
    m ≤ 2 * Nat.fib (m + 1) - 1 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | @succ r hr ihr =>
    have : 1 ≤ Nat.fib r := Nat.fib_pos.mpr (by omega)
    have : 1 ≤ Nat.fib (r + 1) := Nat.fib_pos.mpr (by omega)
    have hf := Nat.fib_add_two (n := r)
    rw [show r + 1 + 1 = r + 2 by ring]
    omega

private theorem nextBitInv_one : NextBitInv 1 := by
  have h01 : nextBit 1 false 0 = 1 := by
    simpa [altSeq, toggle] using nextBit_altSeq (m := 1) (k := 0) Nat.one_pos
  have h11 : nextBit 1 true 0 = 1 :=
    nextBit_eq_succ_of_not_exists (by
      rintro ⟨p, hp, -, h1⟩
      obtain rfl : p = 0 := by omega
      simp at h1)
  have hfib2 : 2 * Nat.fib (1 + 1) - 1 = 1 := by decide
  have hfib3 : 2 * Nat.fib (1 + 2) - 3 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hfib2] at hk
    obtain rfl : k = 0 := by omega
    simp
  · rw [hfib2]
    simpa using h01
  · intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp [altSeq, toggle, h01]
  · intro k hk
    rw [hfib2] at hk
    obtain rfl : k = 0 := by omega
    simp [h01]
  · intro k hk
    rw [hfib3] at hk
    obtain rfl : k = 0 := by omega
    simp
  · rw [hfib3]
    simpa using h11
  · intro k hk
    obtain rfl : k = 0 := by omega
    simp [altSeq]
  · intro k hk
    rw [hfib3] at hk
    obtain rfl : k = 0 := by omega
    simp [h11]

private theorem two_pow_succ_sub_one_eq (m : ℕ) : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [pow_succ']
  omega

private theorem nextBit_false_succ_step {m : ℕ} (hm : 1 ≤ m) (ih : NextBitInv m) :
    (∀ k < 2 * Nat.fib (m + 2) - 1, (nextBit (m + 1) false)^[k] 0 < 2 ^ (m + 1) - 1) ∧
    (nextBit (m + 1) false)^[2 * Nat.fib (m + 2) - 1] 0 = 2 ^ (m + 1) - 1 ∧
    (∀ k ≤ m + 1, (nextBit (m + 1) false)^[k] 0 = altSeq k) ∧
    (∀ k < 2 * Nat.fib (m + 2) - 1,
      (nextBit (m + 1) false)^[k] 0 < (nextBit (m + 1) false)^[k + 1] 0) := by
  have hm1 : 1 ≤ Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
  have hm0 : 1 ≤ Nat.fib m := Nat.fib_pos.mpr (by omega)
  have hfib_step := Nat.fib_add_two (n := m)
  have hm_le_L0 := le_two_mul_fib_sub_one hm
  have hf_alt (k : ℕ) (hk : k ≤ m + 1) : (nextBit (m + 1) false)^[k] 0 = altSeq k := by
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [Function.iterate_succ_apply', ihk (by omega), nextBit_altSeq (by omega)]
  have hf_tail (d : ℕ) (hd : d ≤ (2 * Nat.fib (m + 2) - 3) - (m - 1)) :
      (nextBit (m + 1) false)^[(m + 1) + d] 0 =
        2 ^ m + (nextBit m true)^[(m - 1) + d] 0 := by
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      rw [hf_alt (m + 1) le_rfl, ih.tAlt (m - 1) le_rfl, altSeq_add_one_eq_two_pow_add hm]
    | succ d ihd =>
      rw [show (m + 1) + (d + 1) = ((m + 1) + d) + 1 by omega,
        Function.iterate_succ_apply', ihd (by omega),
        show (m - 1) + (d + 1) = ((m - 1) + d) + 1 by omega,
        Function.iterate_succ_apply']
      exact nextBit_succ_add_two_pow false (ih.tLt _ (by omega))
  refine ⟨?_, ?_, hf_alt, ?_⟩
  · intro k hk
    rcases lt_or_ge k (m + 1) with hk1 | hk1
    · rw [hf_alt k hk1.le]
      have hk2 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have hmpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hltm : altSeq k < 2 ^ m := (altSeq_lt_two_pow k).trans_le hk2
      rw [two_pow_succ_sub_one_eq]
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
      rw [hf_tail d (by omega), two_pow_succ_sub_one_eq]
      exact Nat.add_lt_add_left (ih.tLt _ (by omega)) _
  · have hd : 2 * Nat.fib (m + 2) - 1 = (m + 1) + ((2 * Nat.fib (m + 2) - 3) - (m - 1)) := by
      omega
    rw [hd, hf_tail _ le_rfl,
      show (m - 1) + ((2 * Nat.fib (m + 2) - 3) - (m - 1)) = 2 * Nat.fib (m + 2) - 3 by omega,
      ih.tEnd, two_pow_succ_sub_one_eq]
  · intro k hk
    rcases lt_or_ge k (m + 1) with hk1 | hk1
    · rw [hf_alt k (by omega), hf_alt (k + 1) (by omega)]
      exact altSeq_lt_succ k
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
      rw [hf_tail d (by omega), show ((m + 1) + d) + 1 = (m + 1) + (d + 1) by omega,
        hf_tail (d + 1) (by omega), show (m - 1) + (d + 1) = ((m - 1) + d) + 1 by omega]
      exact Nat.add_lt_add_left (ih.tInc _ (by omega)) _

private theorem nextBit_true_succ_pre {m : ℕ} (ih : NextBitInv m) {k : ℕ}
    (hk : k ≤ 2 * Nat.fib (m + 1) - 1) :
    (nextBit (m + 1) true)^[k] 0 = (nextBit m false)^[k] 0 := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk (by omega)]
    exact nextBit_succ_true_of_lt (ih.fLt k (by omega))

private theorem nextBit_true_succ_step {m : ℕ} (hm : 1 ≤ m) (ih : NextBitInv m) :
    (∀ k < 2 * Nat.fib (m + 3) - 3, (nextBit (m + 1) true)^[k] 0 < 2 ^ (m + 1) - 1) ∧
    (nextBit (m + 1) true)^[2 * Nat.fib (m + 3) - 3] 0 = 2 ^ (m + 1) - 1 ∧
    (∀ k ≤ m, (nextBit (m + 1) true)^[k] 0 = altSeq k) ∧
    (∀ k < 2 * Nat.fib (m + 3) - 3,
      (nextBit (m + 1) true)^[k] 0 < (nextBit (m + 1) true)^[k + 1] 0) := by
  have hm1 : 1 ≤ Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
  have hm0 : 1 ≤ Nat.fib m := Nat.fib_pos.mpr (by omega)
  have hfib_step := Nat.fib_add_two (n := m)
  have hfib_step1 := Nat.fib_add_two (n := m + 1)
  rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at hfib_step1
  have hlen_true : 2 * Nat.fib (m + 3) - 3 = (2 * Nat.fib (m + 1) - 1) + 1 +
      (2 * Nat.fib (m + 2) - 3) := by omega
  have ht_mid : (nextBit (m + 1) true)^[(2 * Nat.fib (m + 1) - 1) + 1] 0 = 2 ^ m := by
    rw [Function.iterate_succ_apply', nextBit_true_succ_pre ih le_rfl, ih.fEnd,
      nextBit_succ_true_top]
  have ht_tail (d : ℕ) (hd : d ≤ 2 * Nat.fib (m + 2) - 3) :
      (nextBit (m + 1) true)^[((2 * Nat.fib (m + 1) - 1) + 1) + d] 0 =
        2 ^ m + (nextBit m true)^[d] 0 := by
    induction d with
    | zero => simpa using ht_mid
    | succ d ihd =>
      rw [show ((2 * Nat.fib (m + 1) - 1) + 1) + (d + 1) =
          (((2 * Nat.fib (m + 1) - 1) + 1) + d) + 1 by omega,
        Function.iterate_succ_apply', ihd (by omega), Function.iterate_succ_apply']
      exact nextBit_succ_add_two_pow true (ih.tLt d (by omega))
  have ht_spec (k : ℕ) (hk : k < 2 * Nat.fib (m + 3) - 3) :
      (nextBit (m + 1) true)^[k] 0 < 2 ^ (m + 1) - 1 ∧
      (nextBit (m + 1) true)^[k] 0 < (nextBit (m + 1) true)^[k + 1] 0 := by
    have hmpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rcases lt_trichotomy k (2 * Nat.fib (m + 1) - 1) with hk1 | rfl | hk1
    · have h0 := ih.fLt k hk1
      refine ⟨?_, ?_⟩
      · rw [nextBit_true_succ_pre ih hk1.le, two_pow_succ_sub_one_eq]
        omega
      · rw [nextBit_true_succ_pre ih hk1.le, nextBit_true_succ_pre ih hk1]
        exact ih.fInc k hk1
    · refine ⟨?_, ?_⟩
      · rw [nextBit_true_succ_pre ih le_rfl, ih.fEnd, two_pow_succ_sub_one_eq]
        omega
      · rw [nextBit_true_succ_pre ih le_rfl, ih.fEnd, ht_mid]
        omega
    · obtain ⟨d, rfl⟩ :=
        Nat.exists_eq_add_of_le (show (2 * Nat.fib (m + 1) - 1) + 1 ≤ k by omega)
      refine ⟨?_, ?_⟩
      · rw [ht_tail d (by omega), two_pow_succ_sub_one_eq]
        exact Nat.add_lt_add_left (ih.tLt d (by omega)) _
      · rw [show (((2 * Nat.fib (m + 1) - 1) + 1) + d) + 1 =
              ((2 * Nat.fib (m + 1) - 1) + 1) + (d + 1) by omega,
          ht_tail d (by omega), ht_tail (d + 1) (by omega)]
        exact Nat.add_lt_add_left (ih.tInc d (by omega)) _
  exact ⟨fun k hk => (ht_spec k hk).1,
    by rw [hlen_true, ht_tail _ le_rfl, ih.tEnd, two_pow_succ_sub_one_eq],
    fun k hk => by
      rw [nextBit_true_succ_pre ih (hk.trans (le_two_mul_fib_sub_one hm))]
      exact ih.fAlt k hk,
    fun k hk => (ht_spec k hk).2⟩

private theorem iterate_nextBit_spec (m : ℕ) (hm : 1 ≤ m) : NextBitInv m := by
  induction m, hm using Nat.le_induction with
  | base => exact nextBitInv_one
  | @succ m hm ih =>
    obtain ⟨hfLt, hfEnd, hfAlt, hfInc⟩ := nextBit_false_succ_step hm ih
    obtain ⟨htLt, htEnd, htAlt, htInc⟩ := nextBit_true_succ_step hm ih
    exact ⟨hfLt, hfEnd, hfAlt, hfInc, htLt, htEnd, htAlt, htInc⟩

end BitCombinatorics

/-! ### Bland's rule on `dict α β n N` -/

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α β : K} {n : ℕ}

/-- At the top vertex `2 ^ n - 1`, no reduced cost is positive, so Bland's rule stops at
`.optimal`. -/
theorem blandStep_dict_top (hα : 0 < α) (n : ℕ) :
    (dict α β n (2 ^ n - 1) : Dictionary (Fin (n + n)) K).blandStep = .optimal := by
  rw [Dictionary.blandStep_eq_optimal_iff, Dictionary.blandEntering_eq_none_iff]
  intro u hu
  rw [mem_dict_basis α β (2 ^ n - 1)] at hu
  rw [dict_objCoeff α β (2 ^ n - 1) hu]
  have h1 : (2 ^ n - 1 : ℕ) < 2 ^ n := Nat.sub_lt Nat.one_le_two_pow Nat.one_pos
  have hbit : (2 ^ n - 1 : ℕ).testBit (pair u) = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (pair u).isLt
  have hc : ¬0 < cost α n (2 ^ n - 1) (pair u) := by
    rw [cost_pos_iff (K := K) hα h1]
    simp [hbit]
  exact not_lt.mp hc

private theorem bland_cand_spec {n N : ℕ}
    (ex : ∃ p < n, N.testBit p = false ∧
      (if p + 1 = n then false else N.testBit (p + 1)) = false) :
    ∃ p : Fin n, N.testBit p = false ∧
      (if (p : ℕ) + 1 = n then false else N.testBit ((p : ℕ) + 1)) = false ∧
      (∀ q : Fin n, N.testBit q = false →
        (if (q : ℕ) + 1 = n then false else N.testBit ((q : ℕ) + 1)) = false →
        (p : ℕ) ≤ q) ∧
      nextBit n false N = toggle N p := by
  classical
  let P (p : ℕ) : Prop :=
    p < n ∧ N.testBit p = false ∧ (if p + 1 = n then false else N.testBit (p + 1)) = false
  have ex' : ∃ p, P p := ex
  let p0 := Nat.find ex'
  have hp0 := Nat.find_spec ex'
  have hp_min : ∀ l < p0, N.testBit l = true ∨
      (if l + 1 = n then false else N.testBit (l + 1)) = true := fun l hl => by
    by_contra hcon
    push Not at hcon
    exact Nat.find_min ex' hl ⟨hl.trans hp0.1, Bool.eq_false_of_not_eq_true hcon.1,
      Bool.eq_false_of_not_eq_true hcon.2⟩
  refine ⟨⟨p0, hp0.1⟩, hp0.2.1, hp0.2.2, fun q hq0 hq1 =>
    Nat.find_min' ex' ⟨q.isLt, hq0, hq1⟩,
    nextBit_eq_toggle_of_exists ex hp0.1 hp0.2.1 hp0.2.2 hp_min⟩

private theorem blandEntering_dict {N : ℕ} (hα : 0 < α) (hN2 : N < 2 ^ n) (j : Fin n)
    (hj : N.testBit j = false)
    (hleft : ∀ k : Fin n, N.testBit k = false → N.testBit ((k : ℕ) + 1) = false →
      (var j (!flipped N j) : ℕ) ≤ k)
    (hright : ∀ k : Fin n, N.testBit k = false → (var j (!flipped N j) : ℕ) ≤ n + k) :
    (dict α β n N : Dictionary (Fin (n + n)) K).blandEntering =
      some (var j (!flipped N j)) := by
  have hsb := not_basic_var_not (n := n) N j
  rw [Dictionary.blandEntering_eq_some_iff, mem_dict_basis α β N]
  refine ⟨hsb, ?_, fun u hu hpos => ?_⟩
  · rw [dict_objCoeff α β N hsb, pair_var, cost_pos_iff (K := K) hα hN2]
    exact hj
  · rw [mem_dict_basis α β N] at hu
    rw [dict_objCoeff α β N hu, cost_pos_iff (K := K) hα hN2] at hpos
    rw [Fin.le_iff_val_le_val]
    induction u using Fin.addCases with
    | left k =>
      have hflk : flipped N k = false := by
        by_contra hne
        exact hu (by simp [Basic, isX_castAdd, pair_castAdd, Bool.eq_true_of_not_eq_false hne])
      have hk0 : N.testBit k = false := by simpa [pair_castAdd] using hpos
      have hk1 : N.testBit ((k : ℕ) + 1) = false := by
        have : (N.testBit k ^^ N.testBit ((k : ℕ) + 1)) = false := hflk
        rw [hk0] at this
        simpa using this
      simpa only [Fin.val_castAdd] using hleft k hk0 hk1
    | right k =>
      have hk0 : N.testBit k = false := by
        rw [pair_natAdd] at hpos
        exact hpos
      simpa only [Fin.val_natAdd] using hright k hk0

/-- At `N < 2 ^ n - 1`, Bland's entering variable is `var p (!flipped N p)` where `p` is either
the smallest `p < n` with bits `p, p + 1` both `0` (entering `x_p`), or else the lowest zero bit
`j` (entering `w_j`), yielding `nextBit n false N` after pivoting. -/
theorem blandStep_dict (hα : 0 < α) (hβ : 2 * α < β) {N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ r s, (dict α β n N : Dictionary (Fin (n + n)) K).blandStep = .pivot r s ∧
      (dict α β n N : Dictionary (Fin (n + n)) K).pivot r s = dict α β n (nextBit n false N) := by
  have hN2 : N < 2 ^ n := hN.trans_le (Nat.sub_le _ _)
  by_cases ex : ∃ p < n, N.testBit p = false ∧
      (if p + 1 = n then false else N.testBit (p + 1)) = false
  · obtain ⟨p, hp_bit0, hp_spec2, hp_min_q, hnext⟩ := bland_cand_spec ex
    have hp_bit1 : N.testBit ((p : ℕ) + 1) = false := by
      by_cases h1 : (p : ℕ) + 1 = n
      · rw [h1]
        exact Nat.testBit_lt_two_pow hN2
      · simpa [h1] using hp_spec2
    have hfl : flipped N p = false := by simp [flipped, hp_bit0, hp_bit1]
    have hs_ent := blandEntering_dict (α := α) (β := β) hα hN2 p hp_bit0
      (fun k hk0 hk1 => by
        have h1 : (if (k : ℕ) + 1 = n then false else N.testBit ((k : ℕ) + 1)) = false := by
          split_ifs <;> simp [hk1]
        simpa [var, hfl] using hp_min_q k hk0 h1)
      (fun k _ => by
        simp only [var, hfl, Bool.not_false, ↓reduceIte, Fin.val_castAdd]
        omega)
    refine ⟨var p (flipped N p), var p (!flipped N p), ?_, ?_⟩
    · rw [Dictionary.blandStep_eq_pivot_iff]
      exact ⟨hs_ent, blandLeaving_dict hα hβ hp_bit0⟩
    · rw [hnext]
      exact pivot_dict_toggle hp_bit0
  · obtain ⟨j0, hj0, hj_bit, hlow⟩ := Nat.exists_lowest_zero hN
    let j : Fin n := ⟨j0, hj0⟩
    have hj_bit1 : N.testBit (j0 + 1) = true := by
      by_contra hcon
      have hf : N.testBit (j0 + 1) = false := Bool.eq_false_of_not_eq_true hcon
      exact ex ⟨j0, hj0, hj_bit, by split_ifs <;> simp [hf]⟩
    have hfl : flipped N j = true := by
      simp [flipped, hj_bit, hj_bit1, show (j : ℕ) = j0 from rfl]
    have hnext : nextBit n false N = toggle N j := by
      rw [nextBit_eq_succ_of_not_exists ex, toggle_of_lowest_zero hj_bit hlow]
    have hs_ent := blandEntering_dict (α := α) (β := β) hα hN2 j hj_bit
      (fun k hk0 hk1 => False.elim (ex ⟨k, k.isLt, hk0, by split_ifs <;> simp [hk1]⟩))
      (fun k hk0 => by
        have hle : (j : ℕ) ≤ (k : ℕ) := by
          by_contra hlt
          exact Bool.false_ne_true (hk0.symm.trans (hlow k (Nat.lt_of_not_ge hlt)))
        simp only [var, hfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Fin.val_natAdd]
        omega)
    refine ⟨var j (flipped N j), var j (!flipped N j), ?_, ?_⟩
    · rw [Dictionary.blandStep_eq_pivot_iff]
      exact ⟨hs_ent, blandLeaving_dict hα hβ hj_bit⟩
    · rw [hnext]
      exact pivot_dict_toggle hj_bit

/-- Running Bland's rule from vertex `k ≤ 2 * Nat.fib (n + 1) - 1` (`1 ≤ n`) with fuel `f`. -/
theorem blandRun_dict (hα : 0 < α) (hβ : 2 * α < β) {n : ℕ} (hn : 1 ≤ n)
    {k f : ℕ} (hk : k ≤ 2 * Nat.fib (n + 1) - 1) :
    (dict α β n ((nextBit n false)^[k] 0) : Dictionary (Fin (n + n)) K).run f =
      if k + f < 2 * Nat.fib (n + 1) - 1 then
        .outOfFuel (dict α β n ((nextBit n false)^[k + f] 0))
      else .optimal (dict α β n (2 ^ n - 1)) := by
  have hspec := iterate_nextBit_spec n hn
  induction f generalizing k with
  | zero =>
    rw [Dictionary.run, Dictionary.runWith]
    rcases lt_or_eq_of_le hk with hlt | rfl
    · obtain ⟨r, s, hstep, _⟩ := blandStep_dict (α := α) (β := β) hα hβ (hspec.fLt k hlt)
      simp [hlt, hstep]
    · simp [hspec.fEnd, blandStep_dict_top hα n]
  | succ f ih =>
    rw [Dictionary.run, Dictionary.runWith]
    rcases lt_or_eq_of_le hk with hlt | rfl
    · obtain ⟨r, s, hstep, hpiv⟩ := blandStep_dict (α := α) (β := β) hα hβ (hspec.fLt k hlt)
      rw [hstep]
      dsimp only
      rw [hpiv, ← Function.iterate_succ_apply' (nextBit n false) k 0,
        Nat.succ_eq_add_one, ← Dictionary.run, ih (by omega),
        show k + 1 + f = k + (f + 1) by omega]
    · simp [hspec.fEnd, blandStep_dict_top hα n]

/-- Objective strictly increases along every Bland pivot of `dict α β n`. -/
theorem objConst_dict_lt_nextBit (hα : 0 < α) (hβ : 2 * α < β) {N : ℕ}
    (hN : N < 2 ^ n - 1) :
    (dict α β n N : Dictionary (Fin (n + n)) K).objConst <
      (dict α β n (nextBit n false N)).objConst := by
  have hN2 : N < 2 ^ n := hN.trans_le (Nat.sub_le _ _)
  by_cases ex : ∃ p < n, N.testBit p = false ∧
      (if p + 1 = n then false else N.testBit (p + 1)) = false
  · obtain ⟨p, hp0, -, -, hnext⟩ := bland_cand_spec ex
    rw [hnext, dict_objConst, dict_objConst, zVal_toggle_top hp0 p.isLt]
    have hcp : 0 < cost α n N p := (cost_pos_iff (K := K) (α := α) hα hN2 p).mpr hp0
    exact lt_add_of_pos_right _ (mul_pos hcp (rowConst_pos (K := K) hα hβ N p))
  · obtain ⟨j0, hj0, hj_bit, hlow⟩ := Nat.exists_lowest_zero hN
    rw [nextBit_eq_succ_of_not_exists ex, ← toggle_of_lowest_zero hj_bit hlow,
      dict_objConst, dict_objConst, zVal_toggle_top hj_bit hj0]
    have hcj : 0 < cost α n N j0 := (cost_pos_iff (K := K) (α := α) hα hN2 ⟨j0, hj0⟩).mpr hj_bit
    exact lt_add_of_pos_right _ (mul_pos hcj (rowConst_pos (K := K) hα hβ N j0))

/-- Objective strictly increases between any two stages `k < l` along the Bland run. -/
theorem objConst_dict_lt_of_run (hα : 0 < α) (hβ : 2 * α < β) {n : ℕ} (hn : 1 ≤ n)
    {k l : ℕ} (hkl : k < l) (hl : l ≤ 2 * Nat.fib (n + 1) - 1) :
    (dict α β n ((nextBit n false)^[k] 0) : Dictionary (Fin (n + n)) K).objConst <
      (dict α β n ((nextBit n false)^[l] 0)).objConst := by
  have hspec := iterate_nextBit_spec n hn
  induction l, hkl using Nat.le_induction with
  | base =>
    rw [Function.iterate_succ_apply']
    exact objConst_dict_lt_nextBit hα hβ (hspec.fLt k (by omega))
  | succ l hkl ih =>
    have hstep : (dict α β n ((nextBit n false)^[l] 0) : Dictionary (Fin (n + n)) K).objConst <
        (dict α β n ((nextBit n false)^[l + 1] 0)).objConst := by
      rw [Function.iterate_succ_apply']
      exact objConst_dict_lt_nextBit hα hβ (hspec.fLt l (by omega))
    exact (ih (by omega)).trans hstep

end Ordered

section BasisInjectivity

variable {K : Type*} [Field K] {α β : K}

/-- Visited vertices along the Bland run are strictly increasing, so their bases are pairwise
distinct. -/
theorem pairwise_distinct_bases_run {n k l : ℕ} (hn : 1 ≤ n)
    (hk : k < l) (hl : l ≤ 2 * Nat.fib (n + 1) - 1) :
    (dict α β n ((nextBit n false)^[k] 0) : Dictionary (Fin (n + n)) K).basis ≠
      (dict α β n ((nextBit n false)^[l] 0) : Dictionary (Fin (n + n)) K).basis := by
  have hspec := iterate_nextBit_spec n hn
  have hmono : ∀ a b, a < b → b ≤ 2 * Nat.fib (n + 1) - 1 →
      (nextBit n false)^[a] 0 < (nextBit n false)^[b] 0 := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact hspec.fInc a (by omega)
    | succ b hab ih => exact (ih (by omega)).trans (hspec.fInc b (by omega))
  have hlt_pow : ∀ a ≤ 2 * Nat.fib (n + 1) - 1, (nextBit n false)^[a] 0 < 2 ^ n := by
    intro a ha
    rcases lt_or_eq_of_le ha with hlt | rfl
    · exact (hspec.fLt a hlt).trans_le (Nat.sub_le _ _)
    · rw [hspec.fEnd]
      exact Nat.sub_lt Nat.one_le_two_pow Nat.one_pos
  intro heq
  have := eq_of_dict_basis_eq (hlt_pow k (hk.le.trans hl)) (hlt_pow l hl) heq
  exact (hmono k l hk hl).ne this

end BasisInjectivity

end AvisChvatal

open AvisChvatal

section MainTheorems

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Generalized Avis–Chvátal theorem**: for any `0 < α` and `2 * α < β` (`1 ≤ n`), Bland's
rule started from the slack dictionary of `(avisChvatalMatrix α n, avisChvatalRhs β n,
avisChvatalObj α n)` reaches `dict α β n ((nextBit n false)^[f] 0)` after `f < 2 * Nat.fib (n + 1)
- 1` pivots and stops at `.optimal (dict α β n (2 ^ n - 1))` once `f ≥ 2 * Nat.fib (n + 1) - 1`. -/
theorem blandRun_avisChvatalGen {α β : K} (hα : 0 < α) (hβ : 2 * α < β)
    {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (slackDictionary (avisChvatalMatrix α n) (avisChvatalRhs β n)
        (avisChvatalObj α n) : Dictionary (Fin (n + n)) K).run f =
      if f < 2 * Nat.fib (n + 1) - 1 then
        .outOfFuel (dict α β n ((nextBit n false)^[f] 0))
      else .optimal (dict α β n (2 ^ n - 1)) := by
  rw [slackDictionary_avisChvatal]
  conv_lhs => rw [← Function.iterate_zero_apply (nextBit n false) 0]
  rw [blandRun_dict hα hβ hn (Nat.zero_le _), zero_add]

/-- **Avis–Chvátal (1978)** ([AvisChvatal1978]): on the `n`-dimensional unit-RHS perturbed cube
(`β = 1`, `0 < ε < 1 / 2`, `1 ≤ n`), Bland's smallest-index pivoting rule makes **exactly**
`2 * Nat.fib (n + 1) - 1` pivots before stopping at `.optimal`. -/
theorem blandRun_avisChvatal {ε : K} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (slackDictionary (avisChvatalMatrix ε n) (avisChvatalRhs (1 : K) n)
        (avisChvatalObj ε n) : Dictionary (Fin (n + n)) K).run f =
      if f < 2 * Nat.fib (n + 1) - 1 then
        .outOfFuel (dict ε (1 : K) n ((nextBit n false)^[f] 0))
      else .optimal (dict ε (1 : K) n (2 ^ n - 1)) :=
  blandRun_avisChvatalGen hε0 (by linarith) hn f

/-- Fuel `f` runs out of fuel for Bland's rule on the unit-RHS Avis–Chvátal program (`1 ≤ n`) iff
`f < 2 * Nat.fib (n + 1) - 1`. -/
theorem exists_run_avisChvatal_eq_outOfFuel_iff {ε : K} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (∃ D, (slackDictionary (avisChvatalMatrix ε n) (avisChvatalRhs (1 : K) n)
        (avisChvatalObj ε n) : Dictionary (Fin (n + n)) K).run f = .outOfFuel D) ↔
      f < 2 * Nat.fib (n + 1) - 1 := by
  rw [blandRun_avisChvatal hε0 hε1 hn f]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, hD⟩ => hD.elim, fun h' => absurd h' h⟩

/-- On the `n`-dimensional Klee–Minty program (`α = 10`, `β = 100`, `1 ≤ n`), Bland's rule
(`Dictionary.run`) takes **exactly** `2 * Nat.fib (n + 1) - 1` pivots before stopping at `.optimal`.
-/
theorem blandRun_kleeMinty {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n)
        (kleeMintyObj n) : Dictionary (Fin (n + n)) K).run f =
      if f < 2 * Nat.fib (n + 1) - 1 then
        .outOfFuel (dict (10 : K) (100 : K) n ((nextBit n false)^[f] 0))
      else .optimal (dict (10 : K) (100 : K) n (2 ^ n - 1)) :=
  blandRun_avisChvatalGen (α := (10 : K)) (β := (100 : K)) (by norm_num) (by norm_num) hn f

/-- Fuel `f` runs out of fuel for Bland's rule on the `n`-dimensional Klee–Minty program
(`1 ≤ n`) iff `f < 2 * Nat.fib (n + 1) - 1`. -/
theorem exists_run_kleeMinty_eq_outOfFuel_iff {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (∃ D, (slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n)
        (kleeMintyObj n) : Dictionary (Fin (n + n)) K).run f = .outOfFuel D) ↔
      f < 2 * Nat.fib (n + 1) - 1 := by
  rw [blandRun_kleeMinty hn f]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, hD⟩ => hD.elim, fun h' => absurd h' h⟩

/-- **Optimum of the generalized Avis–Chvátal program**: for `0 < α` and `2 * α < β`, the maximum
of the `(n + 1)`-dimensional program is `β ^ n`. -/
theorem isGreatest_avisChvatalGen {α β : K} (hα : 0 < α) (hβ : 2 * α < β) (n : ℕ) :
    IsGreatest ((avisChvatalObj α (n + 1) ⬝ᵥ ·) ''
      {x | 0 ≤ x ∧ avisChvatalMatrix α (n + 1) *ᵥ x ≤ avisChvatalRhs β (n + 1)}) (β ^ n) := by
  have hβpos : 0 < β := by linarith
  set S : Dictionary (Fin (n + 1 + (n + 1))) K :=
    slackDictionary (avisChvatalMatrix α (n + 1)) (avisChvatalRhs β (n + 1))
      (avisChvatalObj α (n + 1))
  have hS : S.Feasible := (feasible_slackDictionary_iff _ _ _).2 fun i => by
    simp only [Pi.zero_apply, avisChvatalRhs]
    exact pow_nonneg hβpos.le _
  have hrun := blandRun_avisChvatalGen (K := K) hα hβ (Nat.le_add_left 1 n)
    (2 * Nat.fib (n + 2) - 1)
  rw [ite_eq_right (lt_irrefl _)] at hrun
  obtain ⟨h1, h2, -, h4⟩ := S.run_eq_optimal hS hrun
  rw [← image_value_slackDictionary, S.image_value_feasibleSet_eq h1, ← objConst_dict_top α β n]
  exact (dict α β (n + 1) (2 ^ (n + 1) - 1) : Dictionary _ K).isGreatest_value h2 h4

/-- **Optimum of the unit-RHS Avis–Chvátal program**: for `0 < ε < 1 / 2`, the maximum of the
`(n + 1)`-dimensional program with unit right-hand side `fun _ => 1` is `1`. -/
theorem isGreatest_avisChvatal {ε : K} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (n : ℕ) :
    IsGreatest ((avisChvatalObj ε (n + 1) ⬝ᵥ ·) ''
      {x | 0 ≤ x ∧ avisChvatalMatrix ε (n + 1) *ᵥ x ≤ fun _ => 1}) (1 : K) := by
  have h := isGreatest_avisChvatalGen (K := K) hε0 (by linarith : 2 * ε < 1) n
  have hrhs : avisChvatalRhs (1 : K) (n + 1) = fun _ => 1 := funext fun _ => one_pow _
  rwa [hrhs, one_pow] at h

end MainTheorems

/-! ### Exponential `2^{Ω(n)}` and `φ^n` lower bounds on `2 * Nat.fib (n + 1) - 1` -/

section ExponentialBounds

/-- Explicit exponential lower bound on Bland's pivot count: `2 ^ (n / 2) ≤ 2 * Nat.fib (n + 1) - 1`
for every `n : ℕ` (in particular all `1 ≤ n`). -/
theorem two_pow_half_le_two_mul_fib_sub_one (n : ℕ) :
    2 ^ (n / 2) ≤ 2 * Nat.fib (n + 1) - 1 := by
  have hfib (m : ℕ) : 2 ^ (m / 2) ≤ Nat.fib (m + 1) := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m with
      | 0 => simp
      | 1 => simp
      | m + 2 =>
        have ih0 := ih m (by omega)
        have hstep : Nat.fib (m + 1) ≤ Nat.fib (m + 2) := Nat.fib_le_fib_succ
        rw [show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ',
          show m + 2 + 1 = m + 1 + 2 by ring, Nat.fib_add_two,
          show m + 1 + 1 = m + 2 by ring]
        omega
  have hpos : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
  exact (hfib n).trans (by omega)

/-- Exact golden-ratio lower bound on Bland's pivot count ([AvisChvatal1978]): for every
`n ≥ 2`, `Real.goldenRatio ^ n ≤ (2 * Nat.fib (n + 1) - 1 : ℕ)`. -/
theorem goldenRatio_pow_le_two_mul_fib_sub_one {n : ℕ} (hn : 2 ≤ n) :
    Real.goldenRatio ^ n ≤ ((2 * Nat.fib (n + 1) - 1 : ℕ) : ℝ) := by
  have hconj_neg : Real.goldenConj < 0 := by
    linarith [Real.one_lt_goldenRatio, Real.goldenRatio_add_goldenConj]
  have hconj_gt : -1 < Real.goldenConj := by
    have hsq : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [Real.goldenConj]
    linarith
  have hfib_le : Nat.fib n ≤ Nat.fib (n + 1) - 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hpos : 1 ≤ Nat.fib (m + 1) := Nat.fib_pos.mpr (Nat.succ_pos m)
    conv_rhs =>
      rw [show m + 2 + 1 = m + 1 + 2 by ring, Nat.fib_add_two,
        show m + 1 + 1 = m + 2 by ring]
    omega
  have hpos_fib : 1 ≤ 2 * Nat.fib (n + 1) := by
    have : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
    omega
  have hcast : ((2 * Nat.fib (n + 1) - 1 : ℕ) : ℝ) = 2 * (Nat.fib (n + 1) : ℝ) - 1 := by
    rw [Nat.cast_sub hpos_fib]
    push_cast
    rfl
  rw [hcast, ← Real.fib_succ_sub_goldenConj_mul_fib n]
  have hmul : -Real.goldenConj * (Nat.fib n : ℝ) ≤ (Nat.fib n : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.fib n)]
  have hfib_le_r : (Nat.fib n : ℝ) ≤ (Nat.fib (n + 1) : ℝ) - 1 := by
    have hle : Nat.fib n + 1 ≤ Nat.fib (n + 1) := by omega
    cast_linarith
  linarith

end ExponentialBounds

end Cslib.Algorithms.Lean.Simplex
