/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Computability.Communication.SignRank
public import Mathlib.Data.Finset.Basic

import CslibFrontier.Computability.Communication.SymmetricPatternSignRank.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-loss `Exactly-t` and exponential `MOD_m` pattern sign-rank lower bounds

Defines `Cslib.Communication.modCountBool` and derives the zero-loss `k ≤ signRank` bound for
`Exactly-t` (`signRank_patternFun_exactlyT_ge`) as well as exponential sign-rank lower bounds for
`MOD_3` at `k = 64` (`two_pow_le_signRank_patternFun_modCountThree`) and all moduli `m ≥ 3` at
`k = 256 ^ m` (`two_pow_le_signRank_patternFun_modCount`).
-/

public section

namespace Cslib.Communication

open Finset Cslib

/-! ### `Exactly-t` and `MOD_m` pattern sign-rank bounds -/

/-- Computable modular Hamming-weight predicate `MOD_m` (`true` iff the Hamming weight is divisible
by `m`, i.e. `!Cslib.Circuits.Boolean.modGate m n z`; defined directly here for the
exact-divisibility convention without importing the `AC⁰[q]` circuit hierarchy of
`ModGates.lean`). -/
@[expose] def modCountBool (m n : ℕ) (z : Fin n → Bool) : Bool :=
  decide (#(univ.filter fun i : Fin n => z i = true) % m = 0)

/-- Zero-loss `k ≤ signRank` lower bound for the `Exactly-t` pattern function (`1 ≤ t < n`). -/
theorem signRank_patternFun_exactlyT_ge {n k t : ℕ} (hk : 1 ≤ k) (ht1 : 1 ≤ t) (htn : t < n) :
    k ≤ signRank (patternFun n k fun z : Fin n → Bool =>
      decide (#(univ.filter fun i => z i = true) = t)) := by
  let D : Fin (n + 1) → Bool := fun m => decide (m.val = t)
  have haL : (t - 1) + 2 ≤ n := by omega
  have hspan : ∀ j : Fin n, D j.castSucc ≠ D j.succ → t - 1 ≤ j.val ∧ j.val < (t - 1) + 2 := by
    intro j hj
    dsimp only [D] at hj
    have hc1 : j.castSucc.val = j.val := rfl
    have hc2 : j.succ.val = j.val + 1 := rfl
    rw [hc1, hc2] at hj
    by_cases h1 : j.val = t
    · omega
    · by_cases h2 : j.val + 1 = t
      · omega
      · simp [h1, h2] at hj
  let j₁ : Fin n := ⟨t - 1, by omega⟩
  let j₂ : Fin n := ⟨t, htn⟩
  have hfilter : univ.filter (fun j : Fin n => D j.castSucc ≠ D j.succ) = {j₁, j₂} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, D]
    have hc1 : j.castSucc.val = j.val := rfl
    have hc2 : j.succ.val = j.val + 1 := rfl
    rw [hc1, hc2]
    constructor
    · intro hj
      by_cases h1 : j.val = t - 1
      · exact Or.inl (Fin.ext h1)
      · by_cases h2 : j.val = t
        · exact Or.inr (Fin.ext h2)
        · have h3 : j.val + 1 ≠ t := by omega
          simp [h2, h3] at hj
    · rintro (rfl | rfl)
      · have h1 : t - 1 ≠ t := by omega
        have h2 : t - 1 + 1 = t := by omega
        simp [j₁, h1, h2]
      · simp [j₂]
  have hS : profileSignChanges D = 2 := by
    rw [profileSignChanges, hfilter, card_pair]
    intro heq
    have hv : t - 1 = t := congrArg Fin.val heq
    omega
  have hge := signRank_patternFun_symmetric_span_ge (k := k) (a := t - 1) (L := 2) hk haL D hspan
  dsimp only at hge
  rw [hS] at hge
  have hlhs : √((k : ℝ) ^ 2) / ((4 ^ (2 - 2) * (2).choose 2 : ℕ) : ℝ) = (k : ℝ) := by
    rw [Real.sqrt_sq (Nat.cast_nonneg k)]
    norm_num
  rw [hlhs] at hge
  exact_mod_cast hge

/-- Exponential sign-rank lower bound for `MOD_3` pattern matrices at block length `k = 64`. -/
theorem two_pow_le_signRank_patternFun_modCountThree {n : ℕ} :
    2 ^ (n / 3 - 1) ≤ signRank (patternFun n 64 (modCountBool 3 n)) := by
  let q := n / 3
  let n' := 3 * q
  have hn'_le : n' ≤ n := Nat.mul_div_le n 3
  have hsub :
      signRank (patternFun n' 64 (modCountBool 3 n')) ≤
        signRank (patternFun n 64 (modCountBool 3 n)) := by
    have hsh := signRank_patternFun_weightShift_le (n := n) (k := 64) (a := 0) (L := n') (by omega)
      (by simpa only [zero_add] using hn'_le) (fun w => decide (w % 3 = 0))
    have heq1 : (fun z : Fin n' → Bool =>
        decide ((0 + #(univ.filter fun i : Fin n' => z i = true)) % 3 = 0)) =
        modCountBool 3 n' := funext fun _ => by simp [modCountBool]
    have heq2 : (fun z : Fin n → Bool =>
        decide (#(univ.filter fun i : Fin n => z i = true) % 3 = 0)) =
        modCountBool 3 n := rfl
    rwa [heq1, heq2] at hsh
  let D : Fin (n' + 1) → Bool := fun m => decide (m.val % 3 = 0)
  have hS : profileSignChanges D = 2 * q := by
    let T_same := univ.filter fun j : Fin n' => D j.castSucc = D j.succ
    have hsum : #T_same + profileSignChanges D = 3 * q := card_same_add_profileSignChanges D
    have hsame_card : #T_same = q := by
      rw [← card_range q]
      symm
      refine card_bij (fun c (hc : c ∈ range q) =>
        (⟨3 * c + 1, by
          have := mem_range.mp hc
          exact show 3 * c + 1 < 3 * q by omega⟩ : Fin n')) ?_ ?_ ?_
      · intro c hc
        have hcq : c < q := mem_range.mp hc
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only [D]
        have hlt : 3 * c + 1 < 3 * q := by omega
        have hc1 : ((⟨3 * c + 1, hlt⟩ : Fin n').castSucc).val % 3 = 1 := by
          change (3 * c + 1) % 3 = 1
          omega
        have hc2 : ((⟨3 * c + 1, hlt⟩ : Fin n').succ).val % 3 = 2 := by
          change (3 * c + 1 + 1) % 3 = 2
          omega
        rw [hc1, hc2]
        decide
      · intro c₁ _ c₂ _ heq
        have hv : 3 * c₁ + 1 = 3 * c₂ + 1 := congrArg Fin.val heq
        omega
      · intro j hj
        have heq := (mem_filter.mp hj).2
        dsimp only [D] at heq
        have hjlt : j.val < 3 * q := j.isLt
        have hr : j.val % 3 = 1 := by
          have hc1 : j.castSucc.val = j.val := rfl
          have hc2 : j.succ.val = j.val + 1 := rfl
          rw [hc1, hc2] at heq
          rcases (by omega : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2) with h0 | h1 | h2
          · have hnext : (j.val + 1) % 3 = 1 := by omega
            rw [h0, hnext] at heq
            simp at heq
          · exact h1
          · have hnext : (j.val + 1) % 3 = 0 := by omega
            rw [h2, hnext] at heq
            simp at heq
        refine ⟨j.val / 3, mem_range.mpr (by omega),
          Fin.ext (show 3 * (j.val / 3) + 1 = j.val by omega)⟩
    omega
  have hge := signRank_patternFun_symmetric_ge (n := n') (k := 64) (by omega) D
  dsimp only at hge
  rw [hS] at hge
  have hnum : √(((64 : ℕ) : ℝ) ^ (2 * q)) = (2 : ℝ) ^ (6 * q) := by
    have h64 : (((64 : ℕ) : ℝ) ^ (2 * q)) = ((2 : ℝ) ^ (6 * q)) ^ 2 := by
      rw [Nat.cast_ofNat, show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [h64, Real.sqrt_sq (by positivity)]
  have hden_nat : 4 ^ (n' - 2 * q) * n'.choose (2 * q) ≤ 2 ^ (5 * q) := by
    have hsub_q : n' - 2 * q = q := show 3 * q - 2 * q = q by omega
    rw [hsub_q]
    calc 4 ^ q * (3 * q).choose (2 * q)
        ≤ 4 ^ q * 2 ^ (3 * q) :=
          Nat.mul_le_mul_left (4 ^ q) (Nat.choose_le_two_pow (3 * q) (2 * q))
      _ = (2 ^ 2) ^ q * 2 ^ (3 * q) := by norm_num
      _ = 2 ^ (5 * q) := by rw [← pow_mul, ← pow_add, show 2 * q + 3 * q = 5 * q by omega]
  have hden_pos : (0 : ℝ) < ((4 ^ (n' - 2 * q) * n'.choose (2 * q) : ℕ) : ℝ) := by
    have hc : 0 < n'.choose (2 * q) := Nat.choose_pos (show 2 * q ≤ 3 * q by omega)
    have hp : 0 < 4 ^ (n' - 2 * q) := Nat.pos_of_ne_zero (by positivity)
    exact_mod_cast Nat.mul_pos hp hc
  have hden_real : ((4 ^ (n' - 2 * q) * n'.choose (2 * q) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (5 * q) := by
    exact_mod_cast hden_nat
  have hpow_q : (2 : ℝ) ^ q ≤
      √(((64 : ℕ) : ℝ) ^ (2 * q)) / ((4 ^ (n' - 2 * q) * n'.choose (2 * q) : ℕ) : ℝ) := by
    rw [hnum, le_div_iff₀ hden_pos]
    calc (2 : ℝ) ^ q * ((4 ^ (n' - 2 * q) * n'.choose (2 * q) : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ (5 * q) := mul_le_mul_of_nonneg_left hden_real (by positivity)
      _ = (2 : ℝ) ^ (6 * q) := by rw [← pow_add, show q + 5 * q = 6 * q by omega]
  have hq_nat : 2 ^ q ≤ signRank (patternFun n' 64 (modCountBool 3 n')) := by
    have hf_eq :
        (fun z : Fin n' → Bool =>
          D ⟨#(univ.filter fun i => z i = true),
            Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n'))⟩) =
        modCountBool 3 n' := rfl
    rw [hf_eq] at hge
    exact_mod_cast hpow_q.trans hge
  exact (Nat.pow_le_pow_right (by omega) (Nat.sub_le q 1)).trans (hq_nat.trans hsub)

/-- Exponential `2 ^ n` sign-rank lower bound for all-modulus `MOD_m` (`m ≥ 3`, including composite
moduli) pattern matrices at block length `k = 256 ^ m`. -/
theorem two_pow_le_signRank_patternFun_modCount {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    2 ^ n ≤ signRank (patternFun n (256 ^ m) (modCountBool m n)) := by
  let D : Fin (n + 1) → Bool := fun w => decide (w.val % m = 0)
  let S := profileSignChanges D
  let Q := (n - 1) / m
  have hQ_le_S : Q + 1 ≤ S := by
    let emb : ℕ → Fin n := fun c =>
      if h : m * c < n then ⟨m * c, h⟩ else ⟨0, by omega⟩
    have hmc_bound : ∀ {c : ℕ}, c ≤ Q → m * c < n := fun {c} hcQ => by
      have h1 : m * c ≤ m * Q := Nat.mul_le_mul_left m hcQ
      have h2 : m * Q ≤ n - 1 := Nat.mul_div_le (n - 1) m
      omega
    have hmaps : ∀ c ∈ range (Q + 1),
        emb c ∈ univ.filter (fun j : Fin n => D j.castSucc ≠ D j.succ) := by
      intro c hc
      have hmc_lt : m * c < n := hmc_bound (Nat.lt_succ_iff.mp (mem_range.mp hc))
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      dsimp only [D, emb]
      simp only [hmc_lt, ↓reduceDIte]
      have hc1 : (m * c) % m = 0 := Nat.mul_mod_right m c
      have hc2 : (m * c + 1) % m = 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      change decide ((m * c) % m = 0) ≠ decide ((m * c + 1) % m = 0)
      rw [hc1, hc2]
      decide
    have hinj : Set.InjOn emb ↑(range (Q + 1)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 : m * c₁ < n := hmc_bound (Nat.lt_succ_iff.mp (mem_range.mp (mem_coe.mp hc₁)))
      have h2 : m * c₂ < n := hmc_bound (Nat.lt_succ_iff.mp (mem_range.mp (mem_coe.mp hc₂)))
      have hv : (emb c₁).val = (emb c₂).val := congrArg Fin.val heq
      dsimp only [emb] at hv
      simp only [h1, h2, ↓reduceDIte] at hv
      exact Nat.eq_of_mul_eq_mul_left (by omega) hv
    have hcard_le := card_le_card_of_injOn emb hmaps hinj
    rw [card_range] at hcard_le
    exact hcard_le
  have hn_le_mS : n ≤ m * S := by
    have hdiv := Nat.div_add_mod (n - 1) m
    have hmod : (n - 1) % m < m := Nat.mod_lt (n - 1) (by omega)
    have h1 : n ≤ m * ((n - 1) / m) + m := by omega
    have h2 : m * ((n - 1) / m) + m = m * (Q + 1) := (Nat.mul_succ m Q).symm
    exact (h1.trans_eq h2).trans (Nat.mul_le_mul_left m hQ_le_S)
  have hk1 : 1 ≤ 256 ^ m := Nat.one_le_pow m 256 (by omega)
  have hge := signRank_patternFun_symmetric_ge (n := n) (k := 256 ^ m) hk1 D
  dsimp only at hge
  change √(((256 ^ m : ℕ) : ℝ) ^ S) / ((4 ^ (n - S) * n.choose S : ℕ) : ℝ) ≤ _ at hge
  have hnum_ge : (2 : ℝ) ^ (4 * n) ≤ √(((256 ^ m : ℕ) : ℝ) ^ S) := by
    have hsq : (((256 ^ m : ℕ) : ℝ) ^ S) = ((2 : ℝ) ^ (4 * (m * S))) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num,
        ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hS_le : S ≤ n := profileSignChanges_le n D
  have hden_pos : (0 : ℝ) < ((4 ^ (n - S) * n.choose S : ℕ) : ℝ) := by
    have hc : 0 < n.choose S := Nat.choose_pos hS_le
    have hp : 0 < 4 ^ (n - S) := Nat.pos_of_ne_zero (by positivity)
    exact_mod_cast Nat.mul_pos hp hc
  have hden_nat : 4 ^ (n - S) * n.choose S ≤ 2 ^ (3 * n) := by
    calc 4 ^ (n - S) * n.choose S
        ≤ 4 ^ n * 2 ^ n :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.sub_le n S))
            (Nat.choose_le_two_pow n S)
      _ = (2 ^ 2) ^ n * 2 ^ n := by norm_num
      _ = 2 ^ (3 * n) := by rw [← pow_mul, ← pow_add, show 2 * n + n = 3 * n by omega]
  have hden_real : ((4 ^ (n - S) * n.choose S : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * n) := by
    exact_mod_cast hden_nat
  have h2n_le : (2 : ℝ) ^ n ≤
      √(((256 ^ m : ℕ) : ℝ) ^ S) / ((4 ^ (n - S) * n.choose S : ℕ) : ℝ) := by
    rw [le_div_iff₀ hden_pos]
    calc (2 : ℝ) ^ n * ((4 ^ (n - S) * n.choose S : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n) := mul_le_mul_of_nonneg_left hden_real (by positivity)
      _ = (2 : ℝ) ^ (4 * n) := by rw [← pow_add, show n + 3 * n = 4 * n by omega]
      _ ≤ √(((256 ^ m : ℕ) : ℝ) ^ S) := hnum_ge
  have hf_eq :
      (fun z : Fin n → Bool =>
        D ⟨#(univ.filter fun i => z i = true),
          Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩) =
      modCountBool m n := rfl
  rw [hf_eq] at hge
  exact_mod_cast h2n_le.trans hge

end Cslib.Communication

end
