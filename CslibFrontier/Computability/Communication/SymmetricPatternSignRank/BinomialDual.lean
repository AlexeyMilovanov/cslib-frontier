/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-form binomial duals for symmetric pattern matrices

Defines `Cslib.Communication.profileSignChanges` and `Cslib.Communication.symBinomialDual`, and
proves strict sign agreement, degree-`< S` Fourier orthogonality
(`symBinomialDual_sign_and_orth`), and the `4 ^ (n - S) * n.choose S` worst-case dynamic-range
bound (`symBinomialDual_dynamic_range_le`).
-/

public section

namespace Cslib.Communication

open Finset Cslib Cslib.BitString
open scoped BigOperators

/-- Computable number of sign changes of a symmetric Boolean profile `D : Fin (n + 1) → Bool`. -/
@[expose] def profileSignChanges {n : ℕ} (D : Fin (n + 1) → Bool) : ℕ :=
  #(univ.filter fun j : Fin n => D j.castSucc ≠ D j.succ)


/-- Closed-form smooth orthogonalizing dual for `z ↦ D #(univ.filter fun i => z i = true)`. -/
@[expose] noncomputable def symBinomialDual {n : ℕ} (D : Fin (n + 1) → Bool)
    (z : Fin n → Bool) : ℝ :=
  let t : ℕ := #(univ.filter fun i : Fin n => z i = true)
  signVal (D (Fin.last n)) * (-1 : ℝ) ^ (n - t) *
    ∏ j ∈ univ.filter (fun j : Fin n => D j.castSucc = D j.succ),
      ((t : ℝ) - (j.val : ℝ) - 1 / 2)

/-! ### Algebraic and combinatorial helpers -/

/-- The sign-change count `profileSignChanges D` on a length-`n + 1` profile is at most `n`. -/
theorem profileSignChanges_le (n : ℕ) (D : Fin (n + 1) → Bool) :
    profileSignChanges D ≤ n :=
  (card_filter_le _ _).trans_eq (card_fin n)

/-- Partition of `Fin n` into non-transition and transition indices of a symmetric profile `D`. -/
theorem card_same_add_profileSignChanges {n : ℕ} (D : Fin (n + 1) → Bool) :
    #(univ.filter fun j : Fin n => D j.castSucc = D j.succ) + profileSignChanges D = n := by
  simpa only [profileSignChanges, card_univ, Fintype.card_fin] using
    card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun j : Fin n => D j.castSucc = D j.succ)

/-- Univariate degree-`S` threshold polynomial for a symmetric profile `D` evaluated at `t : ℕ`. -/
@[expose] noncomputable def symThresholdEval {n : ℕ} (D : Fin (n + 1) → Bool) (t : ℕ) : ℝ :=
  signVal (D (Fin.last n)) *
    ∏ j ∈ univ.filter (fun j : Fin n => D j.castSucc ≠ D j.succ),
      ((t : ℝ) - (j.val : ℝ) - 1 / 2)

/-- Strict sign agreement of `symThresholdEval D t` with `D ⟨t, ht⟩` for all `t ≤ n`. -/
theorem symThresholdEval_sign_pos {n : ℕ} (D : Fin (n + 1) → Bool) :
    ∀ {t : ℕ} (ht : t ≤ n),
      0 < signVal (D ⟨t, Nat.lt_succ_of_le ht⟩) * symThresholdEval D t := by
  let T_diff := univ.filter fun j : Fin n => D j.castSucc ≠ D j.succ
  have hstep : ∀ {d t : ℕ} (htd : t + d = n),
      0 < signVal (D ⟨t, by omega⟩) * symThresholdEval D t := by
    intro d
    induction d with
    | zero =>
      intro t htd
      have htn : t = n := by omega
      subst htn
      have hlast : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) = Fin.last t := rfl
      rw [hlast, symThresholdEval, ← mul_assoc, signVal_mul_self, one_mul]
      refine prod_pos fun j _ => ?_
      cast_linarith [j.isLt]
    | succ d ih =>
      intro t htd
      have htn : t < n := by omega
      have ih1 := ih (t := t + 1) (by omega)
      let j₀ : Fin n := ⟨t, htn⟩
      have hj_ne : ∀ j : Fin n, j ≠ j₀ →
          0 < ((t : ℝ) - (j.val : ℝ) - 1 / 2) * (((t + 1 : ℕ) : ℝ) - (j.val : ℝ) - 1 / 2) := by
        intro j hj
        have hne : j.val ≠ t := fun h => hj (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (j.val : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hlt
          have h1 : 0 < (t : ℝ) - (j.val : ℝ) - 1 / 2 := by linarith
          have h2 : 0 < ((t + 1 : ℕ) : ℝ) - (j.val : ℝ) - 1 / 2 := by
            push_cast
            linarith
          exact mul_pos h1 h2
        · have hle : (t : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
          have h1 : (t : ℝ) - (j.val : ℝ) - 1 / 2 < 0 := by linarith
          have h2 : ((t + 1 : ℕ) : ℝ) - (j.val : ℝ) - 1 / 2 < 0 := by
            push_cast
            linarith
          exact mul_pos_of_neg_of_neg h1 h2
      have hprod_pos :
          0 < (signVal (D j₀.castSucc) * symThresholdEval D t) *
            (signVal (D j₀.succ) * symThresholdEval D (t + 1)) := by
        have hsq : signVal (D (Fin.last n)) * signVal (D (Fin.last n)) = 1 := signVal_mul_self _
        have hrew :
            (signVal (D j₀.castSucc) * symThresholdEval D t) *
              (signVal (D j₀.succ) * symThresholdEval D (t + 1)) =
            (signVal (D j₀.castSucc) * signVal (D j₀.succ)) *
              ∏ j ∈ T_diff,
                (((t : ℝ) - (j.val : ℝ) - 1 / 2) *
                  (((t + 1 : ℕ) : ℝ) - (j.val : ℝ) - 1 / 2)) := by
          dsimp only [symThresholdEval, T_diff]
          rw [prod_mul_distrib]
          linear_combination
            (signVal (D j₀.castSucc) * signVal (D j₀.succ) *
              (∏ j ∈ T_diff, ((t : ℝ) - (j.val : ℝ) - 1 / 2)) *
              (∏ j ∈ T_diff, (((t + 1 : ℕ) : ℝ) - (j.val : ℝ) - 1 / 2))) * hsq
        rw [hrew]
        by_cases hD : D j₀.castSucc = D j₀.succ
        · have hj₀_notMem : j₀ ∉ T_diff := by simp [T_diff, hD]
          rw [hD, signVal_mul_self, one_mul]
          exact prod_pos fun j hj => hj_ne j (ne_of_mem_of_not_mem hj hj₀_notMem)
        · have hj₀_mem : j₀ ∈ T_diff := by simp [T_diff, hD]
          have hsign : signVal (D j₀.castSucc) * signVal (D j₀.succ) = -1 := by
            rw [signVal_mul_signVal, ite_eq_right hD]
          rw [hsign, ← mul_prod_erase T_diff _ hj₀_mem]
          have h0 :
              ((t : ℝ) - (j₀.val : ℝ) - 1 / 2) *
                (((t + 1 : ℕ) : ℝ) - (j₀.val : ℝ) - 1 / 2) = -(1 / 4) := by
            change ((t : ℝ) - (t : ℝ) - 1 / 2) * (((t + 1 : ℕ) : ℝ) - (t : ℝ) - 1 / 2) = _
            push_cast
            ring
          rw [h0]
          have herase : 0 < ∏ j ∈ T_diff.erase j₀,
              (((t : ℝ) - (j.val : ℝ) - 1 / 2) *
                (((t + 1 : ℕ) : ℝ) - (j.val : ℝ) - 1 / 2)) :=
            prod_pos fun j hj => hj_ne j (ne_of_mem_erase hj)
          linarith
      have hcast0 : (⟨t, by omega⟩ : Fin (n + 1)) = j₀.castSucc := rfl
      have hcast1 : (⟨t + 1, by omega⟩ : Fin (n + 1)) = j₀.succ := rfl
      rw [hcast0]
      rw [hcast1] at ih1
      nlinarith
  intro t ht
  exact hstep (d := n - t) (by omega)

/-- Full half-integer product `(-1) ^ (n - t) * ∏ j : Fin n, (t - j - 1 / 2)` is strictly positive
for all `t ≤ n`. -/
private theorem neg_one_pow_mul_prod_half_shift_pos {n t : ℕ} (ht : t ≤ n) :
    0 < (-1 : ℝ) ^ (n - t) * ∏ j : Fin n, ((t : ℝ) - (j.val : ℝ) - 1 / 2) := by
  have hpart := (prod_filter_mul_prod_filter_not (s := (univ : Finset (Fin n)))
    (p := fun j : Fin n => j.val < t) (fun j : Fin n => ((t : ℝ) - (j.val : ℝ) - 1 / 2))).symm
  rw [hpart]
  have hlt_pos :
      0 < ∏ j ∈ univ.filter (fun j : Fin n => j.val < t), ((t : ℝ) - (j.val : ℝ) - 1 / 2) := by
    refine prod_pos fun j hj => ?_
    cast_linarith [(mem_filter.mp hj).2]
  have hcard_ge : #(univ.filter fun j : Fin n => ¬ j.val < t) = n - t := by
    have hlt_card : #(univ.filter fun j : Fin n => j.val < t) = t := by
      refine (card_bij (fun (i : Fin t) _ => (⟨i.val, by omega⟩ : Fin n)) ?_ ?_ ?_).symm.trans
        (card_fin t)
      · exact fun i _ => mem_filter.mpr ⟨mem_univ _, i.isLt⟩
      · exact fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val (n := n)) h)
      · exact fun j hj => ⟨⟨j.val, (mem_filter.mp hj).2⟩, mem_univ _, Fin.ext rfl⟩
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun j : Fin n => j.val < t)
    rw [card_univ, Fintype.card_fin, hlt_card] at hsum
    omega
  have hge_eq :
      ∏ j ∈ univ.filter (fun j : Fin n => ¬ j.val < t), ((t : ℝ) - (j.val : ℝ) - 1 / 2) =
        (-1 : ℝ) ^ (n - t) *
          ∏ j ∈ univ.filter (fun j : Fin n => ¬ j.val < t), ((j.val : ℝ) + 1 / 2 - (t : ℝ)) := by
    have hneg :
        ∏ j ∈ univ.filter (fun j : Fin n => ¬ j.val < t), ((t : ℝ) - (j.val : ℝ) - 1 / 2) =
          ∏ j ∈ univ.filter (fun j : Fin n => ¬ j.val < t),
            ((-1 : ℝ) * ((j.val : ℝ) + 1 / 2 - (t : ℝ))) :=
      prod_congr rfl fun j _ => by ring
    rw [hneg, prod_mul_distrib, prod_const, hcard_ge]
  have hge_pos :
      0 < ∏ j ∈ univ.filter (fun j : Fin n => ¬ j.val < t), ((j.val : ℝ) + 1 / 2 - (t : ℝ)) := by
    refine prod_pos fun j hj => ?_
    have hjge : (t : ℝ) ≤ (j.val : ℝ) := by
      exact_mod_cast Nat.le_of_not_lt (mem_filter.mp hj).2
    linarith
  have hsq : (-1 : ℝ) ^ (n - t) * (-1 : ℝ) ^ (n - t) = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul (n - t)).neg_one_pow
  rw [hge_eq]
  have hcomb :
      (-1 : ℝ) ^ (n - t) *
          ((∏ j ∈ univ.filter (fun j : Fin n => j.val < t), ((t : ℝ) - (j.val : ℝ) - 1 / 2)) *
            ((-1 : ℝ) ^ (n - t) *
              ∏ j ∈ univ.filter (fun j : Fin n => ¬ j.val < t),
                ((j.val : ℝ) + 1 / 2 - (t : ℝ)))) =
        (∏ j ∈ univ.filter (fun j : Fin n => j.val < t), ((t : ℝ) - (j.val : ℝ) - 1 / 2)) *
          (∏ j ∈ univ.filter (fun j : Fin n => ¬ j.val < t), ((j.val : ℝ) + 1 / 2 - (t : ℝ))) := by
    linear_combination
      ((∏ j ∈ univ.filter (fun j : Fin n => j.val < t), ((t : ℝ) - (j.val : ℝ) - 1 / 2)) *
        (∏ j ∈ univ.filter (fun j : Fin n => ¬ j.val < t),
          ((j.val : ℝ) + 1 / 2 - (t : ℝ)))) * hsq
  rw [hcomb]
  exact mul_pos hlt_pos hge_pos

private theorem chi_univ_eq_neg_one_pow_weight {n : ℕ} (z : Fin n → Bool) :
    chi ℝ (univ : Finset (Fin n)) z = (-1 : ℝ) ^ weight z := by
  rw [chi, prod_pow_eq_pow_sum, weight_eq_sum_toNat]

/-! ### Closed-form symmetric binomial dual: sign, orthogonality, and dynamic range -/

/-- `symBinomialDual D` agrees strictly in sign with `z ↦ D (weight z)` everywhere on `{0, 1}^n`
and is orthogonal to all Fourier characters of degree strictly below `profileSignChanges D`. -/
theorem symBinomialDual_sign_and_orth {n : ℕ} (D : Fin (n + 1) → Bool) :
    (∀ z : Fin n → Bool,
      0 < signVal (D ⟨#(univ.filter fun i => z i = true),
        Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩) * symBinomialDual D z) ∧
    (∀ S : Finset (Fin n), #S < profileSignChanges D →
      fourierCoeff (symBinomialDual D) S = 0) := by
  constructor
  · intro z
    set t := #(univ.filter fun i : Fin n => z i = true)
    have ht : t ≤ n := (card_filter_le _ _).trans_eq (card_fin n)
    have hdiff := symThresholdEval_sign_pos D ht
    have hpart := (prod_filter_mul_prod_filter_not (s := (univ : Finset (Fin n)))
      (p := fun j : Fin n => D j.castSucc = D j.succ)
      (fun j : Fin n => ((t : ℝ) - (j.val : ℝ) - 1 / 2))).symm
    have hprod_dual_thr :
        symBinomialDual D z * symThresholdEval D t =
          (-1 : ℝ) ^ (n - t) * ∏ j : Fin n, ((t : ℝ) - (j.val : ℝ) - 1 / 2) := by
      have hsq : signVal (D (Fin.last n)) * signVal (D (Fin.last n)) = 1 := signVal_mul_self _
      change (signVal (D (Fin.last n)) * (-1 : ℝ) ^ (n - t) *
          ∏ j ∈ univ.filter (fun j : Fin n => D j.castSucc = D j.succ),
            ((t : ℝ) - (j.val : ℝ) - 1 / 2)) *
        (signVal (D (Fin.last n)) *
          ∏ j ∈ univ.filter (fun j : Fin n => D j.castSucc ≠ D j.succ),
            ((t : ℝ) - (j.val : ℝ) - 1 / 2)) = _
      rw [hpart]
      linear_combination
        ((-1 : ℝ) ^ (n - t) *
          (∏ j ∈ univ.filter (fun j : Fin n => D j.castSucc = D j.succ),
            ((t : ℝ) - (j.val : ℝ) - 1 / 2)) *
          (∏ j ∈ univ.filter (fun j : Fin n => D j.castSucc ≠ D j.succ),
            ((t : ℝ) - (j.val : ℝ) - 1 / 2))) * hsq
    have hfull := neg_one_pow_mul_prod_half_shift_pos ht
    have hboth :
        0 < (signVal (D ⟨t, Nat.lt_succ_of_le ht⟩) * symBinomialDual D z) *
          (signVal (D ⟨t, Nat.lt_succ_of_le ht⟩) * symThresholdEval D t) := by
      have hsq :
          signVal (D ⟨t, Nat.lt_succ_of_le ht⟩) * signVal (D ⟨t, Nat.lt_succ_of_le ht⟩) = 1 :=
        signVal_mul_self _
      have heq :
          (signVal (D ⟨t, Nat.lt_succ_of_le ht⟩) * symBinomialDual D z) *
            (signVal (D ⟨t, Nat.lt_succ_of_le ht⟩) * symThresholdEval D t) =
          symBinomialDual D z * symThresholdEval D t := by
        linear_combination (symBinomialDual D z * symThresholdEval D t) * hsq
      rw [heq, hprod_dual_thr]
      exact hfull
    nlinarith
  · intro S hS
    let T_same := univ.filter fun j : Fin n => D j.castSucc = D j.succ
    let Q : (Fin n → Bool) → ℝ := fun z =>
      ∏ j ∈ T_same, ((weight z : ℝ) - (j.val : ℝ) - 1 / 2)
    have hQ_mem : Q ∈ lowDegree ℝ (Fin n) #T_same := by
      have hfn :
          Q = ∏ j ∈ T_same, ((fun z : Fin n → Bool => (weight z : ℝ)) -
            fun _ => (j.val : ℝ) + 1 / 2) :=
        funext fun z => by
          rw [Finset.prod_apply]
          exact prod_congr rfl fun j _ => by
            dsimp only [Pi.sub_apply]
            ring
      rw [hfn]
      simpa only [mul_one] using prod_mem_lowDegree (R := ℝ) (ι := Fin n) (a := 1) T_same
        fun j _ => Submodule.sub_mem _ weight_mem_lowDegree
          (const_mem_lowDegree 1 ((j.val : ℝ) + 1 / 2))
    have hdual_eq :
        symBinomialDual D = fun z =>
          (signVal (D (Fin.last n)) * (-1 : ℝ) ^ n) * (chi ℝ (univ : Finset (Fin n)) z * Q z) := by
      funext z
      have hwt : #(univ.filter fun i : Fin n => z i = true) = weight z := rfl
      have hle : weight z ≤ n := weight_le_length z
      have hpow : (-1 : ℝ) ^ (n - weight z) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ weight z := by
        have h1 : (-1 : ℝ) ^ (n - weight z) * (-1 : ℝ) ^ weight z = (-1 : ℝ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have h2 : (-1 : ℝ) ^ weight z * (-1 : ℝ) ^ weight z = 1 := by
          rw [← pow_add, ← two_mul]
          exact (even_two_mul (weight z)).neg_one_pow
        linear_combination (-1 : ℝ) ^ weight z * h1 - (-1 : ℝ) ^ (n - weight z) * h2
      dsimp only [symBinomialDual, Q, T_same]
      rw [hwt, chi_univ_eq_neg_one_pow_weight, hpow]
      ring
    rw [hdual_eq, fourierCoeff_const_mul, fourierCoeff_chi_mul]
    have hsymm : symmDiff (univ : Finset (Fin n)) S = Sᶜ := by
      ext i
      simp [mem_symmDiff]
    rw [hsymm]
    have hcard_compl : #(Sᶜ) = n - #S := by
      rw [card_compl, Fintype.card_fin]
    have hsum_same := card_same_add_profileSignChanges D
    have hdeg_lt : #T_same < #(Sᶜ) := by
      change #(univ.filter fun j : Fin n => D j.castSucc = D j.succ) < #(Sᶜ)
      omega
    rw [fourierCoeff_eq_zero_of_mem_lowDegree hQ_mem hdeg_lt, mul_zero]

private theorem prod_add_one_ge_factorial :
    ∀ {k : ℕ} (U : Finset ℕ), #U = k → k.factorial ≤ ∏ x ∈ U, (x + 1)
  | 0, _, _ => by
    simp only [Nat.factorial_zero]
    exact Nat.one_le_of_lt (prod_pos fun _ _ => by omega)
  | k + 1, U, hU => by
    have hne : U.Nonempty := card_pos.mp (by omega)
    let M := U.max' hne
    have hM_mem : M ∈ U := max'_mem U hne
    have hsub : U ⊆ range (M + 1) := fun x hx =>
      mem_range.mpr (Nat.lt_succ_of_le (le_max' U x hx))
    have hM_ge : k + 1 ≤ M + 1 := by
      calc k + 1 = #U := hU.symm
        _ ≤ #(range (M + 1)) := card_le_card hsub
        _ = M + 1 := card_range (M + 1)
    have herase_card : #(U.erase M) = k := by
      have := card_erase_add_one hM_mem
      omega
    have ih := prod_add_one_ge_factorial (U.erase M) herase_card
    rw [← mul_prod_erase U _ hM_mem, Nat.factorial_succ]
    exact Nat.mul_le_mul hM_ge ih

private theorem prod_add_one_le_factorial_mul_choose :
    ∀ (t : ℕ) (U : Finset ℕ), (∀ x ∈ U, x < t) →
      ∏ x ∈ U, (x + 1) ≤ (#U).factorial * t.choose #U
  | 0, U, hU => by
    have hempty : U = ∅ := eq_empty_of_forall_notMem fun x hx => by
      specialize hU x hx
      omega
    subst hempty
    simp
  | t + 1, U, hU => by
    by_cases ht : t ∈ U
    · let U' := U.erase t
      have hcard : #U = #U' + 1 := (card_erase_add_one ht).symm
      have hU' : ∀ x ∈ U', x < t := fun x hx => by
        have hlt := hU x (mem_erase.mp hx).2
        have hne := (mem_erase.mp hx).1
        omega
      have ih := prod_add_one_le_factorial_mul_choose t U' hU'
      rw [← mul_prod_erase U _ ht, hcard]
      calc (t + 1) * ∏ x ∈ U', (x + 1)
          ≤ (t + 1) * ((#U').factorial * t.choose #U') := Nat.mul_le_mul_left (t + 1) ih
        _ = (#U').factorial * ((t + 1) * t.choose #U') := by ring
        _ = (#U').factorial * ((t + 1).choose (#U' + 1) * (#U' + 1)) := by
            rw [Nat.add_one_mul_choose_eq]
        _ = (#U' + 1).factorial * (t + 1).choose (#U' + 1) := by
            rw [Nat.factorial_succ]
            ring
    · have hU' : ∀ x ∈ U, x < t := fun x hx => by
        have hlt := hU x hx
        have hne : x ≠ t := fun h => ht (h ▸ hx)
        omega
      have ih := prod_add_one_le_factorial_mul_choose t U hU'
      exact ih.trans (Nat.mul_le_mul_left _ (Nat.choose_le_succ t #U))

private theorem choose_mul_choose_le_add (t₁ t₂ a b : ℕ) :
    t₁.choose a * t₂.choose b ≤ (t₁ + t₂).choose (a + b) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun ij : ℕ × ℕ => t₁.choose ij.1 * t₂.choose ij.2) (a := (a, b))
    (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr rfl)

private def oddGap (t : ℕ) (j : ℕ) : ℕ :=
  if j < t then 2 * t - 2 * j - 1 else 2 * j + 1 - 2 * t

private theorem two_mul_abs_half_shift_eq_oddGap (t j : ℕ) :
    2 * |(t : ℝ) - (j : ℝ) - 1 / 2| = (oddGap t j : ℝ) := by
  dsimp only [oddGap]
  split_ifs with hlt
  · have hpos : 0 ≤ (t : ℝ) - (j : ℝ) - 1 / 2 := by cast_linarith [hlt]
    rw [abs_of_nonneg hpos]
    have hnat : ((2 * t - 2 * j - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 2 * (j : ℝ) - 1 := by
      have h1 : 2 * j + 1 ≤ 2 * t := by omega
      have h2 : 2 * t - 2 * j - 1 + (2 * j + 1) = 2 * t := by omega
      have h3 : ((2 * t - 2 * j - 1 : ℕ) : ℝ) + ((2 * j + 1 : ℕ) : ℝ) = ((2 * t : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast at h3
      linarith
    rw [hnat]
    ring
  · have hneg : (t : ℝ) - (j : ℝ) - 1 / 2 ≤ 0 := by
      have : (t : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.le_of_not_lt hlt
      linarith
    rw [abs_of_nonpos hneg]
    have hnat : ((2 * j + 1 - 2 * t : ℕ) : ℝ) = 2 * (j : ℝ) + 1 - 2 * (t : ℝ) := by
      have h1 : 2 * t ≤ 2 * j + 1 := by omega
      have h2 : 2 * j + 1 - 2 * t + 2 * t = 2 * j + 1 := by omega
      have h3 : ((2 * j + 1 - 2 * t : ℕ) : ℝ) + ((2 * t : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast at h3
      linarith
    rw [hnat]
    ring

/-- Dynamic-range bound for `symBinomialDual D`: for any two inputs `z₁, z₂ : Fin n → Bool`,
`|symBinomialDual D z₁| ≤ 4 ^ (n - S) * n.choose S * |symBinomialDual D z₂|` where
`S = profileSignChanges D`. -/
theorem symBinomialDual_dynamic_range_le {n : ℕ} (D : Fin (n + 1) → Bool)
    (z₁ z₂ : Fin n → Bool) :
    let S := profileSignChanges D
    |symBinomialDual D z₁| ≤
      ((4 ^ (n - S) * n.choose S : ℕ) : ℝ) * |symBinomialDual D z₂| := by
  intro S
  let T_same := univ.filter fun j : Fin n => D j.castSucc = D j.succ
  let m := #T_same
  have hmS : m + S = n := card_same_add_profileSignChanges D
  have hm_eq : n - S = m := by omega
  have hS_le : S ≤ n := by omega
  have habs_prod : ∀ z : Fin n → Bool,
      (2 : ℝ) ^ m * |symBinomialDual D z| =
        ((∏ j ∈ T_same, oddGap (#(univ.filter fun i : Fin n => z i = true)) j.val : ℕ) : ℝ) := by
    intro z
    set t := #(univ.filter fun i : Fin n => z i = true)
    have h1 : |symBinomialDual D z| = ∏ j ∈ T_same, |(t : ℝ) - (j.val : ℝ) - 1 / 2| := by
      dsimp only [symBinomialDual]
      rw [abs_mul, abs_mul, abs_signVal, one_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_prod]
    rw [h1, show (2 : ℝ) ^ m = ∏ _j ∈ T_same, (2 : ℝ) by rw [prod_const], ← prod_mul_distrib,
      Nat.cast_prod]
    exact prod_congr rfl fun j _ => two_mul_abs_half_shift_eq_oddGap t j.val
  have hbounds : ∀ t : ℕ, t ≤ n →
      m.factorial ≤ 2 ^ m * ∏ j ∈ T_same, oddGap t j.val ∧
        ∏ j ∈ T_same, oddGap t j.val ≤ 2 ^ m * m.factorial * n.choose S := by
    intro t ht
    let L := T_same.filter fun j : Fin n => j.val < t
    let R := T_same.filter fun j : Fin n => ¬ j.val < t
    let a := #L
    let b := #R
    have hab : a + b = m := card_filter_add_card_filter_not _
    have hsplit : ∏ j ∈ T_same, oddGap t j.val =
        (∏ j ∈ L, oddGap t j.val) * (∏ j ∈ R, oddGap t j.val) :=
      (prod_filter_mul_prod_filter_not T_same (fun j : Fin n => j.val < t) _).symm
    let φL : Fin n → ℕ := fun j => t - 1 - j.val
    have hinjL : Set.InjOn φL ↑L := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁.val < t := (mem_filter.mp (mem_coe.mp hj₁)).2
      have h2 : j₂.val < t := (mem_filter.mp (mem_coe.mp hj₂)).2
      dsimp only [φL] at heq
      exact Fin.ext (by omega)
    let φR : Fin n → ℕ := fun j => j.val - t
    have hinjR : Set.InjOn φR ↑R := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : ¬ j₁.val < t := (mem_filter.mp (mem_coe.mp hj₁)).2
      have h2 : ¬ j₂.val < t := (mem_filter.mp (mem_coe.mp hj₂)).2
      dsimp only [φR] at heq
      exact Fin.ext (by omega)
    have hcardUL : #(L.image φL) = a := card_image_of_injOn hinjL
    have hcardUR : #(R.image φR) = b := card_image_of_injOn hinjR
    have hid := Nat.add_choose_mul_factorial_mul_factorial a b
    rw [hab] at hid
    constructor
    · have hpL_lo : a.factorial ≤ ∏ j ∈ L, oddGap t j.val := by
        calc a.factorial
            ≤ ∏ x ∈ L.image φL, (x + 1) := prod_add_one_ge_factorial (L.image φL) hcardUL
          _ = ∏ j ∈ L, (φL j + 1) := prod_image hinjL
          _ ≤ ∏ j ∈ L, oddGap t j.val := by
              gcongr with j hj
              have h1 : j.val < t := (mem_filter.mp hj).2
              simp only [oddGap, h1, ite_true, φL]
              omega
      have hpR_lo : b.factorial ≤ ∏ j ∈ R, oddGap t j.val := by
        calc b.factorial
            ≤ ∏ x ∈ R.image φR, (x + 1) := prod_add_one_ge_factorial (R.image φR) hcardUR
          _ = ∏ j ∈ R, (φR j + 1) := prod_image hinjR
          _ ≤ ∏ j ∈ R, oddGap t j.val := by
              gcongr with j hj
              have h1 : ¬ j.val < t := (mem_filter.mp hj).2
              simp only [oddGap, h1, ite_false, φR]
              omega
      calc m.factorial
          = m.choose b * (a.factorial * b.factorial) := by linarith
        _ ≤ 2 ^ m * (a.factorial * b.factorial) :=
            Nat.mul_le_mul_right _ (Nat.choose_le_two_pow m b)
        _ ≤ 2 ^ m * ((∏ j ∈ L, oddGap t j.val) * (∏ j ∈ R, oddGap t j.val)) :=
            Nat.mul_le_mul_left (2 ^ m) (Nat.mul_le_mul hpL_lo hpR_lo)
        _ = 2 ^ m * ∏ j ∈ T_same, oddGap t j.val := by rw [← hsplit]
    · have hUL_lt : ∀ x ∈ L.image φL, x < t := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        have h1 : j.val < t := (mem_filter.mp hj).2
        dsimp only [φL]
        omega
      have hpL_hi : ∏ j ∈ L, oddGap t j.val ≤ 2 ^ a * (a.factorial * t.choose a) := by
        calc ∏ j ∈ L, oddGap t j.val
            ≤ ∏ j ∈ L, (2 * (φL j + 1)) := by
              gcongr with j hj
              have h1 : j.val < t := (mem_filter.mp hj).2
              simp only [oddGap, h1, ite_true, φL]
              omega
          _ = 2 ^ a * ∏ j ∈ L, (φL j + 1) := by rw [prod_mul_distrib, prod_const]
          _ = 2 ^ a * ∏ x ∈ L.image φL, (x + 1) := by rw [prod_image hinjL]
          _ ≤ 2 ^ a * (a.factorial * t.choose a) := by
              have h := prod_add_one_le_factorial_mul_choose t (L.image φL) hUL_lt
              rw [hcardUL] at h
              exact Nat.mul_le_mul_left (2 ^ a) h
      have hUR_lt : ∀ x ∈ R.image φR, x < n - t := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        have h1 : ¬ j.val < t := (mem_filter.mp hj).2
        have h2 := j.isLt
        dsimp only [φR]
        omega
      have hpR_hi : ∏ j ∈ R, oddGap t j.val ≤ 2 ^ b * (b.factorial * (n - t).choose b) := by
        calc ∏ j ∈ R, oddGap t j.val
            ≤ ∏ j ∈ R, (2 * (φR j + 1)) := by
              gcongr with j hj
              have h1 : ¬ j.val < t := (mem_filter.mp hj).2
              simp only [oddGap, h1, ite_false, φR]
              omega
          _ = 2 ^ b * ∏ j ∈ R, (φR j + 1) := by rw [prod_mul_distrib, prod_const]
          _ = 2 ^ b * ∏ x ∈ R.image φR, (x + 1) := by rw [prod_image hinjR]
          _ ≤ 2 ^ b * (b.factorial * (n - t).choose b) := by
              have h := prod_add_one_le_factorial_mul_choose (n - t) (R.image φR) hUR_lt
              rw [hcardUR] at h
              exact Nat.mul_le_mul_left (2 ^ b) h
      have hfac_le : a.factorial * b.factorial ≤ m.factorial := by
        have hpos : 1 ≤ m.choose b := by
          rw [← hab]
          exact Nat.choose_pos (by omega)
        calc a.factorial * b.factorial
            = 1 * a.factorial * b.factorial := by ring
          _ ≤ m.choose b * a.factorial * b.factorial :=
              Nat.mul_le_mul_right b.factorial (Nat.mul_le_mul_right a.factorial hpos)
          _ = m.factorial := hid
      have hvand : t.choose a * (n - t).choose b ≤ n.choose S := by
        calc t.choose a * (n - t).choose b
            ≤ (t + (n - t)).choose (a + b) := choose_mul_choose_le_add t (n - t) a b
          _ = n.choose m := by rw [Nat.add_sub_of_le ht, hab]
          _ = n.choose (n - S) := by rw [hm_eq]
          _ = n.choose S := Nat.choose_symm hS_le
      rw [hsplit]
      calc (∏ j ∈ L, oddGap t j.val) * (∏ j ∈ R, oddGap t j.val)
          ≤ (2 ^ a * (a.factorial * t.choose a)) * (2 ^ b * (b.factorial * (n - t).choose b)) :=
            Nat.mul_le_mul hpL_hi hpR_hi
        _ = 2 ^ (a + b) * (a.factorial * b.factorial) * (t.choose a * (n - t).choose b) := by
            rw [pow_add]
            ring
        _ ≤ 2 ^ m * m.factorial * n.choose S := by
            rw [hab]
            exact Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ m) hfac_le) hvand
  set t₁ := #(univ.filter fun i : Fin n => z₁ i = true)
  set t₂ := #(univ.filter fun i : Fin n => z₂ i = true)
  have ht₁ : t₁ ≤ n := (card_filter_le _ _).trans_eq (card_fin n)
  have ht₂ : t₂ ≤ n := (card_filter_le _ _).trans_eq (card_fin n)
  have hcomb_nat :
      ∏ j ∈ T_same, oddGap t₁ j.val ≤
        (4 ^ (n - S) * n.choose S) * ∏ j ∈ T_same, oddGap t₂ j.val := by
    calc ∏ j ∈ T_same, oddGap t₁ j.val
        ≤ 2 ^ m * m.factorial * n.choose S := (hbounds t₁ ht₁).2
      _ ≤ 2 ^ m * (2 ^ m * ∏ j ∈ T_same, oddGap t₂ j.val) * n.choose S :=
          Nat.mul_le_mul_right (n.choose S)
            (Nat.mul_le_mul_left (2 ^ m) (hbounds t₂ ht₂).1)
      _ = ((2 ^ m * 2 ^ m) * n.choose S) * ∏ j ∈ T_same, oddGap t₂ j.val := by ring
      _ = (4 ^ (n - S) * n.choose S) * ∏ j ∈ T_same, oddGap t₂ j.val := by
          rw [hm_eq, ← mul_pow]
          norm_num
  have hcomb_real :
      ((∏ j ∈ T_same, oddGap t₁ j.val : ℕ) : ℝ) ≤
        ((4 ^ (n - S) * n.choose S : ℕ) : ℝ) * ((∏ j ∈ T_same, oddGap t₂ j.val : ℕ) : ℝ) := by
    exact_mod_cast hcomb_nat
  rw [← habs_prod z₁, ← habs_prod z₂] at hcomb_real
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine le_of_mul_le_mul_left ?_ hpow_pos
  linarith

end Cslib.Communication

end
