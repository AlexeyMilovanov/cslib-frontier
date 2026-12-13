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
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric pattern-matrix sign-rank, `MOD_m`, Gordan PTF duality, and two-sided corrupted Forster

This module develops closed-form smooth duals and
sign-rank bounds for symmetric pattern matrices after [Sherstov][Sherstov2011PatternMatrix] and
[Forster][Forster2002], together with Gordan–Hahn–Banach polynomial threshold duality and
rectangular two-sided sparse-corruption Forster rigidity:

1. **Closed-form smooth binomial dual (`symBinomialDual`):** For any symmetric Boolean profile
   `D : Fin (n + 1) → Bool` with `S = profileSignChanges D` sign transitions, `symBinomialDual D`
   agrees strictly in sign with `z ↦ D (weight z)` everywhere on `{0, 1}^n`, vanishes on all
   Fourier characters of degree `< S` (`symBinomialDual_sign_and_orth`), and has worst-case
   pointwise dynamic range at most `4 ^ (n - S) * n.choose S` (`symBinomialDual_dynamic_range_le`).
2. **Symmetric pattern sign-rank bounds and span localization:** Combining `symBinomialDual` with
   smooth-dual pattern-matrix lifting (`signRank_patternFun_ge_of_smooth_dual`) proves
   `√(k ^ S) / (4 ^ (n - S) * n.choose S) ≤ signRank (patternFun n k f)`
   (`signRank_patternFun_symmetric_ge`), refines the denominator to `4 ^ (L - S) * L.choose S`
   whenever all sign changes lie in `[a, a + L)` (`signRank_patternFun_symmetric_span_ge`), and
   proves the degree-`S` multilinear sign-representation upper bound
   `signRank (patternFun n k f) ≤ ∑ j ∈ range (S + 1), (n * k).choose j`
   (`signRank_patternFun_symmetric_le`). Specializing span localization to `L = S = 2` gives the
   constant-`1` lower bound `k ≤ signRank` for `Exactly-t` (`signRank_patternFun_exactlyT_ge`), and
   specializing to modular Hamming-weight predicates `modCountBool m n` gives exponential sign-rank
   lower bounds for `MOD_3` at block length `k = 64`
   (`two_pow_le_signRank_patternFun_modCountThree`) and for all moduli `m ≥ 3` (including composite
   moduli such as `m = 6`) at `k = 256 ^ m` (`two_pow_le_signRank_patternFun_modCount`).
3. **Gordan–Hahn–Banach PTF duality (`not_isPTFOn_iff_exists_nonneg_orthogonal_dual`):** Exact
   equivalence between `¬ IsPTFOn T f` [O'Donnell, Definition 5.4][ODonnell2014] and existence of
   an `ℓ¹`-normalized dual `ψ` agreeing weakly in sign with `f` (`0 ≤ signVal (f z) * ψ z`) and
   orthogonal to every `S ∈ T`.
4. **Rectangular two-sided `(tr, tc)`-sparse corrupted Forster rigidity:** Built on
   `Cslib.Communication.mul_sqrt_card_mul_card_le_mul_signRank` (`Forster.lean`), handles
   arbitrary rectangular real witness matrices `W : Matrix α β ℝ` with off-`Bad` margin `≥ 1`,
   on-`Bad` magnitude `≤ ρ`, and two-sided `(tr, tc)` degree bounds
   (`signRank_ge_of_twoSided_corrupted_witness`), and instantiates it on smooth-dual pattern
   matrices (`signRank_patternFun_twoSided_corrupted_ge`).

## Main definitions

* `Cslib.Communication.profileSignChanges`: computable count of sign transitions of
  `D : Fin (n + 1) → Bool`.
* `Cslib.Communication.modCountBool`: computable modular Hamming-weight predicate `MOD_m`.
* `Cslib.Communication.symBinomialDual`: closed-form smooth orthogonalizing dual for symmetric
  Boolean functions on `Fin n → Bool`.

## Main results

* `Cslib.Communication.symBinomialDual_sign_and_orth`,
  `Cslib.Communication.symBinomialDual_dynamic_range_le`: strict sign agreement, degree-`< S`
  Fourier orthogonality, and `4 ^ (n - S) * n.choose S` dynamic-range bound for `symBinomialDual`.
* `Cslib.Communication.signRank_patternFun_symmetric_ge`,
  `Cslib.Communication.signRank_patternFun_symmetric_span_ge`,
  `Cslib.Communication.signRank_patternFun_symmetric_le`: symmetric pattern-matrix sign-rank lower,
  span-localized lower, and polynomial-threshold upper bounds.
* `Cslib.Communication.signRank_patternFun_exactlyT_ge`,
  `Cslib.Communication.two_pow_le_signRank_patternFun_modCountThree`,
  `Cslib.Communication.two_pow_le_signRank_patternFun_modCount`: zero-loss `Exactly-t` and
  exponential `MOD_3` / all-modulus `MOD_m` (`m ≥ 3`) pattern sign-rank lower bounds.
* `Cslib.Communication.not_isPTFOn_iff_exists_nonneg_orthogonal_dual`: Gordan–Hahn–Banach PTF
  duality over an arbitrary spectrum `T`.
* `Cslib.Communication.signRank_ge_of_twoSided_corrupted_witness`,
  `Cslib.Communication.signRank_patternFun_twoSided_corrupted_ge`: rectangular two-sided
  `(tr, tc)`-sparse corrupted Forster theorem and pattern-matrix instantiation.

## References

* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]
-/

public section

namespace Cslib.Communication

open Finset Matrix Cslib Cslib.BitString
open scoped BigOperators Matrix.Norms.L2Operator

/-- Computable number of sign changes of a symmetric Boolean profile `D : Fin (n + 1) → Bool`. -/
@[expose] def profileSignChanges {n : ℕ} (D : Fin (n + 1) → Bool) : ℕ :=
  #(univ.filter fun j : Fin n => D j.castSucc ≠ D j.succ)

/-- Computable modular Hamming-weight predicate `MOD_m` (`true` iff the Hamming weight is divisible
by `m`, i.e. `!Cslib.Circuits.Boolean.modGate m n z`; defined directly here for the
exact-divisibility convention without importing the `AC⁰[q]` circuit hierarchy of
`ModGates.lean`). -/
@[expose] def modCountBool (m n : ℕ) (z : Fin n → Bool) : Bool :=
  decide (#(univ.filter fun i : Fin n => z i = true) % m = 0)

/-- Closed-form smooth orthogonalizing dual for `z ↦ D #(univ.filter fun i => z i = true)`. -/
@[expose] noncomputable def symBinomialDual {n : ℕ} (D : Fin (n + 1) → Bool)
    (z : Fin n → Bool) : ℝ :=
  let t : ℕ := #(univ.filter fun i : Fin n => z i = true)
  signVal (D (Fin.last n)) * (-1 : ℝ) ^ (n - t) *
    ∏ j ∈ univ.filter (fun j : Fin n => D j.castSucc = D j.succ),
      ((t : ℝ) - (j.val : ℝ) - 1 / 2)

/-! ### Private algebraic and combinatorial helpers -/

private theorem profileSignChanges_le (n : ℕ) (D : Fin (n + 1) → Bool) :
    profileSignChanges D ≤ n :=
  (card_filter_le _ _).trans_eq (card_fin n)

private theorem card_same_add_profileSignChanges {n : ℕ} (D : Fin (n + 1) → Bool) :
    #(univ.filter fun j : Fin n => D j.castSucc = D j.succ) + profileSignChanges D = n := by
  simpa only [profileSignChanges, card_univ, Fintype.card_fin] using
    card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun j : Fin n => D j.castSucc = D j.succ)

/-- Univariate degree-`S` threshold polynomial for a symmetric profile `D` evaluated at `t : ℕ`. -/
private noncomputable def symThresholdEval {n : ℕ} (D : Fin (n + 1) → Bool) (t : ℕ) : ℝ :=
  signVal (D (Fin.last n)) *
    ∏ j ∈ univ.filter (fun j : Fin n => D j.castSucc ≠ D j.succ),
      ((t : ℝ) - (j.val : ℝ) - 1 / 2)

/-- Strict sign agreement of `symThresholdEval D t` with `D ⟨t, ht⟩` for all `t ≤ n`. -/
private theorem symThresholdEval_sign_pos {n : ℕ} (D : Fin (n + 1) → Bool) :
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
      have hj : (j.val : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast j.isLt
      linarith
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
          have h2 : 0 < ((t + 1 : ℕ) : ℝ) - (j.val : ℝ) - 1 / 2 := by push_cast; linarith
          exact mul_pos h1 h2
        · have hle : (t : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
          have h1 : (t : ℝ) - (j.val : ℝ) - 1 / 2 < 0 := by linarith
          have h2 : ((t + 1 : ℕ) : ℝ) - (j.val : ℝ) - 1 / 2 < 0 := by push_cast; linarith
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
    have hjlt : (j.val : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (mem_filter.mp hj).2
    linarith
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
          exact prod_congr rfl fun j _ => by dsimp only [Pi.sub_apply]; ring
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
    have hempty : U = ∅ := eq_empty_of_forall_notMem fun x hx => by specialize hU x hx; omega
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
            rw [Nat.factorial_succ]; ring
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
  · have hpos : 0 ≤ (t : ℝ) - (j : ℝ) - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hlt
      linarith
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
        have hpos : 1 ≤ m.choose b := by rw [← hab]; exact Nat.choose_pos (by omega)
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
            rw [pow_add]; ring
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

/-! ### Symmetric pattern sign-rank bounds, span localization, `Exactly-t`, and `MOD_m` -/

/-- Smooth-dual pattern-matrix sign-rank lower bound for any symmetric Boolean profile `D`. -/
theorem signRank_patternFun_symmetric_ge {n k : ℕ} (hk : 1 ≤ k) (D : Fin (n + 1) → Bool) :
    let S := profileSignChanges D
    let f : (Fin n → Bool) → Bool := fun z =>
      D ⟨#(univ.filter fun i => z i = true),
        Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩
    √((k : ℝ) ^ S) / ((4 ^ (n - S) * n.choose S : ℕ) : ℝ) ≤
      (signRank (patternFun n k f) : ℝ) := by
  intro S f
  obtain ⟨hsign, horth⟩ := symBinomialDual_sign_and_orth D
  set C : ℝ := ((4 ^ (n - S) * n.choose S : ℕ) : ℝ)
  have hS_le : S ≤ n := profileSignChanges_le n D
  have hC_pos : 0 < C := by
    have hc : 0 < n.choose S := Nat.choose_pos hS_le
    have hp : 0 < 4 ^ (n - S) := Nat.pos_of_ne_zero (by positivity)
    dsimp only [C]
    exact_mod_cast Nat.mul_pos hp hc
  let φ := symBinomialDual D
  have hφ_abs_pos : ∀ z : Fin n → Bool, 0 < |φ z| := fun z => by
    have h := hsign z
    have hne : φ z ≠ 0 := fun h0 => by
      change 0 < signVal (f z) * φ z at h
      rw [h0, mul_zero] at h
      exact lt_irrefl 0 h
    exact abs_pos.mpr hne
  set Z : ℝ := ∑ z : Fin n → Bool, |φ z|
  have hZ_pos : 0 < Z :=
    sum_pos' (fun z _ => abs_nonneg _) ⟨0, mem_univ 0, hφ_abs_pos 0⟩
  let ψ : (Fin n → Bool) → ℝ := fun z => φ z / Z
  have hψ_orth : ∀ T : Finset (Fin n), #T < S → fourierCoeff ψ T = 0 := by
    intro T hT
    have hfn : ψ = fun z => Z⁻¹ * φ z := funext fun z => div_eq_inv_mul (φ z) Z
    rw [hfn, fourierCoeff_const_mul, horth T hT, mul_zero]
  have hψ_l1 : ∑ z : Fin n → Bool, |ψ z| = 1 := by
    have hsum : ∑ z : Fin n → Bool, |ψ z| = Z / Z := by
      dsimp only [Z]
      rw [sum_div]
      exact sum_congr rfl fun z _ => by rw [abs_div, abs_of_pos hZ_pos]
    rw [hsum, div_self hZ_pos.ne']
  have hψ_margin : ∀ z : Fin n → Bool, (1 / C) / (2 : ℝ) ^ n ≤ signVal (f z) * ψ z := by
    intro z
    have hs_eq : signVal (f z) * ψ z = |φ z| / Z := by
      dsimp only [ψ]
      rw [mul_div_assoc', signVal_mul_eq_abs (fun w => (hsign w).le) z]
    rw [hs_eq, div_le_div_iff₀ (by positivity) hZ_pos]
    have hZ_le : Z ≤ (2 : ℝ) ^ n * (C * |φ z|) := by
      calc Z = ∑ w : Fin n → Bool, |φ w| := rfl
        _ ≤ ∑ _w : Fin n → Bool, C * |φ z| :=
            sum_le_sum fun w _ => symBinomialDual_dynamic_range_le D w z
        _ = (2 : ℝ) ^ n * (C * |φ z|) := by
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h1C : 1 / C * Z ≤ 1 / C * ((2 : ℝ) ^ n * (C * |φ z|)) :=
      mul_le_mul_of_nonneg_left hZ_le (by positivity)
    have hrhs : 1 / C * ((2 : ℝ) ^ n * (C * |φ z|)) = |φ z| * (2 : ℝ) ^ n := by
      field_simp [hC_pos.ne']
    linarith
  have hlift := signRank_patternFun_ge_of_smooth_dual hk f ψ hψ_orth hψ_l1 hψ_margin
  calc √((k : ℝ) ^ S) / C = (1 / C) * √((k : ℝ) ^ S) := by ring
    _ ≤ (signRank (patternFun n k f) : ℝ) := hlift

/-- Submatrix restriction shifting Hamming weight by `a` on `L` active blocks (`a + L ≤ n`). -/
private theorem signRank_patternFun_weightShift_le {n k a L : ℕ} (hk : 1 ≤ k) (haL : a + L ≤ n)
    (g : ℕ → Bool) :
    signRank (patternFun L k fun z : Fin L → Bool =>
      g (a + #(univ.filter fun i : Fin L => z i = true))) ≤
    signRank (patternFun n k fun z : Fin n → Bool =>
      g #(univ.filter fun i : Fin n => z i = true)) := by
  let αMap : (Fin L → Fin k → Bool) → (Fin n → Fin k → Bool) := fun x' i =>
    if h : i.val < L then x' ⟨i.val, h⟩ else fun _ => false
  let βMap : ((Fin L → Fin k) × (Fin L → Bool)) → ((Fin n → Fin k) × (Fin n → Bool)) :=
    fun y' =>
      (fun i => if h : i.val < L then y'.fst ⟨i.val, h⟩ else ⟨0, hk⟩,
       fun i => if h : i.val < L then y'.snd ⟨i.val, h⟩ else decide (i.val < L + a))
  have hproj : ∀ (x' : Fin L → Fin k → Bool) (y' : (Fin L → Fin k) × (Fin L → Bool)),
      #(univ.filter fun i : Fin n => patternProj (αMap x') (βMap y') i = true) =
        a + #(univ.filter fun i : Fin L => patternProj x' y' i = true) := by
    intro x' y'
    let F : ℕ → ℕ := fun m =>
      if h : m < L then (patternProj x' y' ⟨m, h⟩).toNat else if m < L + a then 1 else 0
    have hval : ∀ i : Fin n, (patternProj (αMap x') (βMap y') i).toNat = F i.val := by
      intro i
      dsimp only [patternProj, αMap, βMap, F]
      by_cases h : i.val < L
      · simp [h]
      · by_cases ha : i.val < L + a <;> simp [h, ha]
    have hw_n :
        #(univ.filter fun i : Fin n => patternProj (αMap x') (βMap y') i = true) =
          ∑ m ∈ range n, F m := by
      calc #(univ.filter fun i : Fin n => patternProj (αMap x') (βMap y') i = true)
          = ∑ i : Fin n, (patternProj (αMap x') (βMap y') i).toNat :=
            weight_eq_sum_toNat (patternProj (αMap x') (βMap y'))
        _ = ∑ i : Fin n, F i.val := sum_congr rfl fun i _ => hval i
        _ = ∑ m ∈ range n, F m := Fin.sum_univ_eq_sum_range F n
    have hw_L :
        #(univ.filter fun i : Fin L => patternProj x' y' i = true) = ∑ m ∈ range L, F m := by
      calc #(univ.filter fun i : Fin L => patternProj x' y' i = true)
          = ∑ i : Fin L, (patternProj x' y' i).toNat := weight_eq_sum_toNat (patternProj x' y')
        _ = ∑ i : Fin L, F i.val := sum_congr rfl fun i _ => by simp [F, i.isLt]
        _ = ∑ m ∈ range L, F m := Fin.sum_univ_eq_sum_range F L
    have hn_split : n = (L + a) + (n - (L + a)) := by omega
    rw [hw_n, hw_L, hn_split, sum_range_add, sum_range_add]
    have hmid : ∑ x ∈ range a, F (L + x) = a := by
      have heq : ∑ x ∈ range a, F (L + x) = ∑ _x ∈ range a, 1 :=
        sum_congr rfl fun x hx => by
          have hlt : x < a := mem_range.mp hx
          have hnot : ¬ L + x < L := by omega
          have hLa : L + x < L + a := by omega
          simp [F, hnot, hLa]
      rw [heq, sum_const, card_range, smul_eq_mul, mul_one]
    have htail : ∑ x ∈ range (n - (L + a)), F (L + a + x) = 0 :=
      sum_eq_zero fun x _ => by
        have hnot1 : ¬ L + a + x < L := by omega
        have hnot2 : ¬ L + a + x < L + a := by omega
        simp [F, hnot1, hnot2]
    rw [hmid, htail]
    omega
  have hfun :
      (patternFun L k fun z : Fin L → Bool =>
        g (a + #(univ.filter fun i : Fin L => z i = true))) =
      fun x' y' =>
        (patternFun n k fun z : Fin n → Bool =>
          g #(univ.filter fun i : Fin n => z i = true)) (αMap x') (βMap y') := by
    ext x' y'
    dsimp only [patternFun]
    rw [hproj x' y']
  rw [hfun]
  exact signRank_comap_le _ αMap βMap

/-- Span-localized symmetric pattern-matrix sign-rank lower bound: when every sign transition of `D`
lies in `[a, a + L)` (`a + L ≤ n`), `n` in the dynamic-range denominator improves to `L`. -/
theorem signRank_patternFun_symmetric_span_ge {n k a L : ℕ} (hk : 1 ≤ k) (haL : a + L ≤ n)
    (D : Fin (n + 1) → Bool)
    (hspan : ∀ j : Fin n, D j.castSucc ≠ D j.succ → a ≤ j.val ∧ j.val < a + L) :
    let S := profileSignChanges D
    let f : (Fin n → Bool) → Bool := fun z =>
      D ⟨#(univ.filter fun i => z i = true),
        Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩
    √((k : ℝ) ^ S) / ((4 ^ (L - S) * L.choose S : ℕ) : ℝ) ≤
      (signRank (patternFun n k f) : ℝ) := by
  intro S f
  let D' : Fin (L + 1) → Bool := fun m => D ⟨a + m.val, by omega⟩
  have hS_eq : profileSignChanges D' = S := by
    dsimp only [profileSignChanges, S]
    refine card_bij (fun j' _ => (⟨a + j'.val, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro j' hj'
      have hne := (mem_filter.mp hj').2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro heq
      apply hne
      dsimp only [D']
      have hc1 : (⟨a + j'.castSucc.val, by omega⟩ : Fin (n + 1)) =
          (⟨a + j'.val, by omega⟩ : Fin n).castSucc := rfl
      have hc2 : (⟨a + j'.succ.val, by omega⟩ : Fin (n + 1)) =
          (⟨a + j'.val, by omega⟩ : Fin n).succ := Fin.ext (by
        change a + (j'.val + 1) = a + j'.val + 1; omega)
      rw [hc1, hc2, heq]
    · intro j₁ _ j₂ _ heq
      have hv : a + j₁.val = a + j₂.val := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j hj
      have hne := (mem_filter.mp hj).2
      obtain ⟨hge, hlt⟩ := hspan j hne
      let j' : Fin L := ⟨j.val - a, by omega⟩
      refine ⟨j', mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext (by dsimp only [j']; omega)⟩
      intro heq
      apply hne
      dsimp only [D'] at heq
      have hc1 : (⟨a + j'.castSucc.val, by omega⟩ : Fin (n + 1)) = j.castSucc :=
        Fin.ext (by change a + (j.val - a) = j.val; omega)
      have hc2 : (⟨a + j'.succ.val, by omega⟩ : Fin (n + 1)) = j.succ :=
        Fin.ext (by change a + (j.val - a + 1) = j.val + 1; omega)
      rw [← hc1, ← hc2]
      exact heq
  let g : ℕ → Bool := fun w => if hw : w ≤ n then D ⟨w, Nat.lt_succ_of_le hw⟩ else false
  have hf_eq : f = fun z : Fin n → Bool => g #(univ.filter fun i => z i = true) := by
    funext z
    have hw : #(univ.filter fun i : Fin n => z i = true) ≤ n :=
      (card_filter_le _ _).trans_eq (card_fin n)
    simp [f, g, hw]
  let f' : (Fin L → Bool) → Bool := fun z =>
    D' ⟨#(univ.filter fun i => z i = true),
      Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin L))⟩
  have hf'_eq : f' = fun z : Fin L → Bool => g (a + #(univ.filter fun i => z i = true)) := by
    funext z
    have hwL : #(univ.filter fun i : Fin L => z i = true) ≤ L :=
      (card_filter_le _ _).trans_eq (card_fin L)
    have hwn : a + #(univ.filter fun i : Fin L => z i = true) ≤ n := by omega
    simp [f', D', g, hwn]
  have hsub : signRank (patternFun L k f') ≤ signRank (patternFun n k f) := by
    rw [hf'_eq, hf_eq]
    exact signRank_patternFun_weightShift_le hk haL g
  have hbase := signRank_patternFun_symmetric_ge (k := k) hk D'
  dsimp only at hbase
  rw [hS_eq] at hbase
  exact hbase.trans (by exact_mod_cast hsub)

/-- Polynomial-threshold sign-rank upper bound for symmetric pattern functions via degree-`S`
multilinear monomials on `Fin n × Fin k`. -/
theorem signRank_patternFun_symmetric_le {n k : ℕ} (D : Fin (n + 1) → Bool) :
    let S := profileSignChanges D
    let f : (Fin n → Bool) → Bool := fun z =>
      D ⟨#(univ.filter fun i => z i = true),
        Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩
    signRank (patternFun n k f) ≤ ∑ j ∈ range (S + 1), (n * k).choose j := by
  classical
  intro S f
  let T_diff := univ.filter fun j : Fin n => D j.castSucc ≠ D j.succ
  have hT_card : #T_diff = S := rfl
  let ℐ : Finset (Finset (Fin n × Fin k)) := univ.filter fun M => #M ≤ S
  have hℐ_card : #ℐ = ∑ j ∈ range (S + 1), (n * k).choose j := by
    rw [card_eq_sum_card_fiberwise (t := range (S + 1)) fun M hM =>
      mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp (mem_coe.mp hM)).2))]
    refine sum_congr rfl fun j hj => ?_
    have hjS : j ≤ S := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpow : #(univ.powersetCard j : Finset (Finset (Fin n × Fin k))) = (n * k).choose j := by
      rw [card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [← hpow]
    refine congrArg card (ext fun M => ?_)
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨And.right, fun h => ⟨h ▸ hjS, h⟩⟩
  have hcol_mem : ∀ y : (Fin n → Fin k) × (Fin n → Bool),
      (fun u : Fin n × Fin k → Bool =>
        symThresholdEval D #(univ.filter fun i : Fin n =>
          patternProj (Function.curry u) y i = true)) ∈
        lowDegree ℝ (Fin n × Fin k) S := by
    intro y
    have hw_deg :
        (fun u : Fin n × Fin k → Bool =>
          ((#(univ.filter fun i : Fin n => patternProj (Function.curry u) y i = true) : ℕ) : ℝ)) ∈
          lowDegree ℝ (Fin n × Fin k) 1 := by
      have hfn :
          (fun u : Fin n × Fin k → Bool =>
            ((#(univ.filter fun i : Fin n => patternProj (Function.curry u) y i = true) : ℕ) : ℝ)) =
          ∑ i : Fin n, fun u : Fin n × Fin k → Bool =>
            bitVal ℝ (xor (u (i, y.fst i)) (y.snd i)) := by
        funext u
        have hw : #(univ.filter fun i : Fin n => patternProj (Function.curry u) y i = true) =
            weight (patternProj (Function.curry u) y) := rfl
        rw [hw, weight_eq_sum_toNat, Nat.cast_sum, Finset.sum_apply]
        refine sum_congr rfl fun i _ => ?_
        dsimp only [patternProj, Function.curry]
        cases u (i, y.fst i) <;> cases y.snd i <;> simp [bitVal]
      rw [hfn]
      refine sum_mem_lowDegree _ fun i _ => ?_
      cases hy : y.snd i
      · have h0 : (fun u : Fin n × Fin k → Bool => bitVal ℝ (xor (u (i, y.fst i)) false)) =
            fun u => bitVal ℝ (u (i, y.fst i)) := funext fun u => by simp
        rw [h0]
        exact bitVal_mem_lowDegree (i, y.fst i)
      · have h1 : (fun u : Fin n × Fin k → Bool => bitVal ℝ (xor (u (i, y.fst i)) true)) =
            1 - fun u => bitVal ℝ (u (i, y.fst i)) := funext fun u => by
          rw [Bool.xor_true, bitVal_not, Pi.sub_apply, Pi.one_apply]
        rw [h1]
        exact one_sub_mem_lowDegree (bitVal_mem_lowDegree (i, y.fst i))
    have hprod_mem :
        (fun u : Fin n × Fin k → Bool =>
          ∏ j ∈ T_diff,
            (((#(univ.filter fun i : Fin n =>
              patternProj (Function.curry u) y i = true) : ℕ) : ℝ) - (j.val : ℝ) - 1 / 2)) ∈
          lowDegree ℝ (Fin n × Fin k) S := by
      have hfn :
          (fun u : Fin n × Fin k → Bool =>
            ∏ j ∈ T_diff,
              (((#(univ.filter fun i : Fin n =>
                patternProj (Function.curry u) y i = true) : ℕ) : ℝ) - (j.val : ℝ) - 1 / 2)) =
          ∏ j ∈ T_diff, ((fun u : Fin n × Fin k → Bool =>
            ((#(univ.filter fun i : Fin n =>
              patternProj (Function.curry u) y i = true) : ℕ) : ℝ)) -
            fun _ => (j.val : ℝ) + 1 / 2) :=
        funext fun u => by
          rw [Finset.prod_apply]
          exact prod_congr rfl fun j _ => by dsimp only [Pi.sub_apply]; ring
      rw [hfn, ← hT_card]
      simpa only [mul_one] using
        prod_mem_lowDegree (R := ℝ) (ι := Fin n × Fin k) (a := 1) T_diff fun j _ =>
          Submodule.sub_mem _ hw_deg (const_mem_lowDegree 1 ((j.val : ℝ) + 1 / 2))
    have hsmul :
        (fun u : Fin n × Fin k → Bool =>
          symThresholdEval D #(univ.filter fun i : Fin n =>
            patternProj (Function.curry u) y i = true)) =
        signVal (D (Fin.last n)) • fun u : Fin n × Fin k → Bool =>
          ∏ j ∈ T_diff,
            (((#(univ.filter fun i : Fin n =>
              patternProj (Function.curry u) y i = true) : ℕ) : ℝ) - (j.val : ℝ) - 1 / 2) :=
      funext fun _ => rfl
    rw [hsmul]
    exact Submodule.smul_mem _ _ hprod_mem
  have hspan_eq :
      lowDegree ℝ (Fin n × Fin k) S =
        Submodule.span ℝ (Set.range fun M : ↥ℐ => monomial ℝ M.val) := by
    rw [lowDegree]
    refine congrArg (Submodule.span ℝ) (Set.ext fun g => ?_)
    dsimp only [ℐ]
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, mem_filter,
      mem_univ, true_and, exists_prop]
  have hex_coeff : ∀ y : (Fin n → Fin k) × (Fin n → Bool),
      ∃ c : ↥ℐ → ℝ, ∀ x : Fin n → Fin k → Bool,
        ∑ M : ↥ℐ, monomial ℝ M.val (Function.uncurry x) * c M =
          symThresholdEval D #(univ.filter fun i : Fin n => patternProj x y i = true) := by
    intro y
    have hmem := hcol_mem y
    rw [hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, fun x => ?_⟩
    have hx := congrFun hc (Function.uncurry x)
    rw [Finset.sum_apply] at hx
    simp only [Pi.smul_apply, smul_eq_mul, Function.curry_uncurry] at hx
    exact (sum_congr rfl fun M _ => mul_comm _ _).trans hx
  choose coeff hcoeff using hex_coeff
  let U : Matrix (Fin n → Fin k → Bool) ↥ℐ ℝ :=
    Matrix.of fun x M => monomial ℝ M.val (Function.uncurry x)
  let V : Matrix ↥ℐ ((Fin n → Fin k) × (Fin n → Bool)) ℝ :=
    Matrix.of fun M y => coeff y M
  have hrep : SignRepresents (U * V) (patternFun n k f) := by
    intro x y
    rw [signMatrix_apply_eq_signVal]
    have hmul : (U * V) x y =
        symThresholdEval D #(univ.filter fun i : Fin n => patternProj x y i = true) := by
      simp only [Matrix.mul_apply, U, V, Matrix.of_apply]
      exact hcoeff y x
    rw [hmul]
    have ht : #(univ.filter fun i : Fin n => patternProj x y i = true) ≤ n :=
      (card_filter_le _ _).trans_eq (card_fin n)
    exact symThresholdEval_sign_pos D ht
  calc signRank (patternFun n k f)
      ≤ Fintype.card ↥ℐ := signRank_le_card_of_mul hrep
    _ = #ℐ := Fintype.card_coe ℐ
    _ = ∑ j ∈ range (S + 1), (n * k).choose j := hℐ_card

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
        (⟨3 * c + 1, by have := mem_range.mp hc; dsimp only [n']; omega⟩ : Fin n')) ?_ ?_ ?_
      · intro c hc
        have hcq : c < q := mem_range.mp hc
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only [D]
        have hc1 :
            ((⟨3 * c + 1, by dsimp only [n']; omega⟩ : Fin n').castSucc).val % 3 = 1 := by
          change (3 * c + 1) % 3 = 1; omega
        have hc2 :
            ((⟨3 * c + 1, by dsimp only [n']; omega⟩ : Fin n').succ).val % 3 = 2 := by
          change (3 * c + 1 + 1) % 3 = 2; omega
        rw [hc1, hc2]
        decide
      · intro c₁ _ c₂ _ heq
        have hv : 3 * c₁ + 1 = 3 * c₂ + 1 := congrArg Fin.val heq
        omega
      · intro j hj
        have heq := (mem_filter.mp hj).2
        dsimp only [D] at heq
        have hjlt : j.val < 3 * q := j.isLt
        let c := j.val / 3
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
        refine ⟨c, mem_range.mpr (by dsimp only [c]; omega),
          Fin.ext (by dsimp only [c]; omega)⟩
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
    have hsub_q : n' - 2 * q = q := by dsimp only [n']; omega
    rw [hsub_q]
    calc 4 ^ q * (3 * q).choose (2 * q)
        ≤ 4 ^ q * 2 ^ (3 * q) :=
          Nat.mul_le_mul_left (4 ^ q) (Nat.choose_le_two_pow (3 * q) (2 * q))
      _ = (2 ^ 2) ^ q * 2 ^ (3 * q) := by norm_num
      _ = 2 ^ (5 * q) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hden_pos : (0 : ℝ) < ((4 ^ (n' - 2 * q) * n'.choose (2 * q) : ℕ) : ℝ) := by
    have hc : 0 < n'.choose (2 * q) := Nat.choose_pos (by dsimp only [n']; omega)
    have hp : 0 < 4 ^ (n' - 2 * q) := Nat.pos_of_ne_zero (by positivity)
    exact_mod_cast Nat.mul_pos hp hc
  have hden_real : ((4 ^ (n' - 2 * q) * n'.choose (2 * q) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (5 * q) := by
    exact_mod_cast hden_nat
  have hpow_q : (2 : ℝ) ^ q ≤
      √(((64 : ℕ) : ℝ) ^ (2 * q)) / ((4 ^ (n' - 2 * q) * n'.choose (2 * q) : ℕ) : ℝ) := by
    rw [hnum, le_div_iff₀ hden_pos]
    calc (2 : ℝ) ^ q * ((4 ^ (n' - 2 * q) * n'.choose (2 * q) : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ (5 * q) := mul_le_mul_of_nonneg_left hden_real (by positivity)
      _ = (2 : ℝ) ^ (6 * q) := by rw [← pow_add]; congr 1; omega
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
    have h2 : m * ((n - 1) / m) + m = m * (Q + 1) := by dsimp only [Q]; ring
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
      _ = 2 ^ (3 * n) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hden_real : ((4 ^ (n - S) * n.choose S : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * n) := by
    exact_mod_cast hden_nat
  have h2n_le : (2 : ℝ) ^ n ≤
      √(((256 ^ m : ℕ) : ℝ) ^ S) / ((4 ^ (n - S) * n.choose S : ℕ) : ℝ) := by
    rw [le_div_iff₀ hden_pos]
    calc (2 : ℝ) ^ n * ((4 ^ (n - S) * n.choose S : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n) := mul_le_mul_of_nonneg_left hden_real (by positivity)
      _ = (2 : ℝ) ^ (4 * n) := by rw [← pow_add]; congr 1; omega
      _ ≤ √(((256 ^ m : ℕ) : ℝ) ^ S) := hnum_ge
  have hf_eq :
      (fun z : Fin n → Bool =>
        D ⟨#(univ.filter fun i => z i = true),
          Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩) =
      modCountBool m n := rfl
  rw [hf_eq] at hge
  exact_mod_cast h2n_le.trans hge

/-! ### Gordan–Hahn–Banach PTF duality -/

/-- Gordan–Hahn–Banach PTF duality: `f` is not a polynomial threshold function over `T` iff there
exists an `ℓ¹`-normalized dual `ψ` agreeing weakly in sign with `f` and orthogonal to `T`. -/
theorem not_isPTFOn_iff_exists_nonneg_orthogonal_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset (Finset ι)) (f : (ι → Bool) → Bool) :
    ¬ IsPTFOn T f ↔ ∃ ψ : (ι → Bool) → ℝ,
      ∑ z, |ψ z| = 1 ∧ (∀ z, 0 ≤ signVal (f z) * ψ z) ∧
      ∀ S ∈ T, fourierCoeff ψ S = 0 := by
  classical
  constructor
  · intro hnot
    let E := (ι → Bool) → ℝ
    let FT := ↥T → ℝ
    let Hsum : Set E := {w : E | ∑ z, w z = 1}
    let Bbox : Set E := Set.pi Set.univ fun _ : ι → Bool => Set.Icc (0 : ℝ) 1
    let S₀ : Set E := Hsum ∩ Bbox
    have hH_closed : IsClosed Hsum := isClosed_eq (by fun_prop) continuous_const
    have hB_compact : IsCompact Bbox := isCompact_univ_pi fun _ => isCompact_Icc
    have hS₀_compact : IsCompact S₀ := hB_compact.inter_left hH_closed
    have hH_conv : Convex ℝ Hsum := by
      intro w₁ hw₁ w₂ hw₂ a b _ _ hab
      change ∑ z, w₁ z = 1 at hw₁
      change ∑ z, w₂ z = 1 at hw₂
      change ∑ z, (a * w₁ z + b * w₂ z) = 1
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw₁, hw₂, mul_one, mul_one, hab]
    have hS₀_conv : Convex ℝ S₀ := hH_conv.inter (convex_pi fun _ _ => convex_Icc 0 1)
    let Φ : E →ₗ[ℝ] FT :=
      { toFun := fun w S => fourierCoeff (fun z => signVal (f z) * w z) S.val
        map_add' := fun w₁ w₂ => funext fun S => by
          have h : (fun z => signVal (f z) * (w₁ + w₂) z) =
              fun z => signVal (f z) * w₁ z + signVal (f z) * w₂ z := funext fun _ =>
            mul_add _ _ _
          rw [h, fourierCoeff_add, Pi.add_apply]
        map_smul' := fun c w => funext fun S => by
          have h : (fun z => signVal (f z) * (c • w) z) =
              fun z => c * (signVal (f z) * w z) := funext fun z => by
            change signVal (f z) * (c * w z) = c * (signVal (f z) * w z)
            ring
          rw [h, fourierCoeff_const_mul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }
    have hΦ_cont : Continuous Φ := by
      refine continuous_pi fun S => ?_
      change Continuous fun w : E => fourierCoeff (fun z => signVal (f z) * w z) S.val
      simp only [fourierCoeff_eq_sum]
      fun_prop
    let K : Set FT := Φ '' S₀
    have hK_conv : Convex ℝ K := hS₀_conv.linear_image Φ
    have hK_closed : IsClosed K := (hS₀_compact.image hΦ_cont).isClosed
    by_cases h0 : (0 : FT) ∈ K
    · obtain ⟨w, ⟨hw_sum, hw_box⟩, hw0⟩ := h0
      change ∑ z, w z = 1 at hw_sum
      let ψ : E := fun z => signVal (f z) * w z
      have hw_nn : ∀ z, 0 ≤ w z := fun z => (hw_box z (Set.mem_univ z)).1
      refine ⟨ψ, ?_, ?_, ?_⟩
      · have habs : ∀ z, |ψ z| = w z := fun z => by
          dsimp only [ψ]
          rw [abs_mul, abs_signVal, one_mul, abs_of_nonneg (hw_nn z)]
        simpa only [habs] using hw_sum
      · intro z
        dsimp only [ψ]
        rw [← mul_assoc, signVal_mul_self, one_mul]
        exact hw_nn z
      · intro S hS
        exact congrFun hw0 ⟨S, hS⟩
    · exfalso
      obtain ⟨L, u, hu0, huK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed h0
      rw [map_zero] at hu0
      let c : ↥T → ℝ := fun S => L (Pi.single S 1)
      have hL_eq : ∀ y : FT, L y = ∑ S : ↥T, c S * y S := by
        intro y
        have hy : y = ∑ S : ↥T, y S • Pi.single S (1 : ℝ) := by
          funext S
          rw [Finset.sum_apply]
          simp [Pi.single_apply]
        conv_lhs => rw [hy]
        rw [map_sum]
        refine sum_congr rfl fun S _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      let p : E := fun x => ∑ S : ↥T, c S * chi ℝ S.val x
      apply hnot
      refine ⟨p, ?_, ?_⟩
      · intro U hU
        dsimp only [p]
        rw [fourierCoeff_sum_mul]
        refine sum_eq_zero fun S _ => ?_
        have hne : S.val ≠ U := fun heq => hU (heq ▸ S.property)
        rw [fourierCoeff_chi, ite_eq_right hne, mul_zero]
      · intro z
        let wz : E := Pi.single z 1
        have hwz_mem : wz ∈ S₀ := by
          refine ⟨?_, fun y _ => ?_⟩
          · change ∑ y, Pi.single z (1 : ℝ) y = 1
            simp
          · by_cases hy : y = z
            · subst hy; simp [wz]
            · simp [wz, Pi.single_eq_of_ne hy]
        have hpos : 0 < L (Φ wz) := hu0.trans (huK (Φ wz) ⟨wz, hwz_mem, rfl⟩)
        rw [hL_eq] at hpos
        have hfc : ∀ S : ↥T,
            (Φ wz) S = (signVal (f z) * chi ℝ S.val z) / (2 : ℝ) ^ Fintype.card ι := by
          intro S
          change fourierCoeff (fun y => signVal (f y) * wz y) S.val = _
          rw [fourierCoeff_eq_sum]
          congr 1
          rw [sum_eq_single z]
          · simp [wz]
          · intro y _ hy
            simp [wz, Pi.single_eq_of_ne hy]
          · intro hz; exact (hz (mem_univ z)).elim
        have hrew : ∑ S : ↥T, c S * (Φ wz) S =
            (signVal (f z) * p z) / (2 : ℝ) ^ Fintype.card ι := by
          sum_ring [hfc, p]
        rw [hrew, div_pos_iff_of_pos_right (by positivity)] at hpos
        exact hpos
  · rintro ⟨ψ, hl1, hsign, horth⟩ ⟨p, hpT, hp_pos⟩
    have hexp0 : 𝔼 z : ι → Bool, p z * ψ z = 0 := by
      rw [expect_mul_eq_sum_fourierCoeff_mul]
      refine sum_eq_zero fun S _ => ?_
      by_cases hS : S ∈ T
      · rw [horth S hS, mul_zero]
      · rw [hpT S hS, zero_mul]
    rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hexp0
    have hcard_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsum0 : ∑ z : ι → Bool, p z * ψ z = 0 := hexp0.resolve_right hcard_pos.ne'
    have hpt_nn : ∀ z : ι → Bool, 0 ≤ p z * ψ z := fun z => by
      have h1 : 0 ≤ (signVal (f z) * p z) * (signVal (f z) * ψ z) :=
        mul_nonneg (hp_pos z).le (hsign z)
      have hsq : signVal (f z) * signVal (f z) = 1 := signVal_mul_self _
      nlinarith
    have hex_nz : ∃ z₀ : ι → Bool, ψ z₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hl1
    obtain ⟨z₀, hz₀⟩ := hex_nz
    have hψ_pos : 0 < signVal (f z₀) * ψ z₀ := by
      rw [signVal_mul_eq_abs hsign z₀]
      exact abs_pos.mpr hz₀
    have hpψ_pos : 0 < p z₀ * ψ z₀ := by
      have h1 : 0 < (signVal (f z₀) * p z₀) * (signVal (f z₀) * ψ z₀) :=
        mul_pos (hp_pos z₀) hψ_pos
      have hsq : signVal (f z₀) * signVal (f z₀) = 1 := signVal_mul_self _
      nlinarith
    have hsum_pos : 0 < ∑ z : ι → Bool, p z * ψ z :=
      sum_pos' (fun z _ => hpt_nn z) ⟨z₀, mem_univ z₀, hpψ_pos⟩
    linarith

/-! ### Rectangular two-sided `(tr, tc)`-sparse corrupted Forster bounds -/

private theorem sum_bad_fst_sq_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (Bad : Finset (α × β)) {t : ℕ}
    (hdeg : ∀ x : α, #(univ.filter fun y : β => (x, y) ∈ Bad) ≤ t) (p : α → ℝ) :
    ∑ uv ∈ Bad, |p uv.fst| ^ 2 ≤ (t : ℝ) * ∑ x : α, p x ^ 2 := by
  simp only [sq_abs]
  have h1 : ∑ uv ∈ Bad, p uv.fst ^ 2 =
      ∑ x : α, p x ^ 2 * (#(univ.filter fun y : β => (x, y) ∈ Bad) : ℝ) := by
    rw [← univ_inter Bad, ← sum_ite_mem, Fintype.sum_prod_type]
    simp only [univ_inter]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hx : (#(univ.filter fun y : β => (x, y) ∈ Bad) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast hdeg x
  calc p x ^ 2 * (#(univ.filter fun y : β => (x, y) ∈ Bad) : ℝ)
      ≤ p x ^ 2 * (t : ℝ) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = (t : ℝ) * p x ^ 2 := mul_comm _ _

/-- Rectangular two-sided `(tr, tc)`-sparse corrupted Forster sign-rank lower bound (via
`Cslib.Communication.mul_sqrt_card_mul_card_le_mul_signRank`): for any real witness matrix
`W : Matrix α β ℝ` under `open scoped Matrix.Norms.L2Operator` with off-`Bad` margin `≥ 1` and
on-`Bad` magnitude `≤ ρ`, `√(|α| * |β|) ≤ (‖W‖ + (ρ + 1) * √(tr * tc)) * signRank g`. -/
theorem signRank_ge_of_twoSided_corrupted_witness {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (f g : α → β → Bool) (Bad : Finset (α × β)) (W : Matrix α β ℝ)
    {ρ : ℝ} {tr tc : ℕ} (hρ : 0 ≤ ρ)
    (hagree : ∀ x y, (x, y) ∉ Bad → g x y = f x y)
    (hW1 : ∀ x y, (x, y) ∉ Bad → 1 ≤ signVal (f x y) * W x y)
    (hWbad : ∀ x y, (x, y) ∈ Bad → |W x y| ≤ ρ)
    (hrow : ∀ x, #(univ.filter fun y => (x, y) ∈ Bad) ≤ tr)
    (hcol : ∀ y, #(univ.filter fun x => (x, y) ∈ Bad) ≤ tc) :
    √((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) ≤
      (‖W‖ + (ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * (signRank g : ℝ) := by
  let E : Matrix α β ℝ := Matrix.of fun x y =>
    if (x, y) ∈ Bad then signVal (g x y) - W x y else 0
  let W' : Matrix α β ℝ := W + E
  have hmargin : ∀ x y, (1 : ℝ) ≤ signMatrix ℝ g x y * W' x y := by
    intro x y
    rw [signMatrix_apply_eq_signVal]
    dsimp only [W', E, Matrix.add_apply, Matrix.of_apply]
    by_cases hxy : (x, y) ∈ Bad
    · simp only [hxy, ↓reduceIte, add_sub_cancel, signVal_mul_self, le_refl]
    · simp only [hxy, ↓reduceIte, add_zero]
      rw [hagree x y hxy]
      exact hW1 x y hxy
  have hE_bil : ∀ (p : α → ℝ) (q : β → ℝ),
      |∑ x : α, ∑ y : β, p x * E x y * q y| ≤
        ((ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by
    intro p q
    have hE_abs : ∀ x y, |p x * E x y * q y| ≤
        if (x, y) ∈ Bad then (ρ + 1) * (|p x| * |q y|) else 0 := by
      intro x y
      dsimp only [E, Matrix.of_apply]
      by_cases hxy : (x, y) ∈ Bad
      · simp only [hxy, ↓reduceIte, abs_mul]
        have hdiff : |signVal (g x y) - W x y| ≤ ρ + 1 := by
          calc |signVal (g x y) - W x y|
              ≤ |signVal (g x y)| + |W x y| := abs_sub _ _
            _ = 1 + |W x y| := by rw [abs_signVal]
            _ ≤ 1 + ρ := add_le_add_right (hWbad x y hxy) 1
            _ = ρ + 1 := add_comm 1 ρ
        calc |p x| * |signVal (g x y) - W x y| * |q y|
            = |signVal (g x y) - W x y| * (|p x| * |q y|) := by ring
          _ ≤ (ρ + 1) * (|p x| * |q y|) :=
              mul_le_mul_of_nonneg_right hdiff (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      · simp [hxy]
    have hsum_bad :
        ∑ x : α, ∑ y : β, (if (x, y) ∈ Bad then (ρ + 1) * (|p x| * |q y|) else 0) =
          (ρ + 1) * ∑ uv ∈ Bad, |p uv.fst| * |q uv.snd| := by
      have hprod := (Fintype.sum_prod_type
        (fun uv : α × β => if uv ∈ Bad then (ρ + 1) * (|p uv.fst| * |q uv.snd|) else 0)).symm
      rw [hprod, sum_ite_mem, univ_inter, mul_sum]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Bad (fun uv => |p uv.fst|) (fun uv => |q uv.snd|)
    have hrow_sq : ∑ uv ∈ Bad, |p uv.fst| ^ 2 ≤ (tr : ℝ) * ∑ x : α, p x ^ 2 :=
      sum_bad_fst_sq_le Bad hrow p
    have hcol_sq : ∑ uv ∈ Bad, |q uv.snd| ^ 2 ≤ (tc : ℝ) * ∑ y : β, q y ^ 2 := by
      let swapEmb : α × β ↪ β × α := ⟨Prod.swap, Prod.swap_injective⟩
      have hcol' : ∀ y : β, #(univ.filter fun x : α => (y, x) ∈ Bad.map swapEmb) ≤ tc := fun y => by
        have heq : (univ.filter fun x : α => (y, x) ∈ Bad.map swapEmb) =
            univ.filter fun x : α => (x, y) ∈ Bad := by
          ext x
          simp [swapEmb]
        rw [heq]
        exact hcol y
      simpa only [sum_map, swapEmb, Function.Embedding.coeFn_mk, Prod.fst_swap] using
        sum_bad_fst_sq_le (Bad.map swapEmb) hcol' q
    have hsqrt_prod :
        √(∑ uv ∈ Bad, |p uv.fst| ^ 2) * √(∑ uv ∈ Bad, |q uv.snd| ^ 2) ≤
          √((tr : ℝ) * (tc : ℝ)) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by
      calc √(∑ uv ∈ Bad, |p uv.fst| ^ 2) * √(∑ uv ∈ Bad, |q uv.snd| ^ 2)
          ≤ √((tr : ℝ) * ∑ x : α, p x ^ 2) * √((tc : ℝ) * ∑ y : β, q y ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt hrow_sq) (Real.sqrt_le_sqrt hcol_sq)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (√(tr : ℝ) * √(∑ x : α, p x ^ 2)) * (√(tc : ℝ) * √(∑ y : β, q y ^ 2)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg tr), Real.sqrt_mul (Nat.cast_nonneg tc)]
        _ = (√(tr : ℝ) * √(tc : ℝ)) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by ring
        _ = √((tr : ℝ) * (tc : ℝ)) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg tr)]
    calc |∑ x : α, ∑ y : β, p x * E x y * q y|
        ≤ ∑ x : α, ∑ y : β, |p x * E x y * q y| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ x : α, ∑ y : β, (if (x, y) ∈ Bad then (ρ + 1) * (|p x| * |q y|) else 0) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => hE_abs x y
      _ = (ρ + 1) * ∑ uv ∈ Bad, |p uv.fst| * |q uv.snd| := hsum_bad
      _ ≤ (ρ + 1) * (√(∑ uv ∈ Bad, |p uv.fst| ^ 2) * √(∑ uv ∈ Bad, |q uv.snd| ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by linarith)
      _ ≤ (ρ + 1) * (√((tr : ℝ) * (tc : ℝ)) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_prod (by linarith)
      _ = ((ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by
          ring
  have hW'_bil : ∀ (p : α → ℝ) (q : β → ℝ),
      |∑ x : α, ∑ y : β, p x * W' x y * q y| ≤
        (‖W‖ + (ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by
    intro p q
    have hsplit : ∑ x : α, ∑ y : β, p x * W' x y * q y =
        (∑ x : α, ∑ y : β, p x * W x y * q y) + (∑ x : α, ∑ y : β, p x * E x y * q y) := by
      sum_ring [W', Matrix.add_apply]
    rw [hsplit]
    calc |(∑ x : α, ∑ y : β, p x * W x y * q y) + (∑ x : α, ∑ y : β, p x * E x y * q y)|
        ≤ |∑ x : α, ∑ y : β, p x * W x y * q y| + |∑ x : α, ∑ y : β, p x * E x y * q y| :=
          abs_add_le _ _
      _ ≤ ‖W‖ * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) +
            ((ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) :=
          add_le_add (Matrix.abs_sum_mul_le_l2_opNorm W p q) (hE_bil p q)
      _ = (‖W‖ + (ρ + 1) * √((tr : ℝ) * (tc : ℝ))) *
            √(∑ x : α, p x ^ 2) * √(∑ y : β, q y ^ 2) := by
          ring
  simpa only [one_mul] using mul_sqrt_card_mul_card_le_mul_signRank g W' hmargin hW'_bil

/-- Smooth-dual pattern-matrix sign-rank rigidity against arbitrary two-sided `(tr, tc)`-sparse
corruptions `Bad`. -/
theorem signRank_patternFun_twoSided_corrupted_ge {n k d tr tc : ℕ} (hk : 1 ≤ k)
    (f : (Fin n → Bool) → Bool) (φ : (Fin n → Bool) → ℝ) {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀) (hmin : ∀ z, m₀ ≤ signVal (f z) * φ z) (hmax : ∀ z, |φ z| ≤ M₀)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff φ S = 0)
    (g : (Fin n → Fin k → Bool) → ((Fin n → Fin k) × (Fin n → Bool)) → Bool)
    (Bad : Finset ((Fin n → Fin k → Bool) × ((Fin n → Fin k) × (Fin n → Bool))))
    (hagree : ∀ x y, (x, y) ∉ Bad → g x y = patternFun n k f x y)
    (hrow : ∀ x, #(univ.filter fun y => (x, y) ∈ Bad) ≤ tr)
    (hcol : ∀ y, #(univ.filter fun x => (x, y) ∈ Bad) ≤ tc) :
    let N := √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n)
    let ρ := M₀ / m₀
    N ≤ (ρ / √((k : ℝ) ^ d) * N + (ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * (signRank g : ℝ) := by
  intro N ρ
  let φ' : (Fin n → Bool) → ℝ := fun z => φ z / m₀
  let W := patternMatrix n k φ'
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (φ 0)).trans (hmax 0)
  have hρ_nn : 0 ≤ ρ := div_nonneg hM₀_nn hm₀.le
  have hW1 : ∀ x y, (x, y) ∉ Bad → 1 ≤ signVal (patternFun n k f x y) * W x y := by
    intro x y _
    dsimp only [W, patternMatrix, Matrix.of_apply, patternFun, φ']
    rw [mul_div_assoc', one_le_div hm₀]
    exact hmin (patternProj x y)
  have hWbad : ∀ x y, (x, y) ∈ Bad → |W x y| ≤ ρ := by
    intro x y _
    dsimp only [W, patternMatrix, Matrix.of_apply, φ', ρ]
    rw [abs_div, abs_of_pos hm₀]
    exact div_le_div_of_nonneg_right (hmax (patternProj x y)) hm₀.le
  have hbase := signRank_ge_of_twoSided_corrupted_witness (patternFun n k f) g Bad W hρ_nn
    hagree hW1 hWbad hrow hcol
  have hcard :
      √((Fintype.card (Fin n → Fin k → Bool) : ℝ) *
          (Fintype.card ((Fin n → Fin k) × (Fin n → Bool)) : ℝ)) = N := by
    obtain ⟨hX, hY⟩ := card_patternSides_real n k
    rw [hX, hY]
  rw [hcard] at hbase
  have horth' : ∀ S : Finset (Fin n), #S < d → fourierCoeff φ' S = 0 := by
    intro S hS
    have hfn : φ' = fun z => m₀⁻¹ * φ z := funext fun z => div_eq_inv_mul (φ z) m₀
    rw [hfn, fourierCoeff_const_mul, horth S hS, mul_zero]
  have hexp_le : 𝔼 z : Fin n → Bool, |φ' z| ≤ ρ := by
    refine expect_le univ_nonempty fun z _ => ?_
    dsimp only [φ', ρ]
    rw [abs_div, abs_of_pos hm₀]
    exact div_le_div_of_nonneg_right (hmax z) hm₀.le
  have hspec_le : patternSpectralMax n k φ' ≤ ρ / √((k : ℝ) ^ d) :=
    (patternSpectralMax_le_of_pure_high_degree hk φ' horth').trans
      (div_le_div_of_nonneg_right hexp_le (Real.sqrt_nonneg _))
  have hW_norm : ‖W‖ ≤ ρ / √((k : ℝ) ^ d) * N := by
    rw [l2_opNorm_patternMatrix_eq hk φ']
    calc N * patternSpectralMax n k φ'
        ≤ N * (ρ / √((k : ℝ) ^ d)) := mul_le_mul_of_nonneg_left hspec_le (Real.sqrt_nonneg _)
      _ = ρ / √((k : ℝ) ^ d) * N := mul_comm _ _
  calc N ≤ (‖W‖ + (ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * (signRank g : ℝ) := hbase
    _ ≤ (ρ / √((k : ℝ) ^ d) * N + (ρ + 1) * √((tr : ℝ) * (tc : ℝ))) * (signRank g : ℝ) :=
        mul_le_mul_of_nonneg_right (add_le_add hW_norm le_rfl) (Nat.cast_nonneg _)

end Cslib.Communication

end
