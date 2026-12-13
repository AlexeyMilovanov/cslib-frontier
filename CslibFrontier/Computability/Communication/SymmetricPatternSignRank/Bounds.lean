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
public import CslibFrontier.Computability.Communication.SymmetricPatternSignRank.BinomialDual
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric pattern-matrix sign-rank bounds and span localization

Combines `symBinomialDual` with smooth-dual pattern-matrix lifting to prove general symmetric
lower bounds (`signRank_patternFun_symmetric_ge`), span-localized refinements
(`signRank_patternFun_symmetric_span_ge`), and degree-`S` multilinear sign-representation upper
bounds (`signRank_patternFun_symmetric_le`).
-/

public section

namespace Cslib.Communication

open Finset Matrix Cslib Cslib.BitString
open scoped BigOperators

/-! ### Symmetric pattern sign-rank bounds and span localization -/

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
theorem signRank_patternFun_weightShift_le {n k a L : ℕ} (hk : 1 ≤ k) (haL : a + L ≤ n)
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
          (⟨a + j'.val, by omega⟩ : Fin n).succ := Fin.ext (Nat.add_assoc a j'.val 1)
      rw [hc1, hc2, heq]
    · intro j₁ _ j₂ _ heq
      have hv : a + j₁.val = a + j₂.val := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j hj
      have hne := (mem_filter.mp hj).2
      obtain ⟨hge, hlt⟩ := hspan j hne
      let j' : Fin L := ⟨j.val - a, by omega⟩
      refine ⟨j', mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext (Nat.add_sub_cancel' hge)⟩
      intro heq
      apply hne
      dsimp only [D'] at heq
      have hc1 : (⟨a + j'.castSucc.val, by omega⟩ : Fin (n + 1)) = j.castSucc :=
        Fin.ext (Nat.add_sub_cancel' hge)
      have hc2 : (⟨a + j'.succ.val, by omega⟩ : Fin (n + 1)) = j.succ :=
        Fin.ext (by
          change a + (j.val - a + 1) = j.val + 1
          omega)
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
          exact prod_congr rfl fun j _ => by
            dsimp only [Pi.sub_apply]
            ring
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

end Cslib.Communication

end
