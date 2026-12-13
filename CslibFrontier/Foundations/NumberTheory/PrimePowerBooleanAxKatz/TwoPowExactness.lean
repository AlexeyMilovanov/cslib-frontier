/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.FleckWeisman
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.LucasCarry
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.SignedAxKatz
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.TwoPowWalsh
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unit-Exact Block-`AND` Optimality over `ZMod (2 ^ e)`

This module certifies unit-exact `2`-adic valuation attainment for the unsigned Boolean zero-count
divisibility theorem `two_pow_dvd_card_bool_common_zeros` across all `(e ≥ 1, d ≥ 1, n)`, strictly
without `Real` or analytic imports:

* Generating-function residue sums `polyResSum M q c : ℤ[X] →+ ℤ`, relating `(X - 1) ^ L` to
  `fleckSum q L c` (`polyResSum_X_sub_one_pow`) and products `∏ (C (a t) + X)` to weighted
  Boolean cube counts (`polyResSum_prod_C_add_X`).
* Exact zero-count formula `card_block_and_zeros` for sums of disjoint block-`AND` polynomials
  `-c + ∑ t, ∏_{v ∈ B t} X v`.
* Four-regime unit-exact construction `exists_bool_zeros_two_pow_exact_valuation` covering small
  `⌈n / d⌉ ≤ 2 ^ e - 1`, linear `d = 1`, dropped-singleton blocks (`r = 1 ∧ 2 ^ (e - 1) ∣ m`),
  and full `m`-block partitions.

## Main results

* `Cslib.NumberTheory.BooleanAxKatz.exists_bool_zeros_two_pow_exact_valuation`: for all `e ≥ 1`,
  `d ≥ 1`, and `n : ℕ`, there exists `P : MvPolynomial (Fin n) (ZMod (2 ^ e))` of total degree at
  most `d` with nonempty zero set attaining exact `2`-adic valuation
  `(n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)`.

## Implementation notes

Expanding `∏_t (C (2 ^ |B t| - 1) + X) = ∏_t (C (2 ^ |B t|) + (X - 1))` around `X - 1` exposes a
dominant `j = 0` term whose `polyResSum` equals `± fleckSum (2 ^ e) m c`, while every higher `j ≥ 1`
term carries an extra power of `2` beyond `μ + 1` via `prime_pow_dvd_fleckSum`.
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.BooleanAxKatz

open Finset MvPolynomial

/-! ### Polynomial residue sums and disjoint block-`AND` zero counts -/

private noncomputable def polyResSum (M q c : ℕ) : Polynomial ℤ →+ ℤ where
  toFun f := ∑ w ∈ (range (M + 1)).filter (fun w => w % q = c % q), f.coeff w
  map_zero' := by simp
  map_add' f g := by simp only [Polynomial.coeff_add, sum_add_distrib]

section PolyResSum

variable (M q c : ℕ)

private theorem polyResSum_C_mul (a : ℤ) (f : Polynomial ℤ) :
    polyResSum M q c (Polynomial.C a * f) = a * polyResSum M q c f := by
  simp only [polyResSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.coeff_C_mul, mul_sum]

private theorem polyResSum_X_sub_one_pow (L : ℕ) (hLM : L ≤ M) :
    polyResSum M q c ((Polynomial.X - 1 : Polynomial ℤ) ^ L) = (-1 : ℤ) ^ L * fleckSum q L c := by
  have hbin : (Polynomial.X - 1 : Polynomial ℤ) ^ L =
      ∑ j ∈ range (L + 1),
        Polynomial.C ((-1 : ℤ) ^ (L - j) * (L.choose j : ℤ)) * Polynomial.X ^ j := by
    rw [sub_eq_add_neg, add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, map_one,
      Polynomial.C_eq_natCast]
    ring
  simp only [polyResSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fleckSum, mul_sum]
  have hsub : (range (L + 1)).filter (fun w => w % q = c % q) ⊆
      (range (M + 1)).filter (fun w => w % q = c % q) :=
    filter_subset_filter _ (range_mono (by omega))
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun w hw => ?_
    have hwL : w ≤ L := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hw).left)
    rw [hbin, Polynomial.finsetSum_coeff]
    have hcoeff : ∑ j ∈ range (L + 1),
        (Polynomial.C ((-1 : ℤ) ^ (L - j) * (L.choose j : ℤ)) * Polynomial.X ^ j).coeff w =
        (-1 : ℤ) ^ (L - w) * (L.choose w : ℤ) := by
      rw [sum_eq_single w]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
      · intro j _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hne), mul_zero]
      · intro hnot
        exact absurd (mem_range.mpr (Nat.lt_succ_of_le hwL)) hnot
    rw [hcoeff]
    have hsgn : (-1 : ℤ) ^ (L - w) = (-1 : ℤ) ^ L * (if w % 2 = 0 then (1 : ℤ) else -1) := by
      have hL : (-1 : ℤ) ^ L = (-1 : ℤ) ^ (L - w) * (-1 : ℤ) ^ w := by
        rw [← pow_add, Nat.sub_add_cancel hwL]
      have hww : w + w = 2 * w := by ring
      rw [← neg_one_pow_eq_ite, hL, mul_assoc, ← pow_add, hww, pow_mul, neg_one_sq,
        one_pow, mul_one]
    rw [hsgn]
    ring
  · intro w hw hnot
    have hgt : L < w := by
      by_contra hle
      push Not at hle
      exact hnot (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), (mem_filter.mp hw).right⟩)
    rw [hbin, Polynomial.finsetSum_coeff]
    refine sum_eq_zero fun j hj => ?_
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega : w ≠ j), mul_zero]

private theorem polyResSum_prod_C_add_X {k : ℕ} (hkM : k ≤ M) (a : Fin k → ℤ) :
    polyResSum M q c (∏ t : Fin k, (Polynomial.C (a t) + Polynomial.X)) =
      ∑ y ∈ (univ : Finset (Fin k → Bool)).filter (fun y => boolCubeWeight y % q = c % q),
        ∏ t : Fin k, if y t = true then (1 : ℤ) else a t := by
  have hexp : ∏ t : Fin k, (Polynomial.C (a t) + Polynomial.X) =
      ∑ y : Fin k → Bool,
        Polynomial.C (∏ t : Fin k, if y t = true then (1 : ℤ) else a t) *
          Polynomial.X ^ boolCubeWeight y := by
    have hfac : ∀ t : Fin k, Polynomial.C (a t) + Polynomial.X =
        ∑ b : Bool, if b = true then Polynomial.X else Polynomial.C (a t) := fun t => by
      simp [add_comm]
    simp_rw [hfac]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun y _ => ?_
    have hterm : ∀ t : Fin k,
        (if y t = true then Polynomial.X else Polynomial.C (a t)) =
          Polynomial.C (if y t = true then (1 : ℤ) else a t) *
            Polynomial.X ^ (if y t = true then 1 else 0) := fun t => by
      cases y t <;> simp
    rw [prod_congr rfl fun t _ => hterm t, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
    congr 2
    rw [boolCubeWeight, card_filter]
  rw [hexp, map_sum]
  have hterm : ∀ y : Fin k → Bool,
      polyResSum M q c (Polynomial.C (∏ t : Fin k, if y t = true then (1 : ℤ) else a t) *
          Polynomial.X ^ boolCubeWeight y) =
        if boolCubeWeight y % q = c % q then
          ∏ t : Fin k, if y t = true then (1 : ℤ) else a t
        else 0 := by
    intro y
    rw [polyResSum_C_mul]
    have hwt : boolCubeWeight y ≤ M := (boolCubeWeight_le y).trans hkM
    have hX : polyResSum M q c (Polynomial.X ^ boolCubeWeight y) =
        if boolCubeWeight y % q = c % q then 1 else 0 := by
      simp only [polyResSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.coeff_X_pow]
      by_cases hy : boolCubeWeight y % q = c % q
      · rw [ite_eq_left hy, sum_eq_single (boolCubeWeight y)]
        · simp
        · intro w _ hne
          exact ite_eq_right hne
        · intro hnot
          exact absurd (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hwt), hy⟩) hnot
      · rw [ite_eq_right hy]
        refine sum_eq_zero fun w hw => ite_eq_right ?_
        rintro rfl
        exact hy (mem_filter.mp hw).right
    rw [hX]
    split_ifs <;> ring
  rw [sum_congr rfl fun y _ => hterm y, ← sum_filter]

end PolyResSum

private theorem card_block_and_zeros {n k q : ℕ} (c : ℕ) (B : Fin k → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂)) :
    ((univ.filter fun x : Fin n → Bool =>
        evalOnBool (-C (c : ZMod q) + ∑ t : Fin k, ∏ v ∈ B t, X v) x = 0).card : ℤ) =
      (2 : ℤ) ^ (n - (univ.biUnion B).card) *
        polyResSum k q c
          (∏ t : Fin k, (Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X)) := by
  classical
  let covered := univ.biUnion B
  let P : MvPolynomial (Fin n) (ZMod q) := -C (c : ZMod q) + ∑ t : Fin k, ∏ v ∈ B t, X v
  change ((univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card : ℤ) =
    (2 : ℤ) ^ (n - covered.card) *
      polyResSum k q c (∏ t : Fin k, (Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X))
  rw [polyResSum_prod_C_add_X k q c le_rfl]
  let proj : (Fin n → Bool) → (Fin k → Bool) := fun x t => decide (∀ v ∈ B t, x v = true)
  have hev : ∀ x : Fin n → Bool,
      evalOnBool P x = 0 ↔ boolCubeWeight (proj x) % q = c % q := by
    intro x
    have hPev : evalOnBool P x =
        ((boolCubeWeight (proj x) : ℕ) : ZMod q) - (c : ZMod q) := by
      simp only [P, evalOnBool, map_add, map_neg, eval_C, map_sum]
      rw [sub_eq_neg_add]
      congr 1
      rw [sum_congr rfl fun t _ => eval_block_and (R := ZMod q) (B t) x,
        boolCubeWeight, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun t _ => by
        dsimp only [proj]
        by_cases h : ∀ v ∈ B t, x v = true <;> simp [h]
    rw [hPev, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
  -- Count each fiber `proj x = y` by splitting `Fin n` into `rest` and the disjoint blocks `B t`
  have hfib_card : ∀ y : Fin k → Bool,
      ((univ.filter fun x : Fin n → Bool => proj x = y).card : ℤ) =
        (2 : ℤ) ^ (n - covered.card) *
          ∏ t : Fin k, if y t = true then (1 : ℤ) else (2 : ℤ) ^ (B t).card - 1 := by
    intro y
    let rest := (univ : Finset (Fin n)) \ covered
    let equiv : (Fin n → Bool) ≃
        ({v : Fin n // v ∈ rest} → Bool) × (∀ t : Fin k, {v : Fin n // v ∈ B t} → Bool) :=
      { toFun := fun x => (fun v => x v.val, fun t v => x v.val)
        invFun := fun p v =>
          if hv : v ∈ rest then p.fst ⟨v, hv⟩
          else
            have hvc : v ∈ covered := by
              by_contra hnc
              exact hv (mem_sdiff.mpr ⟨mem_univ v, hnc⟩)
            let t := (mem_biUnion.mp hvc).choose
            p.snd t ⟨v, (mem_biUnion.mp hvc).choose_spec.right⟩
        left_inv := fun x => by
          ext v
          by_cases hv : v ∈ rest <;> simp [hv]
        right_inv := fun p => by
          apply Prod.ext
          · funext v
            simp [v.property]
          · funext t ⟨v, hv⟩
            have hnrest : v ∉ rest := by
              simp only [rest, mem_sdiff, not_and, not_not]
              intro _
              exact mem_biUnion.mpr ⟨t, mem_univ t, hv⟩
            simp only [hnrest, ↓reduceDIte]
            have hvc : v ∈ covered := mem_biUnion.mpr ⟨t, mem_univ t, hv⟩
            have ht : (mem_biUnion.mp hvc).choose = t := by
              by_contra hne'
              exact Finset.disjoint_left.mp (hdisj _ _ hne')
                (mem_biUnion.mp hvc).choose_spec.right hv
            have hstep : ∀ (t' : Fin k) (ht' : t' = t) (hmem : v ∈ B t'),
                p.snd t' ⟨v, hmem⟩ = p.snd t ⟨v, hv⟩ := by
              rintro _ rfl _
              rfl
            exact hstep _ ht _ }
    let fiberT := fun t : Fin k =>
      (univ : Finset ({v : Fin n // v ∈ B t} → Bool)).filter
        (fun g => decide (∀ v : {v : Fin n // v ∈ B t}, g v = true) = y t)
    have hcard_eq : (univ.filter fun x : Fin n → Bool => proj x = y).card =
        ((univ : Finset ({v : Fin n // v ∈ rest} → Bool)) ×ˢ Fintype.piFinset fiberT).card := by
      refine card_nbij' equiv equiv.symm ?_ ?_ (fun x _ => equiv.left_inv x)
        (fun p _ => equiv.right_inv p)
      · intro x hx
        rw [mem_coe, mem_filter] at hx
        rw [mem_coe, mem_product, Fintype.mem_piFinset]
        refine ⟨mem_univ _, fun t => mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        have h := congr_fun hx.right t
        simpa [proj, equiv] using h
      · intro p hp
        rw [mem_coe, mem_product, Fintype.mem_piFinset] at hp
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        funext t
        have h := (mem_filter.mp (hp.right t)).right
        have hval : ∀ (v : Fin n) (hv : v ∈ B t), equiv.symm p v = p.snd t ⟨v, hv⟩ := by
          intro v hv
          have hr := congr_arg Prod.snd (equiv.right_inv p)
          exact congr_fun (congr_fun hr t) ⟨v, hv⟩
        have heq : (∀ v ∈ B t, equiv.symm p v = true) ↔
            ∀ v : {v : Fin n // v ∈ B t}, p.snd t v = true := by
          constructor
          · intro h1 ⟨v, hv⟩
            exact (hval v hv).symm.trans (h1 v hv)
          · intro h1 v hv
            exact (hval v hv).trans (h1 ⟨v, hv⟩)
        simpa only [proj, heq] using h
    rw [hcard_eq, card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Fintype.card_piFinset, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod]
    have hrest_card : rest.card = n - covered.card := by
      rw [card_sdiff_of_subset (subset_univ covered), card_univ, Fintype.card_fin]
    rw [hrest_card]
    congr 1
    refine prod_congr rfl fun t _ => ?_
    cases hyt : y t
    · have hcompl : fiberT t = univ.erase (fun _ => true) := by
        ext g
        simp only [fiberT, hyt, mem_filter, mem_univ, true_and, mem_erase, ne_eq,
          decide_eq_false_iff_not, and_true]
        constructor
        · intro h htrue
          exact h fun v => congr_fun htrue v
        · intro hne hall
          exact hne (funext hall)
      rw [hcompl, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)), Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]
      simp
    · have hsingle : fiberT t = {fun _ => true} := by
        ext g
        simp only [fiberT, hyt, mem_filter, mem_univ, true_and, mem_singleton, decide_eq_true_eq]
        constructor
        · intro h
          exact funext h
        · rintro rfl v
          rfl
      rw [hsingle, card_singleton]
      simp
  -- Sum fiber counts over all `y` satisfying `boolCubeWeight y % q = c % q`
  have hcard_sum : ((univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card : ℤ) =
      ∑ y ∈ (univ : Finset (Fin k → Bool)).filter (fun y => boolCubeWeight y % q = c % q),
        ((univ.filter fun x : Fin n → Bool => proj x = y).card : ℤ) := by
    have hfilt : (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0) =
        univ.filter (fun x : Fin n → Bool => boolCubeWeight (proj x) % q = c % q) := by
      ext x
      simp [hev x]
    rw [hfilt, card_filter, Nat.cast_sum, ← sum_fiberwise (g := proj) univ]
    have hbyy : ∀ y : Fin k → Bool,
        ∑ x ∈ univ.filter (fun x : Fin n → Bool => proj x = y),
          ((if boolCubeWeight (proj x) % q = c % q then 1 else 0 : ℕ) : ℤ) =
        if boolCubeWeight y % q = c % q then
          ((univ.filter fun x : Fin n → Bool => proj x = y).card : ℤ)
        else 0 := by
      intro y
      by_cases hy : boolCubeWeight y % q = c % q
      · rw [ite_eq_left hy]
        have h1 : ∀ x ∈ univ.filter (fun x : Fin n → Bool => proj x = y),
            ((if boolCubeWeight (proj x) % q = c % q then 1 else 0 : ℕ) : ℤ) = 1 := by
          intro x hx
          rw [(mem_filter.mp hx).right, ite_eq_left hy]
          simp
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
      · rw [ite_eq_right hy]
        refine sum_eq_zero fun x hx => ?_
        rw [(mem_filter.mp hx).right, ite_eq_right hy]
        simp
    rw [sum_congr rfl fun y _ => hbyy y, ← sum_filter]
  rw [hcard_sum, mul_sum]
  exact sum_congr rfl fun y _ => hfib_card y

private theorem ceil_div_le_sub_add (m j A B : ℕ) (hB : 1 ≤ B) :
    (m - A + B - 1) / B ≤ (m - j - A + B - 1) / B + j := by
  by_cases hle : m - j ≤ A
  · have h1 : m - A ≤ j := by omega
    have h2 : j ≤ j * B := Nat.le_mul_of_pos_right j hB
    have h3 : (m - A + B - 1) / B ≤ j :=
      (Nat.div_le_iff_le_mul_add_pred hB).mpr (by
        have hcomm : B * j = j * B := mul_comm B j
        omega)
    have h0 : 0 ≤ (m - j - A + B - 1) / B := Nat.zero_le _
    omega
  · have h1 : m - A = (m - j - A) + j := by omega
    have h2 : j ≤ j * B := Nat.le_mul_of_pos_right j hB
    have h3 : m - A + B - 1 ≤ (m - j - A + B - 1) + j * B := by omega
    calc (m - A + B - 1) / B
        ≤ ((m - j - A + B - 1) + j * B) / B := Nat.div_le_div_right h3
      _ = (m - j - A + B - 1) / B + j := Nat.add_mul_div_right _ _ hB

private theorem dvd_polyResSum_C_mul_X_sub_one_pow_of_fleck {e m L c k b : ℕ}
    (he : 1 ≤ e) (hLm : L ≤ m) (a : ℤ)
    (hexp : k ≤ b + (L - (2 ^ e - 1) + 2 ^ (e - 1) - 1) / 2 ^ (e - 1)) :
    (2 : ℤ) ^ k ∣ polyResSum m (2 ^ e) c
      (Polynomial.C (a * (2 : ℤ) ^ b) * (Polynomial.X - 1 : Polynomial ℤ) ^ L) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [polyResSum_C_mul, polyResSum_X_sub_one_pow m (2 ^ e) c L hLm]
  have hfl := prime_pow_dvd_fleckSum (p := 2) (e := e) he L c
  have hfl' : (2 : ℤ) ^ ((L - (2 ^ e - 1) + 2 ^ (e - 1) - 1) / 2 ^ (e - 1)) ∣
      fleckSum (2 ^ e) L c := by
    simpa using hfl
  have hmul : (2 : ℤ) ^ (b + (L - (2 ^ e - 1) + 2 ^ (e - 1) - 1) / 2 ^ (e - 1)) ∣
      a * (2 : ℤ) ^ b * ((-1 : ℤ) ^ L * fleckSum (2 ^ e) L c) := by
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_of_dvd_right hfl' _)
  exact (pow_dvd_pow (2 : ℤ) hexp).trans hmul

private theorem dvd_fleckSum_of_dvd_polyResSum_zero_term {q m a c d k : ℕ}
    (h : (2 : ℤ) ^ k ∣ polyResSum m q c
      (Polynomial.C ((a.choose 0 : ℤ) * (2 : ℤ) ^ (d * 0)) *
        (Polynomial.X - 1 : Polynomial ℤ) ^ (m - 0))) :
    (2 : ℤ) ^ k ∣ fleckSum q m c := by
  rw [Nat.choose_zero_right, mul_zero, pow_zero, Nat.sub_zero, Nat.cast_one, mul_one,
    polyResSum_C_mul, one_mul, polyResSum_X_sub_one_pow m q c m le_rfl] at h
  have hmul := dvd_mul_of_dvd_right h ((-1 : ℤ) ^ m)
  have hmm : m + m = 2 * m := by ring
  have hsq : (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m * fleckSum q m c) = fleckSum q m c := by
    rw [← mul_assoc, ← pow_add, hmm, pow_mul, neg_one_sq, one_pow, one_mul]
  rwa [hsq] at hmul

/-! ### Four-regime construction for exact `2`-adic zero-count valuation -/

private theorem card_filter_div_eq_of_mul_le (n d t : ℕ) (hd : 1 ≤ d) (h : (t + 1) * d ≤ n) :
    (univ.filter fun v : Fin n => v.val / d = t).card = d := by
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos t) hd) h
  have hbij : (univ.filter fun v : Fin n => v.val / d = t).card = (range d).card := by
    refine card_nbij' (fun v : Fin n => v.val % d)
      (fun s => if hs : s < d then ⟨t * d + s, by
        have : (t + 1) * d = t * d + d := by ring
        omega⟩ else ⟨0, hn⟩) ?_ ?_ ?_ ?_
    · intro v _
      rw [mem_coe, mem_range]
      exact Nat.mod_lt v.val (by omega)
    · intro s hs
      rw [mem_coe, mem_range] at hs
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp only [hs, ↓reduceDIte]
      rw [mul_comm t d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero]
    · intro v hv
      rw [mem_coe, mem_filter] at hv
      have hlt : v.val % d < d := Nat.mod_lt v.val (by omega)
      simp only [hlt, ↓reduceDIte]
      ext
      dsimp only
      rw [mul_comm t d, ← hv.right, Nat.div_add_mod]
    · intro s hs
      rw [mem_coe, mem_range] at hs
      simp only [hs, ↓reduceDIte]
      rw [mul_comm t d, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  rw [hbij, card_range]

private theorem totalDegree_block_and_sum_le {n k e d : ℕ} (he : 1 ≤ e) (c : ℕ)
    (B : Fin k → Finset (Fin n)) (hBcard : ∀ t : Fin k, (B t).card ≤ d) :
    (-C (c : ZMod (2 ^ e)) + ∑ t : Fin k, ∏ v ∈ B t, X v :
      MvPolynomial (Fin n) (ZMod (2 ^ e))).totalDegree ≤ d := by
  have : Fact (1 < 2 ^ e) := ⟨one_lt_pow₀ (by norm_num) (by omega)⟩
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_neg, totalDegree_C]
    exact Nat.zero_le d
  · refine totalDegree_finsetSum_le fun t _ => (totalDegree_finsetProd _ _).trans ?_
    calc ∑ v ∈ B t, (X v : MvPolynomial (Fin n) (ZMod (2 ^ e))).totalDegree
        = (B t).card := by simp [totalDegree_X]
      _ ≤ d := hBcard t

private theorem two_pow_dvd_single_bool_zeros {e d n : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d)
    (P : MvPolynomial (Fin n) (ZMod (2 ^ e))) (hPdeg : P.totalDegree ≤ d) :
    2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)) ∣
      (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  have hq_pos : 1 ≤ 2 ^ (e - 1) := pow_pos (by norm_num : 0 < 2) (e - 1)
  have h := two_pow_dvd_card_bool_common_zeros (n := n) (r := 1) (M := 2 ^ (e - 1) * d)
    (Nat.mul_pos hq_pos hd) (fun _ => e) (fun _ => d) (fun _ => he) (fun _ => P)
    (fun _ => hPdeg) (fun _ => le_rfl)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul,
    forall_const] using h

/-- Regime 1: when `⌈n / d⌉ ≤ 2 ^ e - 1`, `μ = 0` and `-m + ∑ block-AND` vanishes uniquely at
`trueⁿ`. -/
private theorem exists_bool_zeros_two_pow_small {e d n : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d)
    (hm_small : (n + d - 1) / d ≤ 2 ^ e - 1) :
    ∃ P : MvPolynomial (Fin n) (ZMod (2 ^ e)),
      P.totalDegree ≤ d ∧
      1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d) + 1) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  let q := 2 ^ (e - 1)
  let m := (n + d - 1) / d
  let μ := (n - (2 ^ e - 1) * d + q * d - 1) / (q * d)
  have hq_pos : 1 ≤ q := pow_pos (by norm_num : 0 < 2) (e - 1)
  have hμ_eq : (m - (2 ^ e - 1) + q - 1) / q = μ :=
    ceil_div_block_eq n d (2 ^ e - 1) q hd hq_pos
  have hμ0 : μ = 0 := by
    rw [← hμ_eq, Nat.sub_eq_zero_of_le hm_small, zero_add, Nat.div_eq_of_lt (by omega)]
  let B : Fin m → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
  have hBcard : ∀ t : Fin m, (B t).card ≤ d := fun t => Fin.card_filter_div_eq_le (by omega) t.val
  let P : MvPolynomial (Fin n) (ZMod (2 ^ e)) :=
    -C (m : ZMod (2 ^ e)) + ∑ t : Fin m, ∏ v ∈ B t, X v
  have hPdeg : P.totalDegree ≤ d := totalDegree_block_and_sum_le he m B hBcard
  have hsingle : (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0) = {fun _ => true} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    let cnt := (univ.filter fun t : Fin m => ∀ v ∈ B t, x v = true).card
    have hcnt_le : cnt ≤ m := by
      simpa only [cnt, card_univ, Fintype.card_fin] using
        card_filter_le (univ : Finset (Fin m)) (fun t => ∀ v ∈ B t, x v = true)
    have hPev : evalOnBool P x = ((cnt : ℕ) : ZMod (2 ^ e)) - (m : ZMod (2 ^ e)) := by
      simp only [P, evalOnBool, map_add, map_neg, eval_C, map_sum]
      rw [sub_eq_neg_add]
      congr 1
      dsimp only [cnt]
      rw [sum_congr rfl fun t _ => eval_block_and (R := ZMod (2 ^ e)) (B t) x,
        card_filter, Nat.cast_sum]
      refine sum_congr rfl fun t _ => by split_ifs <;> simp
    rw [hPev, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
    have h2epos : 0 < 2 ^ e := pow_pos (by norm_num) e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro hcnt
      have hall_t : ∀ t : Fin m, ∀ v ∈ B t, x v = true := by
        have hfilt : (univ.filter fun t : Fin m => ∀ v ∈ B t, x v = true) = univ :=
          Finset.eq_univ_of_card _ (by simpa [cnt] using hcnt)
        intro t
        have ht : t ∈ univ.filter fun t : Fin m => ∀ v ∈ B t, x v = true := by
          rw [hfilt]
          exact mem_univ t
        exact (mem_filter.mp ht).right
      funext v
      exact hall_t ⟨v.val / d, Nat.div_lt_add_sub_one_div v.isLt (by omega)⟩ v
        (mem_filter.mpr ⟨mem_univ v, rfl⟩)
    · rintro rfl
      simp [cnt]
  refine ⟨P, hPdeg, ?_, two_pow_dvd_single_bool_zeros he hd P hPdeg, ?_⟩
  · rw [hsingle, card_singleton]
  · change ¬ 2 ^ (μ + 1) ∣ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card
    rw [hsingle, card_singleton, hμ0]
    decide

/-- Regime 2: when `d = 1`, the linear polynomial `-c + ∑_v X v` has zero count
`± fleckSum (2 ^ e) n c`. -/
private theorem exists_bool_zeros_two_pow_deg_one {e n : ℕ} (he : 1 ≤ e) :
    ∃ P : MvPolynomial (Fin n) (ZMod (2 ^ e)),
      P.totalDegree ≤ 1 ∧
      1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      2 ^ ((n - (2 ^ e - 1) * 1 + 2 ^ (e - 1) * 1 - 1) / (2 ^ (e - 1) * 1)) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ ((n - (2 ^ e - 1) * 1 + 2 ^ (e - 1) * 1 - 1) / (2 ^ (e - 1) * 1) + 1) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (1 < 2 ^ e) := ⟨one_lt_pow₀ (by norm_num) (by omega)⟩
  let q := 2 ^ (e - 1)
  let μ := (n - (2 ^ e - 1) * 1 + q * 1 - 1) / (q * 1)
  have h2e : 2 * q = 2 ^ e := mul_pow_sub_one (by omega) 2
  obtain ⟨c, _, hc_ndvd⟩ := exists_fleckSum_not_prime_pow_succ_dvd (p := 2) (e := e) he n
  have hμ_n : (n - (2 ^ e - 1) + (2 - 1) * 2 ^ (e - 1) - 1) / ((2 - 1) * 2 ^ (e - 1)) = μ := by
    simp [μ, q]
  rw [hμ_n] at hc_ndvd
  let P : MvPolynomial (Fin n) (ZMod (2 ^ e)) := -C (c : ZMod (2 ^ e)) + ∑ v : Fin n, X v
  have hPdeg : P.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_neg, totalDegree_C]
      exact Nat.zero_le 1
    · refine totalDegree_finsetSum_le fun v _ => by rw [totalDegree_X]
  have hcard_abs :
      ((univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card : ℤ) =
        (if c % 2 = 0 then (1 : ℤ) else -1) * fleckSum (2 ^ e) n c := by
    have hev : ∀ x : Fin n → Bool,
        evalOnBool P x = 0 ↔ boolCubeWeight x % 2 ^ e = c % 2 ^ e := by
      intro x
      have hPev : evalOnBool P x =
          ((boolCubeWeight x : ℕ) : ZMod (2 ^ e)) - (c : ZMod (2 ^ e)) := by
        simp only [P, evalOnBool, map_add, map_neg, eval_C, map_sum, eval_X, boolPoint]
        rw [sub_eq_neg_add]
        congr 1
        rw [boolCubeWeight, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun v _ => by cases x v <;> simp
      rw [hPev, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
    have hfl_eq : (if c % 2 = 0 then (1 : ℤ) else -1) * fleckSum (2 ^ e) n c =
        ∑ w ∈ (range (n + 1)).filter (fun w => w % 2 ^ e = c % 2 ^ e), (n.choose w : ℤ) := by
      simp only [fleckSum, mul_sum]
      refine sum_congr rfl fun w hw => ?_
      have hwm : w % 2 ^ e = c % 2 ^ e := (mem_filter.mp hw).right
      have h2dvd : 2 ∣ 2 ^ e := ⟨q, h2e.symm⟩
      have hw2 : w % 2 = c % 2 := by
        rw [← Nat.mod_mod_of_dvd w h2dvd, ← Nat.mod_mod_of_dvd c h2dvd, hwm]
      rw [hw2]
      by_cases hc2 : c % 2 = 0 <;> simp [hc2]
    rw [hfl_eq, card_filter, Nat.cast_sum]
    have hfib := sum_fiberwise_of_maps_to
      (s := univ) (t := range (n + 1)) (g := fun x : Fin n → Bool => boolCubeWeight x)
      (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (boolCubeWeight_le x)))
      (fun x => ((if evalOnBool P x = 0 then 1 else 0 : ℕ) : ℤ))
    rw [← hfib]
    have hbyw : ∀ w ∈ range (n + 1),
        ∑ x ∈ univ.filter (fun x : Fin n → Bool => boolCubeWeight x = w),
          ((if evalOnBool P x = 0 then 1 else 0 : ℕ) : ℤ) =
        if w % 2 ^ e = c % 2 ^ e then (n.choose w : ℤ) else 0 := by
      intro w _
      by_cases hwm : w % 2 ^ e = c % 2 ^ e
      · rw [ite_eq_left hwm]
        have h1 : ∀ x ∈ univ.filter (fun x : Fin n → Bool => boolCubeWeight x = w),
            ((if evalOnBool P x = 0 then 1 else 0 : ℕ) : ℤ) = 1 := by
          intro x hx
          rw [ite_eq_left ((hev x).mpr (by rw [(mem_filter.mp hx).right, hwm]))]
          simp
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, card_filter_boolCubeWeight_eq]
      · rw [ite_eq_right hwm]
        refine sum_eq_zero fun x hx => ?_
        have hne : evalOnBool P x ≠ 0 := by
          intro hev0
          have hmod := (hev x).mp hev0
          rw [(mem_filter.mp hx).right] at hmod
          exact hwm hmod
        rw [ite_eq_right hne]
        simp
    rw [sum_congr rfl hbyw, ← sum_filter]
  have hndvd : ¬ 2 ^ (μ + 1) ∣
      (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
    intro hdvd
    have hZ : (2 : ℤ) ^ (μ + 1) ∣
        ((univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card : ℤ) := by
      exact_mod_cast hdvd
    rw [hcard_abs] at hZ
    have hfl_dvd : (2 : ℤ) ^ (μ + 1) ∣ fleckSum (2 ^ e) n c := by
      have hmul := dvd_mul_of_dvd_right hZ (if c % 2 = 0 then (1 : ℤ) else -1)
      have hsq : (if c % 2 = 0 then (1 : ℤ) else -1) *
          ((if c % 2 = 0 then (1 : ℤ) else -1) * fleckSum (2 ^ e) n c) =
          fleckSum (2 ^ e) n c := by split_ifs <;> ring
      rwa [hsq] at hmul
    exact hc_ndvd hfl_dvd
  have hpos : 1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card :=
    Nat.pos_of_ne_zero fun h0 => hndvd (h0 ▸ dvd_zero _)
  exact ⟨P, hPdeg, hpos, two_pow_dvd_single_bool_zeros he le_rfl P hPdeg, hndvd⟩

/-- Regime 3a: when `2 ≤ d`, `2 ^ e ≤ m`, the final block has size `r = 1`, and `2 ^ (e - 1) ∣ m`,
dropping the singleton last block leaves `1` free variable and `m - 1` full blocks of size `d`. -/
private theorem exists_bool_zeros_two_pow_drop_last {e d n : ℕ}
    (he : 1 ≤ e) (hd2 : 2 ≤ d)
    (hm_ge : 2 ^ e ≤ (n + d - 1) / d)
    (hr1 : n - ((n + d - 1) / d - 1) * d = 1)
    (hqm : 2 ^ (e - 1) ∣ (n + d - 1) / d) :
    ∃ P : MvPolynomial (Fin n) (ZMod (2 ^ e)),
      P.totalDegree ≤ d ∧
      1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d) + 1) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : 1 ≤ d := by omega
  let q := 2 ^ (e - 1)
  let m := (n + d - 1) / d
  let m' := m - 1
  let μ := (n - (2 ^ e - 1) * d + q * d - 1) / (q * d)
  let μ' := (m' - (2 ^ e - 1) + q - 1) / q
  change 2 ^ e ≤ m at hm_ge
  change n - m' * d = 1 at hr1
  change q ∣ m at hqm
  have hq_pos : 1 ≤ q := pow_pos (by norm_num : 0 < 2) (e - 1)
  have h2e : 2 * q = 2 ^ e := mul_pow_sub_one (by omega) 2
  have hμ_eq : (m - (2 ^ e - 1) + q - 1) / q = μ :=
    ceil_div_block_eq n d (2 ^ e - 1) q hd hq_pos
  have hn_gt : m' * d < n := by omega
  -- Since `q ∣ m`, dropping one block decreases the Fleck exponent by exactly `1`
  have hμ_rel : μ = μ' + 1 := by
    rcases hqm with ⟨q₀, hq₀⟩
    have hq₀_ge : 2 ≤ q₀ := by
      by_contra hlt
      have : q₀ ≤ 1 := by omega
      have : q * q₀ ≤ q := by nlinarith
      omega
    have hμ_val : μ = q₀ - 1 := by
      rw [← hμ_eq]
      have hnum : m - (2 ^ e - 1) + q - 1 = (q₀ - 1) * q := by
        have : (q₀ - 1) * q = q * q₀ - q := by
          rw [Nat.sub_mul, one_mul, mul_comm]
        omega
      rw [hnum, Nat.mul_div_left _ hq_pos]
    have hμ'_val : μ' = q₀ - 2 := by
      simp only [μ', m']
      have hnum : m - 1 - (2 ^ e - 1) + q - 1 = (q₀ - 2) * q + (q - 1) := by
        have hq0_sub : q₀ - 2 + 1 = q₀ - 1 := by omega
        have : (q₀ - 2) * q + q = (q₀ - 1) * q := by rw [← add_one_mul, hq0_sub]
        have : (q₀ - 1) * q = q * q₀ - q := by
          rw [Nat.sub_mul, one_mul, mul_comm]
        omega
      rw [hnum, mul_comm (q₀ - 2) q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (by omega), add_zero]
    omega
  obtain ⟨c, _, hc_ndvd⟩ := exists_fleckSum_not_prime_pow_succ_dvd (p := 2) (e := e) he m'
  have hμ'_eq : (m' - (2 ^ e - 1) + (2 - 1) * 2 ^ (e - 1) - 1) / ((2 - 1) * 2 ^ (e - 1)) = μ' := by
    simp [μ', q]
  rw [hμ'_eq] at hc_ndvd
  let B : Fin m' → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
  have hBcard : ∀ t : Fin m', (B t).card = d := fun t =>
    card_filter_div_eq_of_mul_le n d t.val hd
      ((Nat.mul_le_mul_right d t.isLt).trans (le_of_lt hn_gt))
  have hBdisj : ∀ t₁ t₂ : Fin m', t₁ ≠ t₂ → Disjoint (B t₁) (B t₂) := fun _ _ hne =>
    disjoint_filter_div_eq hne
  let P : MvPolynomial (Fin n) (ZMod (2 ^ e)) :=
    -C (c : ZMod (2 ^ e)) + ∑ t : Fin m', ∏ v ∈ B t, X v
  have hPdeg : P.totalDegree ≤ d := totalDegree_block_and_sum_le he c B fun t => le_of_eq (hBcard t)
  have hcov_card : (univ.biUnion B).card = m' * d := by
    rw [card_biUnion fun t₁ _ t₂ _ hne => hBdisj t₁ t₂ hne]
    simp [hBcard]
  have hfree : n - (univ.biUnion B).card = 1 := by
    rw [hcov_card]
    omega
  have hcount := card_block_and_zeros (q := 2 ^ e) c B hBdisj
  simp only [hfree, pow_one, hBcard] at hcount
  -- Expand `(2 ^ d + (X - 1)) ^ m'` and isolate the `j = 0` Fleck term
  have hpoly : ∏ _ : Fin m', (Polynomial.C ((2 : ℤ) ^ d - 1) + Polynomial.X) =
      ∑ j ∈ range (m' + 1),
        Polynomial.C ((m'.choose j : ℤ) * (2 : ℤ) ^ (d * j)) *
          (Polynomial.X - 1 : Polynomial ℤ) ^ (m' - j) := by
    have h1 : ∏ _ : Fin m', (Polynomial.C ((2 : ℤ) ^ d - 1) + Polynomial.X) =
        (Polynomial.C ((2 : ℤ) ^ d) + (Polynomial.X - 1)) ^ m' := by
      rw [prod_const, card_univ, Fintype.card_fin]
      congr 1
      rw [map_sub, map_one]
      ring
    rw [h1, add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_eq_natCast, Polynomial.C_pow, ← pow_mul]
    ring
  have hndvd_res : ¬ (2 : ℤ) ^ (μ' + 1) ∣
      polyResSum m' (2 ^ e) c
        (∏ _ : Fin m', (Polynomial.C ((2 : ℤ) ^ d - 1) + Polynomial.X)) := by
    rw [hpoly, map_sum, sum_range_succ']
    have hrest_dvd : (2 : ℤ) ^ (μ' + 1) ∣
        ∑ j ∈ range m',
          polyResSum m' (2 ^ e) c
            (Polynomial.C ((m'.choose (j + 1) : ℤ) * (2 : ℤ) ^ (d * (j + 1))) *
              (Polynomial.X - 1) ^ (m' - (j + 1))) := by
      refine Finset.dvd_sum fun j _ =>
        dvd_polyResSum_C_mul_X_sub_one_pow_of_fleck he (by omega) _ (by
          have h1 := ceil_div_le_sub_add m' (j + 1) (2 ^ e - 1) q hq_pos
          have h2 : 2 * (j + 1) ≤ d * (j + 1) := Nat.mul_le_mul_right (j + 1) hd2
          dsimp only [μ', q] at h1 ⊢
          omega)
    intro hall
    have h0_dvd : (2 : ℤ) ^ (μ' + 1) ∣
        polyResSum m' (2 ^ e) c
          (Polynomial.C ((m'.choose 0 : ℤ) * (2 : ℤ) ^ (d * 0)) *
            (Polynomial.X - 1) ^ (m' - 0)) :=
      (dvd_add_right hrest_dvd).mp hall
    exact hc_ndvd (dvd_fleckSum_of_dvd_polyResSum_zero_term h0_dvd)
  have hndvd : ¬ 2 ^ (μ + 1) ∣
      (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := fun hdvd => by
    have hZ : (2 : ℤ) ^ (μ + 1) ∣
        ((univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card : ℤ) := by
      exact_mod_cast hdvd
    have hexp_succ : μ + 1 = (μ' + 1) + 1 := by omega
    rw [hcount, hexp_succ, pow_succ'] at hZ
    exact hndvd_res ((mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hZ)
  have hpos : 1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card :=
    Nat.pos_of_ne_zero fun h0 => hndvd (h0 ▸ dvd_zero _)
  exact ⟨P, hPdeg, hpos, two_pow_dvd_single_bool_zeros he hd P hPdeg, hndvd⟩

/-- Expands `∏_{t < m} (C (2 ^ (B t).card - 1) + X)` around `X - 1` when `m - 1` blocks have
size `d` and the final block `tLast` has size `r`. -/
private theorem prod_C_two_pow_sub_one_add_X_eq {n m d r : ℕ} (hm_pos : 1 ≤ m)
    (B : Fin m → Finset (Fin n)) (tLast : Fin m)
    (hBcard_lt : ∀ t : Fin m, t ≠ tLast → (B t).card = d)
    (hBcard_last : (B tLast).card = r) :
    ∏ t : Fin m, (Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X) =
      (∑ j ∈ range m,
        Polynomial.C (((m - 1).choose j : ℤ) * (2 : ℤ) ^ (d * j)) *
          (Polynomial.X - 1 : Polynomial ℤ) ^ (m - j)) +
      ∑ j ∈ range m,
        Polynomial.C (((m - 1).choose j : ℤ) * (2 : ℤ) ^ (d * j + r)) *
          (Polynomial.X - 1 : Polynomial ℤ) ^ (m - 1 - j) := by
  have hsplit : ∏ t : Fin m, (Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X) =
      (Polynomial.C ((2 : ℤ) ^ d) + (Polynomial.X - 1)) ^ (m - 1) *
        (Polynomial.C ((2 : ℤ) ^ r) + (Polynomial.X - 1)) := by
    rw [← mul_prod_erase univ _ (mem_univ tLast), hBcard_last, mul_comm]
    congr 1
    · have hall : ∀ t ∈ univ.erase tLast,
          Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X =
            Polynomial.C ((2 : ℤ) ^ d) + (Polynomial.X - 1) := by
        intro t ht
        rw [hBcard_lt t (ne_of_mem_erase ht), map_sub, map_one]
        ring
      rw [prod_congr rfl hall, prod_const, card_erase_of_mem (mem_univ tLast), card_univ,
        Fintype.card_fin]
    · rw [map_sub, map_one]
      ring
  rw [hsplit, mul_add, add_pow, sum_mul, sum_mul, Nat.sub_add_cancel hm_pos, add_comm]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m - 1 := by
      have := mem_range.mp hj
      omega
    rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_eq_natCast, Polynomial.C_pow, ← pow_mul]
    have hsub_succ : m - 1 - j + 1 = m - j := by omega
    have hpow : (Polynomial.X - 1 : Polynomial ℤ) ^ (m - 1 - j) * (Polynomial.X - 1) =
        (Polynomial.X - 1) ^ (m - j) := by
      rw [← pow_succ, hsub_succ]
    calc Polynomial.C (2 : ℤ) ^ (d * j) * (Polynomial.X - 1) ^ (m - 1 - j) *
          ((m - 1).choose j : Polynomial ℤ) * (Polynomial.X - 1)
        = ((m - 1).choose j : Polynomial ℤ) * Polynomial.C (2 : ℤ) ^ (d * j) *
            ((Polynomial.X - 1) ^ (m - 1 - j) * (Polynomial.X - 1)) := by ring
      _ = _ := by rw [hpow]
  · refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.C_mul, pow_add, Polynomial.C_mul, Polynomial.C_pow,
      Polynomial.C_eq_natCast, Polynomial.C_pow, ← pow_mul, Polynomial.C_pow]
    ring

/-- Regime 3b: when `2 ≤ d`, `2 ^ e ≤ m`, and `(r ≥ 2 ∨ ¬ 2 ^ (e - 1) ∣ m)`, using all `m` blocks
(`m - 1` of size `d` plus one final block of size `r`) attains exact `2`-adic valuation `μ`. -/
private theorem exists_bool_zeros_two_pow_full_blocks {e d n : ℕ}
    (he : 1 ≤ e) (hd2 : 2 ≤ d)
    (hm_ge : 2 ^ e ≤ (n + d - 1) / d)
    (hndrop : ¬ (n - ((n + d - 1) / d - 1) * d = 1 ∧ 2 ^ (e - 1) ∣ (n + d - 1) / d)) :
    ∃ P : MvPolynomial (Fin n) (ZMod (2 ^ e)),
      P.totalDegree ≤ d ∧
      1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d) + 1) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : 1 ≤ d := by omega
  let q := 2 ^ (e - 1)
  let m := (n + d - 1) / d
  let r := n - (m - 1) * d
  let μ := (n - (2 ^ e - 1) * d + q * d - 1) / (q * d)
  have hq_pos : 1 ≤ q := pow_pos (by norm_num : 0 < 2) (e - 1)
  have h2e : 2 * q = 2 ^ e := mul_pow_sub_one (by omega) 2
  have hm_pos : 1 ≤ m := by
    have := pow_pos (by norm_num : 0 < 2) e
    omega
  have hn_gt : (m - 1) * d < n := by
    have h2 : (m - 1 + 1) * d ≤ n + d - 1 := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
    have h3 : (m - 1 + 1) * d = (m - 1) * d + d := by ring
    omega
  have hn_le : n ≤ m * d := by
    have hdiv : d * m + (n + d - 1) % d = n + d - 1 := Nat.div_add_mod (n + d - 1) d
    have hlt' : (n + d - 1) % d < d := Nat.mod_lt (n + d - 1) (by omega)
    have hcomm : d * m = m * d := mul_comm d m
    have hm0 : 0 ≤ m * d := Nat.zero_le _
    omega
  have hr1 : 1 ≤ r := by omega
  have hrd : r ≤ d := by
    have hmul : m * d = (m - 1) * d + d := by
      calc m * d = (m - 1 + 1) * d := by rw [Nat.sub_add_cancel hm_pos]
        _ = (m - 1) * d + d := by ring
    omega
  have hμ_eq : (m - (2 ^ e - 1) + q - 1) / q = μ :=
    ceil_div_block_eq n d (2 ^ e - 1) q hd hq_pos
  obtain ⟨c, _, hc_ndvd⟩ := exists_fleckSum_not_prime_pow_succ_dvd (p := 2) (e := e) he m
  have hμ_m : (m - (2 ^ e - 1) + (2 - 1) * 2 ^ (e - 1) - 1) / ((2 - 1) * 2 ^ (e - 1)) = μ := by
    simpa [q] using hμ_eq
  rw [hμ_m] at hc_ndvd
  -- Partition `Fin n` into `m - 1` blocks of size `d` and one final block `B tLast` of size `r`
  let B : Fin m → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
  have hBdisj : ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂) := fun _ _ hne =>
    disjoint_filter_div_eq hne
  have hBcard_lt : ∀ t : Fin m, t.val < m - 1 → (B t).card = d := fun t ht =>
    card_filter_div_eq_of_mul_le n d t.val hd ((Nat.mul_le_mul_right d ht).trans (by omega))
  let tLast : Fin m := ⟨m - 1, by omega⟩
  have hcov : univ.biUnion B = univ := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    exact ⟨⟨v.val / d, Nat.div_lt_add_sub_one_div v.isLt (by omega)⟩,
      mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
  have hBcard_ne : ∀ t : Fin m, t ≠ tLast → (B t).card = d := fun t hne => by
    have hlt : t.val < m - 1 := by
      have := t.isLt
      have hne' : t.val ≠ m - 1 := fun h => hne (Fin.ext h)
      omega
    exact hBcard_lt t hlt
  have hBcard_last : (B tLast).card = r := by
    have hsum : n = ∑ t : Fin m, (B t).card := by
      rw [← card_biUnion fun t₁ _ t₂ _ hne => hBdisj t₁ t₂ hne, hcov, card_univ, Fintype.card_fin]
    rw [← add_sum_erase univ _ (mem_univ tLast),
      sum_congr rfl fun t ht => hBcard_ne t (ne_of_mem_erase ht),
      sum_const, card_erase_of_mem (mem_univ tLast), card_univ, Fintype.card_fin, smul_eq_mul]
      at hsum
    omega
  have hBcard_le : ∀ t : Fin m, (B t).card ≤ d := fun t =>
    Fin.card_filter_div_eq_le (by omega) t.val
  let P : MvPolynomial (Fin n) (ZMod (2 ^ e)) :=
    -C (c : ZMod (2 ^ e)) + ∑ t : Fin m, ∏ v ∈ B t, X v
  have hPdeg : P.totalDegree ≤ d := totalDegree_block_and_sum_le he c B hBcard_le
  have hcount := card_block_and_zeros (q := 2 ^ e) c B hBdisj
  rw [hcov, card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul] at hcount
  -- Expand `(2 ^ d + (X - 1)) ^ (m - 1) * (2 ^ r + (X - 1))` around `X - 1`
  have hpoly := prod_C_two_pow_sub_one_add_X_eq hm_pos B tLast hBcard_ne hBcard_last
  -- Show all non-leading terms are divisible by `2 ^ (μ + 1)`, leaving the leading Fleck term
  have hndvd_res : ¬ (2 : ℤ) ^ (μ + 1) ∣
      polyResSum m (2 ^ e) c
        (∏ t : Fin m, (Polynomial.C ((2 : ℤ) ^ (B t).card - 1) + Polynomial.X)) := by
    rw [hpoly, map_add, map_sum, map_sum]
    have hsum1 :
        ∑ j ∈ range m,
          polyResSum m (2 ^ e) c
            (Polynomial.C (((m - 1).choose j : ℤ) * (2 : ℤ) ^ (d * j)) *
              (Polynomial.X - 1) ^ (m - j)) =
        (∑ j ∈ range (m - 1),
          polyResSum m (2 ^ e) c
            (Polynomial.C (((m - 1).choose (j + 1) : ℤ) * (2 : ℤ) ^ (d * (j + 1))) *
              (Polynomial.X - 1) ^ (m - (j + 1)))) +
          polyResSum m (2 ^ e) c
            (Polynomial.C (((m - 1).choose 0 : ℤ) * (2 : ℤ) ^ (d * 0)) *
              (Polynomial.X - 1) ^ (m - 0)) := by
      have hrg : range m = range ((m - 1) + 1) := by
        congr 1
        omega
      rw [hrg]
      exact sum_range_succ' _ (m - 1)
    rw [hsum1]
    have hdvd1 : (2 : ℤ) ^ (μ + 1) ∣
        ∑ j ∈ range (m - 1),
          polyResSum m (2 ^ e) c
            (Polynomial.C (((m - 1).choose (j + 1) : ℤ) * (2 : ℤ) ^ (d * (j + 1))) *
              (Polynomial.X - 1) ^ (m - (j + 1))) := by
      refine Finset.dvd_sum fun j _ =>
        dvd_polyResSum_C_mul_X_sub_one_pow_of_fleck he (by omega) _ (by
          have h1 := ceil_div_le_sub_add m (j + 1) (2 ^ e - 1) q hq_pos
          have h2 : 2 * (j + 1) ≤ d * (j + 1) := Nat.mul_le_mul_right (j + 1) hd2
          rw [← hμ_eq]
          dsimp only [q] at h1 ⊢
          omega)
    have hdvd2 : (2 : ℤ) ^ (μ + 1) ∣
        ∑ j ∈ range m,
          polyResSum m (2 ^ e) c
            (Polynomial.C (((m - 1).choose j : ℤ) * (2 : ℤ) ^ (d * j + r)) *
              (Polynomial.X - 1) ^ (m - 1 - j)) := by
      refine Finset.dvd_sum fun j _ =>
        dvd_polyResSum_C_mul_X_sub_one_pow_of_fleck he (by omega) _ ?_
      let μj := (m - 1 - j - (2 ^ e - 1) + q - 1) / q
      change μ + 1 ≤ d * j + r + μj
      by_cases hj0 : j = 0
      · subst hj0
        rw [mul_zero, zero_add]
        by_cases hr2 : 2 ≤ r
        · have h1 := ceil_div_le_sub_add m 1 (2 ^ e - 1) q hq_pos
          simp only [μj, Nat.sub_zero]
          omega
        · have hr_eq1 : r = 1 := by omega
          have hndvd_q : ¬ q ∣ m := fun hqm => hndrop ⟨hr_eq1, hqm⟩
          have hμ_same : μ = μj := by
            rw [← hμ_eq]
            simp only [μj, Nat.sub_zero]
            have hnum1 : m - (2 ^ e - 1) + q - 1 = m - q := by omega
            have hnum2 : m - 1 - (2 ^ e - 1) + q - 1 = m - q - 1 := by omega
            rw [hnum1, hnum2]
            have hmod_pos : 0 < (m - q) % q := by
              by_contra h0
              have h0' : (m - q) % q = 0 := by omega
              have hqd : q ∣ m - q := Nat.dvd_of_mod_eq_zero h0'
              exact hndvd_q (by
                have hm_rec : m = m - q + q := by omega
                rw [hm_rec]
                exact dvd_add hqd dvd_rfl)
            have hdiv := Nat.div_add_mod (m - q) q
            have hlt : (m - q) % q < q := Nat.mod_lt (m - q) hq_pos
            have hsub1 : m - q - 1 = q * ((m - q) / q) + ((m - q) % q - 1) := by omega
            have hdiv0 : ((m - q) % q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
            rw [hsub1, Nat.mul_add_div hq_pos, hdiv0, add_zero]
          omega
      · have hj1 : 1 ≤ j := by omega
        have h1 := ceil_div_le_sub_add m (j + 1) (2 ^ e - 1) q hq_pos
        have h2 : 2 * j ≤ d * j := Nat.mul_le_mul_right j hd2
        have hsub : m - (j + 1) = m - 1 - j := by omega
        rw [hsub] at h1
        omega
    intro hall
    have h0_dvd : (2 : ℤ) ^ (μ + 1) ∣
        polyResSum m (2 ^ e) c
          (Polynomial.C (((m - 1).choose 0 : ℤ) * (2 : ℤ) ^ (d * 0)) *
            (Polynomial.X - 1) ^ (m - 0)) :=
      (dvd_add_right hdvd1).mp ((dvd_add_left hdvd2).mp hall)
    exact hc_ndvd (dvd_fleckSum_of_dvd_polyResSum_zero_term h0_dvd)
  have hndvd : ¬ 2 ^ (μ + 1) ∣
      (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := fun hdvd =>
    hndvd_res (hcount ▸ (by exact_mod_cast hdvd))
  have hpos : 1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card :=
    Nat.pos_of_ne_zero fun h0 => hndvd (h0 ▸ dvd_zero _)
  exact ⟨P, hPdeg, hpos, two_pow_dvd_single_bool_zeros he hd P hPdeg, hndvd⟩

/-- **Unit-exact block-`AND` optimality of unsigned `ZMod (2 ^ e)` Boolean zero-count
divisibility:** attained with nonempty zero set and exact `2`-adic valuation
`(n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)` for all `e ≥ 1`, `d ≥ 1`, and
`n : ℕ`. -/
theorem exists_bool_zeros_two_pow_exact_valuation {e d : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d) (n : ℕ) :
    ∃ P : MvPolynomial (Fin n) (ZMod (2 ^ e)),
      P.totalDegree ≤ d ∧
      1 ≤ (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d)) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card ∧
      ¬ 2 ^ ((n - (2 ^ e - 1) * d + 2 ^ (e - 1) * d - 1) / (2 ^ (e - 1) * d) + 1) ∣
        (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card := by
  by_cases hm_small : (n + d - 1) / d ≤ 2 ^ e - 1
  · exact exists_bool_zeros_two_pow_small he hd hm_small
  · push Not at hm_small
    by_cases hd1 : d = 1
    · subst hd1
      exact exists_bool_zeros_two_pow_deg_one he
    · have hd2 : 2 ≤ d := by omega
      have hm_ge : 2 ^ e ≤ (n + d - 1) / d := by omega
      by_cases hdrop : n - ((n + d - 1) / d - 1) * d = 1 ∧ 2 ^ (e - 1) ∣ (n + d - 1) / d
      · exact exists_bool_zeros_two_pow_drop_last he hd2 hm_ge hdrop.left hdrop.right
      · exact exists_bool_zeros_two_pow_full_blocks he hd2 hm_ge hdrop

end Cslib.NumberTheory.BooleanAxKatz
