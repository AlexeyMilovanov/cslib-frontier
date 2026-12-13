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
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.LucasCarry
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Marshall–Ramage and McEliece All-Character Walsh `2`-Adic Divisibility

This module proves `2`-adic divisibility theorems on `{0, 1}ⁿ` for systems of polynomials over
mixed rings `ZMod (2 ^ e i)` and specializes to McEliece's binary Reed–Muller weight and
Walsh–Fourier divisibility with unit-exact attainment, strictly without `Real` or analytic imports:

* Integer indicator expansion `two_indicator_expansion` for modulo-`2` Boolean monomial sums with
  `2 ^ (𝒯.card - 1)` coefficient divisibility.
* Closed-form Walsh-character cube sum of a Boolean monomial (`sum_char_boolMonom`).
* All-character Walsh `2`-adic divisibility (`two_pow_dvd_charBoolZeroSum`) and unsigned
  common-zero count divisibility (`two_pow_dvd_card_bool_common_zeros`) over mixed `ZMod (2 ^ e i)`.
* McEliece's binary Reed–Muller weight and Walsh divisibility (`two_pow_dvd_polyWalshSum`) with
  exact `± 2 ^ ⌈n / d⌉` attainment by disjoint conjunctions (`exists_polyWalshSum_abs_eq_two_pow`).

## Main results

* `Cslib.NumberTheory.BooleanAxKatz.two_pow_dvd_charBoolZeroSum`
* `Cslib.NumberTheory.BooleanAxKatz.two_pow_dvd_card_bool_common_zeros`
* `Cslib.NumberTheory.BooleanAxKatz.two_pow_dvd_polyWalshSum`
* `Cslib.NumberTheory.BooleanAxKatz.exists_polyWalshSum_abs_eq_two_pow`

## Implementation notes

For `p = 2`, the cyclotomic ring collapses to `ℤ` (`ζ_2 = -1`), so the modulo-`2` indicator expands
directly in `ℤ` via `∏_{B ∈ oddSupp} (1 - 2 * boolMonom B x)`. For a monomial supported on `T`, the
Walsh sum over `{0, 1}ⁿ` contributes `2 ^ (n - T.card)` whenever `S ⊆ T`, complementing the
`2 ^ (𝒯.card - 1)` valuation from the indicator coefficients.

## References

* M. Marshall and G. Ramage, *Zeros of polynomials over finite principal ideal rings*, *Proc. Amer.
  Math. Soc.* **49** (1975), 35–38.
* R. J. McEliece, *Weight congruences for `p`-ary cyclic codes*, *Discrete Math.* **3** (1972),
  177–192.
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.BooleanAxKatz

open Finset MvPolynomial

/-! ### Modulo-`2` indicator expansion and Walsh monomial sums -/

private theorem neg_one_pow_eq_ite_odd (k : ℕ) :
    (-1 : ℤ) ^ k = if k % 2 = 1 then -1 else 1 := by
  rw [neg_one_pow_eq_ite]
  by_cases h : k % 2 = 0
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega)]

private theorem two_indicator_expansion {n : ℕ}
    (c₀ : ℕ) (supp : Finset (Finset (Fin n))) (b : Finset (Fin n) → ℕ) :
    ∃ coeff : Finset (Finset (Fin n)) → ℤ,
      (∀ 𝒯 ∈ supp.powerset, (2 : ℤ) ^ (𝒯.card - 1) ∣ coeff 𝒯) ∧
      ∀ x : Fin n → Bool,
        (if 2 ∣ c₀ + ∑ B ∈ supp, b B * boolMonom B x then (1 : ℤ) else 0) =
          ∑ 𝒯 ∈ supp.powerset, coeff 𝒯 * (boolMonom (𝒯.biUnion id) x : ℤ) := by
  classical
  let oddSupp := supp.filter (fun B => b B % 2 = 1)
  let sgn0 : ℤ := if c₀ % 2 = 0 then 1 else -1
  let coeff : Finset (Finset (Fin n)) → ℤ := fun 𝒯 =>
    if 𝒯 = ∅ then (if c₀ % 2 = 0 then 1 else 0)
    else if 𝒯 ⊆ oddSupp then sgn0 * -((-2 : ℤ) ^ (𝒯.card - 1))
    else 0
  refine ⟨coeff, ?_, ?_⟩
  · -- `2 ^ (𝒯.card - 1)` divides each expansion coefficient
    intro 𝒯 _
    by_cases h0 : 𝒯 = ∅
    · subst h0
      simp only [card_empty, Nat.zero_sub, pow_zero, one_dvd]
    · dsimp only [coeff]
      rw [ite_eq_right h0]
      split_ifs
      · refine dvd_mul_of_dvd_right (dvd_neg.mpr ?_) _
        have hpow : (-2 : ℤ) ^ (𝒯.card - 1) = (-1 : ℤ) ^ (𝒯.card - 1) * (2 : ℤ) ^ (𝒯.card - 1) := by
          rw [← mul_pow]
          norm_num
        rw [hpow]
        exact dvd_mul_left _ _
      · exact dvd_zero _
  · -- Pointwise identity via `∏_{B ∈ oddSupp} (1 - 2 * boolMonom B x) = (-1) ^ cnt`
    intro x
    let cnt := (oddSupp.filter (fun B => boolMonom B x = 1)).card
    have hpar : (2 ∣ c₀ + ∑ B ∈ supp, b B * boolMonom B x) ↔ (c₀ + cnt) % 2 = 0 := by
      have hsum_mod : (∑ B ∈ supp, b B * boolMonom B x) % 2 = cnt % 2 := by
        have h2 : ∑ B ∈ supp, b B * boolMonom B x ≡
            ∑ B ∈ supp, (if b B % 2 = 1 ∧ boolMonom B x = 1 then 1 else 0) [MOD 2] := by
          clear cnt oddSupp coeff
          induction supp using Finset.induction_on with
          | empty => rfl
          | insert B s hB ih =>
            rw [sum_insert hB, sum_insert hB]
            refine Nat.ModEq.add ?_ ih
            rcases boolMonom_eq_zero_or_one B x with h0 | h1
            · simp [h0, Nat.ModEq]
            · rw [h1, mul_one]
              by_cases hb : b B % 2 = 1
              · simp [hb, Nat.ModEq]
              · have hb0 : b B % 2 = 0 := by omega
                simp [hb0, Nat.ModEq]
        have h3 : ∑ B ∈ supp, (if b B % 2 = 1 ∧ boolMonom B x = 1 then 1 else 0) = cnt := by
          have hflt : (supp.filter (fun B => b B % 2 = 1 ∧ boolMonom B x = 1)).card = cnt := by
            simp only [cnt, oddSupp, filter_filter]
          rw [← hflt, card_filter]
        rw [← h3]
        exact h2
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hsum_mod, ← Nat.add_mod]
    have hprod_cnt : ∏ B ∈ oddSupp, (1 - 2 * (boolMonom B x : ℤ)) = (-1 : ℤ) ^ cnt := by
      have hterm : ∀ B ∈ oddSupp,
          (1 - 2 * (boolMonom B x : ℤ)) = if boolMonom B x = 1 then (-1 : ℤ) else 1 := by
        intro B _
        rcases boolMonom_eq_zero_or_one B x with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [prod_congr rfl hterm, prod_ite, prod_const, prod_const_one, mul_one]
    have hprod_exp : ∏ B ∈ oddSupp, (1 - 2 * (boolMonom B x : ℤ)) =
        1 + ∑ 𝒯 ∈ oddSupp.powerset.erase ∅,
          (-2 : ℤ) ^ 𝒯.card * (boolMonom (𝒯.biUnion id) x : ℤ) := by
      have hpa := Finset.prod_add (fun _ : Finset (Fin n) => (1 : ℤ))
        (fun B => (-2 : ℤ) * (boolMonom B x : ℤ)) oddSupp
      have hlhs : ∏ B ∈ oddSupp, (1 - 2 * (boolMonom B x : ℤ)) =
          ∏ B ∈ oddSupp, (1 + (-2 : ℤ) * (boolMonom B x : ℤ)) :=
        prod_congr rfl fun B _ => by ring
      rw [hlhs, hpa]
      have hbij : ∑ 𝒯 ∈ oddSupp.powerset,
          (∏ _ ∈ 𝒯, (1 : ℤ)) * ∏ B ∈ oddSupp \ 𝒯, (-2 : ℤ) * (boolMonom B x : ℤ) =
          ∑ 𝒯 ∈ oddSupp.powerset, (-2 : ℤ) ^ 𝒯.card * (boolMonom (𝒯.biUnion id) x : ℤ) := by
        refine sum_nbij' (fun 𝒯 => oddSupp \ 𝒯) (fun 𝒯 => oddSupp \ 𝒯)
          (fun _ _ => mem_powerset.mpr sdiff_subset)
          (fun _ _ => mem_powerset.mpr sdiff_subset)
          (fun _ h𝒯 => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h𝒯))
          (fun _ h𝒯 => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h𝒯)) ?_
        intro 𝒯 _
        have hbm : ∏ B ∈ oddSupp \ 𝒯, (boolMonom B x : ℤ) =
            (boolMonom ((oddSupp \ 𝒯).biUnion id) x : ℤ) :=
          prod_boolMonom_cast (oddSupp \ 𝒯) id x
        rw [prod_const_one, one_mul, prod_mul_distrib, prod_const, hbm]
      rw [hbij, ← insert_erase (empty_mem_powerset oddSupp), sum_insert (notMem_erase _ _)]
      simp [boolMonom_empty]
    have h2ind : 2 * (if (c₀ + cnt) % 2 = 0 then (1 : ℤ) else 0) =
        1 + sgn0 * (-1 : ℤ) ^ cnt := by
      rw [neg_one_pow_eq_ite]
      dsimp only [sgn0]
      by_cases hc0 : c₀ % 2 = 0 <;> by_cases hcnt : cnt % 2 = 0
      · rw [ite_eq_left (by omega), ite_eq_left hc0, ite_eq_left hcnt]
        norm_num
      · rw [ite_eq_right (by omega), ite_eq_left hc0, ite_eq_right hcnt]
        norm_num
      · rw [ite_eq_right (by omega), ite_eq_right hc0, ite_eq_left hcnt]
        norm_num
      · rw [ite_eq_left (by omega), ite_eq_right hc0, ite_eq_right hcnt]
        norm_num
    have hrhs_split :
        ∑ 𝒯 ∈ supp.powerset, coeff 𝒯 * (boolMonom (𝒯.biUnion id) x : ℤ) =
          (if c₀ % 2 = 0 then (1 : ℤ) else 0) +
            sgn0 * ∑ 𝒯 ∈ oddSupp.powerset.erase ∅,
              -((-2 : ℤ) ^ (𝒯.card - 1)) * (boolMonom (𝒯.biUnion id) x : ℤ) := by
      rw [← insert_erase (empty_mem_powerset supp), sum_insert (notMem_erase _ _)]
      have h0 : coeff ∅ * (boolMonom ((∅ : Finset (Finset (Fin n))).biUnion id) x : ℤ) =
          if c₀ % 2 = 0 then 1 else 0 := by
        simp [coeff, boolMonom_empty]
      rw [h0]
      congr 1
      have hsub : oddSupp.powerset.erase ∅ ⊆ supp.powerset.erase ∅ :=
        erase_subset_erase ∅ (powerset_mono.mpr (filter_subset _ _))
      rw [← sum_subset hsub]
      · rw [mul_sum]
        refine sum_congr rfl fun 𝒯 h𝒯 => ?_
        have hne : 𝒯 ≠ ∅ := ne_of_mem_erase h𝒯
        have hsub' : 𝒯 ⊆ oddSupp := mem_powerset.mp (mem_of_mem_erase h𝒯)
        dsimp only [coeff]
        rw [ite_eq_right hne, ite_eq_left hsub', mul_assoc]
      · intro 𝒯 h𝒯 hnot
        have hne : 𝒯 ≠ ∅ := ne_of_mem_erase h𝒯
        have hnsub : ¬ 𝒯 ⊆ oddSupp := fun hs =>
          hnot (mem_erase.mpr ⟨hne, mem_powerset.mpr hs⟩)
        dsimp only [coeff]
        rw [ite_eq_right hne, ite_eq_right hnsub, zero_mul]
    rw [if_congr hpar rfl rfl, hrhs_split]
    have hmul2 : 2 * ((if c₀ % 2 = 0 then (1 : ℤ) else 0) +
        sgn0 * ∑ 𝒯 ∈ oddSupp.powerset.erase ∅,
          -((-2 : ℤ) ^ (𝒯.card - 1)) * (boolMonom (𝒯.biUnion id) x : ℤ)) =
        1 + sgn0 * (-1 : ℤ) ^ cnt := by
      rw [← hprod_cnt, hprod_exp]
      have h2sum : 2 * (sgn0 * ∑ 𝒯 ∈ oddSupp.powerset.erase ∅,
            -((-2 : ℤ) ^ (𝒯.card - 1)) * (boolMonom (𝒯.biUnion id) x : ℤ)) =
          sgn0 * ∑ 𝒯 ∈ oddSupp.powerset.erase ∅,
            (-2 : ℤ) ^ 𝒯.card * (boolMonom (𝒯.biUnion id) x : ℤ) := by
        rw [mul_left_comm, mul_sum]
        congr 1
        refine sum_congr rfl fun 𝒯 h𝒯 => ?_
        have hpos : 1 ≤ 𝒯.card := card_pos.mpr (ne_empty_iff_nonempty.mp (ne_of_mem_erase h𝒯))
        have hpow : (-2 : ℤ) ^ 𝒯.card = (-2 : ℤ) * (-2 : ℤ) ^ (𝒯.card - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        rw [hpow]
        ring
      have h2c0 : 2 * (if c₀ % 2 = 0 then (1 : ℤ) else 0) = 1 + sgn0 := by
        dsimp only [sgn0]
        split_ifs <;> norm_num
      rw [mul_add, h2c0, h2sum]
      ring
    linarith

private theorem sum_char_boolMonom {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool,
      (if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) *
        (boolMonom T x : ℤ) =
    if S ⊆ T then (-1 : ℤ) ^ S.card * (2 : ℤ) ^ (n - T.card) else 0 := by
  have hterm : ∀ x : Fin n → Bool,
      (if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) *
        (boolMonom T x : ℤ) =
      ∏ v : Fin n,
        (if v ∈ S then (if x v = true then (-1 : ℤ) else 1) else 1) *
          (if v ∈ T then (if x v = true then 1 else 0) else 1) := by
    intro x
    rw [prod_mul_distrib]
    congr 1
    · rw [← neg_one_pow_eq_ite, ← prod_filter_mul_prod_filter_not univ (fun v => v ∈ S)]
      have hS_eq : univ.filter (fun v : Fin n => v ∈ S) = S := by
        ext v
        simp
      rw [hS_eq, prod_eq_one (fun v hv => ite_eq_right (mem_filter.mp hv).right), mul_one]
      have h1 : ∀ v ∈ S, (if v ∈ S then (if x v = true then (-1 : ℤ) else 1) else 1) =
          if x v = true then (-1 : ℤ) else 1 := fun v hv => ite_eq_left hv
      rw [prod_congr rfl h1, prod_ite, prod_const, prod_const_one, mul_one]
    · rw [← prod_filter_mul_prod_filter_not univ (fun v => v ∈ T)]
      have hT_eq : univ.filter (fun v : Fin n => v ∈ T) = T := by
        ext v
        simp
      rw [hT_eq, prod_eq_one (fun v hv => ite_eq_right (mem_filter.mp hv).right), mul_one]
      have h1 : ∀ v ∈ T, (if v ∈ T then (if x v = true then (1 : ℤ) else 0) else 1) =
          if x v = true then (1 : ℤ) else 0 := fun v hv => ite_eq_left hv
      rw [prod_congr rfl h1]
      by_cases h : ∀ v ∈ T, x v = true
      · rw [boolMonom, ite_eq_left h, Nat.cast_one]
        exact (prod_eq_one fun v hv => ite_eq_left (h v hv)).symm
      · rw [boolMonom, ite_eq_right h, Nat.cast_zero]
        push Not at h
        obtain ⟨v, hv, hxv⟩ := h
        exact (prod_eq_zero hv (ite_eq_right hxv)).symm
  simp_rw [hterm]
  have hps :
      ∏ v : Fin n, ∑ b : Bool,
        (if v ∈ S then (if b = true then (-1 : ℤ) else 1) else 1) *
          (if v ∈ T then (if b = true then 1 else 0) else 1) =
      ∑ x : Fin n → Bool, ∏ v : Fin n,
        (if v ∈ S then (if x v = true then (-1 : ℤ) else 1) else 1) *
          (if v ∈ T then (if x v = true then 1 else 0) else 1) :=
    Fintype.prod_sum (fun (v : Fin n) (b : Bool) =>
      (if v ∈ S then (if b = true then (-1 : ℤ) else 1) else 1) *
        (if v ∈ T then (if b = true then 1 else 0) else 1))
  rw [← hps]
  by_cases hST : S ⊆ T
  · rw [ite_eq_left hST]
    have hfac : ∀ v : Fin n,
        (∑ b : Bool,
          (if v ∈ S then (if b = true then (-1 : ℤ) else 1) else 1) *
            (if v ∈ T then (if b = true then 1 else 0) else 1)) =
        (if v ∈ S then (-1 : ℤ) else 1) * (if v ∉ T then (2 : ℤ) else 1) := by
      intro v
      simp only [Fintype.sum_bool]
      by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T
      · simp [hvS, hvT]
      · exact absurd (hST hvS) hvT
      · simp [hvS, hvT]
      · simp [hvS, hvT]
    rw [prod_congr rfl fun v _ => hfac v, prod_mul_distrib]
    congr 1
    · rw [prod_ite, prod_const, prod_const_one, mul_one]
      have : univ.filter (fun v : Fin n => v ∈ S) = S := by
        ext v
        simp
      rw [this]
    · rw [prod_ite, prod_const, prod_const_one, mul_one]
      have hcard : (univ.filter (fun v : Fin n => v ∉ T)).card = n - T.card := by
        have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := (· ∈ T))
        have h2 : univ.filter (fun v : Fin n => v ∈ T) = T := by
          ext v
          simp
        rw [h2, card_univ, Fintype.card_fin] at h1
        omega
      rw [hcard]
  · rw [ite_eq_right hST]
    rw [Finset.not_subset] at hST
    obtain ⟨v₀, hv₀S, hv₀T⟩ := hST
    refine prod_eq_zero (mem_univ v₀) ?_
    simp [hv₀S, hv₀T]

/-! ### Marshall–Ramage character/zero-count divisibility and McEliece Walsh theorem -/

/-- **All-character Walsh `2`-adic divisibility over mixed `ZMod (2 ^ e i)`:** for every `1 ≤ M`,
`1 ≤ e i`, `(P i).totalDegree ≤ d i`, `2 ^ (e i - 1) * d i ≤ M`, and every character
`S : Finset (Fin n)`, `(2 : ℤ) ^ ((n - ∑ i, (2 ^ e i - 1) * d i + M - 1) / M)` divides
`charBoolZeroSum P S`. -/
theorem two_pow_dvd_charBoolZeroSum {n r M : ℕ} (hM : 1 ≤ M)
    (e d : Fin r → ℕ) (he : ∀ i : Fin r, 1 ≤ e i)
    (P : ∀ i : Fin r, MvPolynomial (Fin n) (ZMod (2 ^ e i)))
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i)
    (hmax : ∀ i : Fin r, 2 ^ (e i - 1) * d i ≤ M) (S : Finset (Fin n)) :
    (2 : ℤ) ^ ((n - (∑ i : Fin r, (2 ^ e i - 1) * d i) + M - 1) / M) ∣
      charBoolZeroSum P S := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Step 1: Lucas carry reduction to `J := Σ i, Fin (e i)` modulo-`2` conditions
  choose b₀ supp b hsupp hzero using fun i => lucas_prime_pow_zero_iff (P i) (hdeg i)
  let J := Σ i : Fin r, Fin (e i)
  let δ : J → ℕ := fun j => 2 ^ j.snd.val * d j.fst
  have hδ_le : ∀ j : J, δ j ≤ M := fun j => by
    have hlt : j.snd.val ≤ e j.fst - 1 := by
      have := j.snd.isLt
      have := he j.fst
      omega
    exact (Nat.mul_le_mul_right (d j.fst) (Nat.pow_le_pow_right (by norm_num) hlt)).trans
      (hmax j.fst)
  have hsum_δ : ∑ j : J, δ j = ∑ i : Fin r, (2 ^ e i - 1) * d i := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    simp only [δ, ← sum_mul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range]
    zify [Nat.one_le_pow (e i) 2 (by norm_num)]
    have := mul_geom_sum (2 : ℤ) (e i)
    linarith
  -- Step 2: Expand each modulo-`2` indicator in `ℤ` and interchange with the character sum
  choose coeff hcdvd hceq using fun j : J =>
    two_indicator_expansion (b₀ j.fst j.snd) (supp j.fst j.snd) (b j.fst j.snd)
  have hchar_eq : charBoolZeroSum P S =
      ∑ x : Fin n → Bool,
        (if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) *
          ∏ j : J, (if 2 ∣ b₀ j.fst j.snd +
            ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x then (1 : ℤ) else 0) := by
    simp only [charBoolZeroSum]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    have hind : (∀ i : Fin r, evalOnBool (P i) x = 0) ↔
        ∀ j : J, 2 ∣ b₀ j.fst j.snd +
          ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x := by
      constructor
      · intro h j
        exact (hzero j.fst x).mp (h j.fst) j.snd
      · intro h i
        exact (hzero i x).mpr fun k => h ⟨i, k⟩
    by_cases hall : ∀ i : Fin r, evalOnBool (P i) x = 0
    · rw [ite_eq_left hall]
      exact (prod_eq_one fun j _ => ite_eq_left (hind.mp hall j)).symm
    · rw [ite_eq_right hall]
      have hnot : ¬ ∀ j : J, 2 ∣ b₀ j.fst j.snd +
          ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x := mt hind.mpr hall
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      exact (prod_eq_zero (mem_univ j₀) (ite_eq_right hj₀)).symm
  rw [hchar_eq]
  have hexpand : ∀ x : Fin n → Bool,
      (if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) *
        ∏ j : J, (if 2 ∣ b₀ j.fst j.snd +
          ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x then (1 : ℤ) else 0) =
      ∑ f ∈ Fintype.piFinset (fun j : J => (supp j.fst j.snd).powerset),
        (∏ j : J, coeff j (f j)) *
          ((if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1) *
            (boolMonom (univ.biUnion fun j : J => (f j).biUnion id) x : ℤ)) := by
    intro x
    simp_rw [hceq _ x]
    rw [Finset.prod_univ_sum]
    sum_ring [prod_mul_distrib, prod_boolMonom_cast]
  rw [sum_congr rfl fun x _ => hexpand x, sum_comm]
  -- Step 3: Combine `2 ^ (n - T.card)` from `sum_char_boolMonom` with `2 ^ ∑ ((f j).card - 1)`
  refine Finset.dvd_sum fun f hf => ?_
  rw [← mul_sum, sum_char_boolMonom]
  let T := univ.biUnion fun j : J => (f j).biUnion id
  have hTcard : T.card ≤ ∑ j : J, (f j).card * δ j := by
    calc T.card ≤ ∑ j : J, ((f j).biUnion id).card := card_biUnion_le
      _ ≤ ∑ j : J, (f j).card * δ j := by
        refine sum_le_sum fun j _ => ?_
        have hfj : f j ⊆ supp j.fst j.snd := mem_powerset.mp (Fintype.mem_piFinset.mp hf j)
        calc ((f j).biUnion id).card ≤ ∑ B ∈ f j, B.card := card_biUnion_le
          _ ≤ ∑ _ ∈ f j, δ j := sum_le_sum fun B hB => (hsupp j.fst j.snd B (hfj hB)).right
          _ = (f j).card * δ j := by simp
  have hval : (n - (∑ i : Fin r, (2 ^ e i - 1) * d i) + M - 1) / M ≤
      (n - T.card) + ∑ j : J, ((f j).card - 1) := by
    have hstep : ∀ j : J, (f j).card * δ j ≤ δ j + ((f j).card - 1) * M := by
      intro j
      have hc : (f j).card ≤ 1 + ((f j).card - 1) := by omega
      calc (f j).card * δ j
          ≤ (1 + ((f j).card - 1)) * δ j := Nat.mul_le_mul_right _ hc
        _ = δ j + ((f j).card - 1) * δ j := by ring
        _ ≤ δ j + ((f j).card - 1) * M :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (hδ_le j)) _
    have hsum := hTcard.trans (sum_le_sum fun j _ => hstep j)
    rw [sum_add_distrib, hsum_δ, ← sum_mul] at hsum
    have h1 : n - T.card ≤ (n - T.card) * M := Nat.le_mul_of_pos_right _ (by omega)
    have hsub : n - ∑ i : Fin r, (2 ^ e i - 1) * d i ≤
        ((n - T.card) + ∑ j : J, ((f j).card - 1)) * M := by
      rw [add_mul]
      omega
    exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
      have hcomm : M * ((n - T.card) + ∑ j : J, ((f j).card - 1)) =
          ((n - T.card) + ∑ j : J, ((f j).card - 1)) * M := mul_comm _ _
      omega)
  have hprod_dvd : (2 : ℤ) ^ (∑ j : J, ((f j).card - 1)) ∣ ∏ j : J, coeff j (f j) := by
    rw [← prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ =>
      hcdvd j (f j) (Fintype.mem_piFinset.mp hf j)
  have hchar_dvd : (2 : ℤ) ^ (n - T.card) ∣
      if S ⊆ T then (-1 : ℤ) ^ S.card * (2 : ℤ) ^ (n - T.card) else 0 := by
    split_ifs
    · exact dvd_mul_left _ _
    · exact dvd_zero _
  have hmul_dvd : (2 : ℤ) ^ ((n - T.card) + ∑ j : J, ((f j).card - 1)) ∣
      (∏ j : J, coeff j (f j)) *
        (if S ⊆ T then (-1 : ℤ) ^ S.card * (2 : ℤ) ^ (n - T.card) else 0) := by
    rw [pow_add, mul_comm ((2 : ℤ) ^ (n - T.card))]
    exact mul_dvd_mul hprod_dvd hchar_dvd
  exact (pow_dvd_pow (2 : ℤ) hval).trans hmul_dvd

/-- **Unsigned Boolean zero-count `2`-adic divisibility over mixed `ZMod (2 ^ e i)`** (after
Marshall–Ramage 1975): `2 ^ ((n - ∑ i, (2 ^ e i - 1) * d i + M - 1) / M)` divides the number of
Boolean common zeros of `P`. -/
theorem two_pow_dvd_card_bool_common_zeros {n r M : ℕ} (hM : 1 ≤ M)
    (e d : Fin r → ℕ) (he : ∀ i : Fin r, 1 ≤ e i)
    (P : ∀ i : Fin r, MvPolynomial (Fin n) (ZMod (2 ^ e i)))
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i)
    (hmax : ∀ i : Fin r, 2 ^ (e i - 1) * d i ≤ M) :
    2 ^ ((n - (∑ i : Fin r, (2 ^ e i - 1) * d i) + M - 1) / M) ∣
      (univ.filter fun x : Fin n → Bool => ∀ i : Fin r, evalOnBool (P i) x = 0).card := by
  have h := two_pow_dvd_charBoolZeroSum hM e d he P hdeg hmax ∅
  have hchar : charBoolZeroSum P ∅ =
      ((univ.filter fun x : Fin n → Bool => ∀ i : Fin r, evalOnBool (P i) x = 0).card : ℤ) := by
    simp only [charBoolZeroSum, filter_empty, card_empty, Nat.zero_mod, ↓reduceIte, one_mul,
      card_filter, Nat.cast_sum]
    refine sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hchar] at h
  exact Int.ofNat_dvd.mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h)

/-- **McEliece's binary Reed–Muller weight and all-character Walsh divisibility (1972):** for every
`P : MvPolynomial (Fin n) (ZMod 2)` with `P.totalDegree ≤ d` (`1 ≤ d`), `2 ^ ((n + d - 1) / d - 1)`
divides the Hamming weight of `P` and `(2 : ℤ) ^ ((n + d - 1) / d)` divides `polyWalshSum P S` for
every `S`. -/
theorem two_pow_dvd_polyWalshSum {n d : ℕ} (hd : 1 ≤ d)
    (P : MvPolynomial (Fin n) (ZMod 2)) (hdeg : P.totalDegree ≤ d) (S : Finset (Fin n)) :
    2 ^ ((n + d - 1) / d - 1) ∣ (univ.filter fun x : Fin n → Bool => evalOnBool P x ≠ 0).card ∧
      (2 : ℤ) ^ ((n + d - 1) / d) ∣ polyWalshSum P S := by
  have hexp_sub : (n - d + d - 1) / d = (n + d - 1) / d - 1 := by
    by_cases hnd : n ≤ d
    · rw [Nat.sub_eq_zero_of_le hnd, zero_add, Nat.div_eq_of_lt (by omega)]
      have hle : (n + d - 1) / d ≤ 1 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
      omega
    · have hrew : n + d - 1 = (n - d + d - 1) + d := by omega
      rw [hrew, Nat.add_div_right _ (by omega), Nat.add_sub_cancel]
  have hzero := two_pow_dvd_card_bool_common_zeros (n := n) (r := 1) (M := d) hd
    (fun _ => 1) (fun _ => d) (fun _ => le_rfl) (fun _ => P) (fun _ => hdeg) (fun _ => by simp)
  have h2sub : 2 ^ 1 - 1 = 1 := by norm_num
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul, h2sub,
    forall_const, hexp_sub] at hzero
  have hzero_div : (0 + d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
  constructor
  · -- Weight divisibility from `#{P = 0} + #{P ≠ 0} = 2 ^ n`
    have hsum_card : (univ.filter fun x : Fin n → Bool => evalOnBool P x = 0).card +
        (univ.filter fun x : Fin n → Bool => evalOnBool P x ≠ 0).card = 2 ^ n := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
        (p := fun x => evalOnBool P x = 0)
      simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
    have hle_n : (n + d - 1) / d - 1 ≤ n := by
      have h1 : (n + d - 1) / d ≤ n := by
        by_cases hn0 : n = 0
        · subst hn0
          rw [hzero_div]
        · exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
            have : 1 * n ≤ d * n := Nat.mul_le_mul_right n hd
            omega)
      omega
    have h2n : 2 ^ ((n + d - 1) / d - 1) ∣ 2 ^ n := pow_dvd_pow 2 hle_n
    rw [← hsum_card] at h2n
    exact (Nat.dvd_add_right hzero).mp h2n
  · -- Walsh sum divisibility from `polyWalshSum P S = 2 * charBoolZeroSum P S - ∑ (-1)^#(S ∩ x)`
    by_cases hn0 : n = 0
    · subst hn0
      rw [hzero_div, pow_zero]
      exact one_dvd _
    · have hpos : 1 ≤ (n + d - 1) / d :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hchar := two_pow_dvd_charBoolZeroSum (n := n) (r := 1) (M := d) hd
        (fun _ => 1) (fun _ => d) (fun _ => le_rfl) (fun _ => P) (fun _ => hdeg)
        (fun _ => by simp) S
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul,
        h2sub, hexp_sub] at hchar
      have hwalsh : polyWalshSum P S =
          2 * charBoolZeroSum (m := fun _ : Fin 1 => 2) (fun _ => P) S -
            ∑ x : Fin n → Bool,
              if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1 := by
        simp only [polyWalshSum, charBoolZeroSum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        have hpar : (S.filter fun v => x v = true).card % 2 = 0 ∨
            (S.filter fun v => x v = true).card % 2 = 1 := by omega
        by_cases hP : evalOnBool P x = 0 <;> rcases hpar with hev | hodd
        · simp [hP, hev]
        · simp [hP, hodd]
        · simp [hP, hev]
        · simp [hP, hodd]
      rw [hwalsh]
      have hterm1 : (2 : ℤ) ^ ((n + d - 1) / d) ∣
          2 * charBoolZeroSum (m := fun _ : Fin 1 => 2) (fun _ => P) S := by
        have hpow : (2 : ℤ) ^ ((n + d - 1) / d) = 2 * (2 : ℤ) ^ ((n + d - 1) / d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        rw [hpow]
        exact mul_dvd_mul_left 2 hchar
      have hterm2 : (2 : ℤ) ^ ((n + d - 1) / d) ∣
          ∑ x : Fin n → Bool,
            if (S.filter fun v => x v = true).card % 2 = 0 then (1 : ℤ) else -1 := by
        have hchar_sum := sum_char_boolMonom S ∅
        simp only [boolMonom_empty, Nat.cast_one, mul_one, card_empty, Nat.sub_zero,
          subset_empty] at hchar_sum
        rw [hchar_sum]
        by_cases hS : S = ∅
        · rw [ite_eq_left hS, hS, card_empty, pow_zero, one_mul]
          have hle_n : (n + d - 1) / d ≤ n :=
            (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
              have : 1 * n ≤ d * n := Nat.mul_le_mul_right n hd
              omega)
          exact pow_dvd_pow (2 : ℤ) hle_n
        · rw [ite_eq_right hS]
          exact dvd_zero _
      exact dvd_sub hterm1 hterm2

/-- **Unit-exact attainment of McEliece Walsh divisibility:** for all `n : ℕ` and `d ≥ 1`, a sum of
disjoint conjunctions of size at most `d` attains `(polyWalshSum P univ).natAbs = 2 ^ ⌈n / d⌉`. -/
theorem exists_polyWalshSum_abs_eq_two_pow (n d : ℕ) (hd : 1 ≤ d) :
    ∃ P : MvPolynomial (Fin n) (ZMod 2),
      P.totalDegree ≤ d ∧ (polyWalshSum P univ).natAbs = 2 ^ ((n + d - 1) / d) := by
  classical
  let m := (n + d - 1) / d
  let B : Fin m → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
  have hBcard : ∀ t : Fin m, (B t).card ≤ d := fun t => Fin.card_filter_div_eq_le (by omega) t.val
  have hBdisj : ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂) := fun _ _ hne =>
    disjoint_filter_div_eq hne
  have hBcov : ∀ v : Fin n, ∃ t : Fin m, v ∈ B t := fun v =>
    ⟨⟨v.val / d, Nat.div_lt_add_sub_one_div v.isLt (by omega)⟩, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
  have hBne : ∀ t : Fin m, (B t).Nonempty := fun t => nonempty_filter_div_eq hd t
  let P : MvPolynomial (Fin n) (ZMod 2) := ∑ t : Fin m, ∏ v ∈ B t, X v
  have hPdeg : P.totalDegree ≤ d := by
    refine totalDegree_finsetSum_le fun t _ => (totalDegree_finsetProd _ _).trans ?_
    calc ∑ v ∈ B t, (X v : MvPolynomial (Fin n) (ZMod 2)).totalDegree
        = (B t).card := by simp [totalDegree_X]
      _ ≤ d := hBcard t
  -- Factor `polyWalshSum P univ` as a product over the `m` disjoint blocks `B t`
  let equiv := partitionBoolEquiv B hBdisj hBcov
  have hfactor : polyWalshSum P univ =
      ∏ t : Fin m, ∑ g : {v : Fin n // v ∈ B t} → Bool,
        (-1 : ℤ) ^ ((if ∀ v : {v : Fin n // v ∈ B t}, g v = true then 1 else 0) +
          (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card) := by
    rw [Fintype.prod_sum]
    simp only [polyWalshSum]
    refine sum_nbij' equiv equiv.symm (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun x _ => equiv.left_inv x) (fun f _ => equiv.right_inv f) ?_
    intro x _
    rw [prod_pow_eq_pow_sum]
    have hPne : evalOnBool P x ≠ 0 ↔
        (∑ t : Fin m, if ∀ v : {v : Fin n // v ∈ B t}, equiv x t v = true then 1 else 0) % 2 =
          1 := by
      have hPev : evalOnBool P x =
          ((∑ t : Fin m, if ∀ v : {v : Fin n // v ∈ B t}, equiv x t v = true then 1 else 0 : ℕ) :
            ZMod 2) := by
        simp only [P, evalOnBool, map_sum, Nat.cast_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [eval_block_and (R := ZMod 2) (B t) x]
        have hiff : (∀ v ∈ B t, x v = true) ↔
            ∀ v : {v : Fin n // v ∈ B t}, equiv x t v = true :=
          ⟨fun h ⟨v, hv⟩ => h v hv, fun h v hv => h ⟨v, hv⟩⟩
        rw [if_congr hiff rfl rfl]
        split_ifs <;> simp
      rw [hPev, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
      omega
    have hwt_eq : (univ.filter fun v : Fin n => x v = true).card =
        ∑ t : Fin m, (univ.filter fun v : {v : Fin n // v ∈ B t} => equiv x t v = true).card := by
      have huniv : (univ : Finset (Fin n)) = univ.biUnion B := by
        ext v
        simp only [mem_univ, mem_biUnion, true_and, true_iff]
        exact hBcov v
      conv_lhs => rw [huniv, filter_biUnion]
      rw [card_biUnion fun t₁ _ t₂ _ hne =>
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hBdisj t₁ t₂ hne)]
      refine sum_congr rfl fun t _ => ?_
      refine card_nbij'
        (fun v => if h : v ∈ B t then ⟨v, h⟩ else ⟨(hBne t).choose, (hBne t).choose_spec⟩)
        (fun v => v.val) ?_ ?_ ?_ ?_
      · intro v hv
        rw [mem_coe, mem_filter] at hv ⊢
        simp [equiv, partitionBoolEquiv, hv.left, hv.right]
      · intro v hv
        rw [mem_coe, mem_filter] at hv ⊢
        exact ⟨v.property, hv.right⟩
      · intro v hv
        rw [mem_coe, mem_filter] at hv
        simp [hv.left]
      · intro v _
        simp [v.property]
    rw [sum_add_distrib, ← hwt_eq, neg_one_pow_eq_ite_odd]
    have hdec : decide (evalOnBool P x ≠ 0) =
        decide ((∑ t : Fin m,
          if ∀ v : {v : Fin n // v ∈ B t}, equiv x t v = true then 1 else 0) % 2 = 1) := by
      simp [hPne]
    rw [hdec]
    have hwalsh_bit : ∀ a b : ℕ,
        (if decide (a % 2 = 1) != decide (b % 2 = 1) then (-1 : ℤ) else 1) =
          if (a + b) % 2 = 1 then -1 else 1 := fun a b => by
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        rw [Nat.add_mod, ha, hb] <;> decide
    exact hwalsh_bit _ _
  -- Each nonempty block contributes a Walsh factor of magnitude `2`
  have hfac_abs : ∀ t : Fin m,
      (∑ g : {v : Fin n // v ∈ B t} → Bool,
        (-1 : ℤ) ^ ((if ∀ v : {v : Fin n // v ∈ B t}, g v = true then 1 else 0) +
          (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card)).natAbs = 2 := by
    intro t
    have htotal := sum_neg_one_pow_card_eq_zero (hBne t)
    have hdiff :
        (∑ g : {v : Fin n // v ∈ B t} → Bool,
          (-1 : ℤ) ^ ((if ∀ v : {v : Fin n // v ∈ B t}, g v = true then 1 else 0) +
            (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card)) -
        (∑ g : {v : Fin n // v ∈ B t} → Bool,
          (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ B t} => g v = true).card) =
        -2 * (-1 : ℤ) ^ (B t).card := by
      rw [← sum_sub_distrib, sum_eq_single (fun _ => true)]
      · have hfilt : (univ.filter fun _ : {v : Fin n // v ∈ B t} => (true : Bool) = true).card =
            (B t).card := by simp
        rw [ite_eq_left (fun _ => rfl), hfilt, pow_add, pow_one]
        ring
      · intro g _ hne
        have hnot : ¬ ∀ v : {v : Fin n // v ∈ B t}, g v = true := fun h => hne (funext h)
        rw [ite_eq_right hnot, zero_add, sub_self]
      · intro hnot
        exact absurd (mem_univ _) hnot
    rw [htotal, sub_zero] at hdiff
    rw [hdiff, Int.natAbs_mul, Int.natAbs_pow]
    norm_num
  refine ⟨P, hPdeg, ?_⟩
  rw [hfactor, Int.natAbs_prod, prod_congr rfl fun t _ => hfac_abs t, prod_const, card_univ,
    Fintype.card_fin]

end Cslib.NumberTheory.BooleanAxKatz
