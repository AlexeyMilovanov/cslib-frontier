/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.Process
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The main lemma (Lemma 3.1) of Impagliazzo, Paturi and Saks

This module proves the main lemma (Lemma 3.1) of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997]: let `f i` (`i < m`) be functions with
orientations and supports `S i` with total support size `Σ |S i| ≤ n k` (`k ≥ 1`). Then a partial
assignment leaves at least `n / (4k² + 2)` variables free such that afterwards every `f i` depends
on at most one free variable (`AtMostOneFree`).

Compared with the original, the integer `k ≥ δ` replaces `δ` and `L = 2k`; instead of Jensen's
inequality the proof uses a tangent estimate (the summand `e · 2k(1 + 4k²)(δ_x − k)² ≥ 0`). Step 3
of the process fixes, for every nonconstant gate, all free support variables except the largest
one (`dropped`). The averaging over the weighted outcomes is `expected_finalFree`.

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.AtMostOneFree`: after a restriction, a function
  depends on at most one free variable.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.main_lemma`: Lemma 3.1.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.main_lemma_rel`: Lemma 3.1 relative to a subcube.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.exists_restriction_dependsOn_atMostOne`:
  Lemma 3.1 for partial assignments and `restrictFn`.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 3, Lemma 3.1, and Section 5][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString

open Finset

variable {n m : ℕ}

/-- On the subcube `(ρ, F)`, the function `f` depends only on the variables of some `T` with
`|T| ≤ 1`. -/
@[expose] def AtMostOneFree (f : BitString n → Bool) (ρ : BitString n)
    (F : Finset (Fin n)) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ 1 ∧
    ∀ α α', AgreesOff F ρ α → AgreesOff F ρ α' → (∀ x ∈ T, α x = α' x) → f α = f α'

section Weights

variable (S : Fin m → Finset (Fin n)) (L : ℕ)

private theorem sum_lotsOf (y : Fin n) : ∑ o ∈ lotsOf S y,
    lotWeight L o = 1 + L * (gatesOf S y).card := by
  rw [lotsOf, sum_insert (by simp), sum_map]
  simp [lotWeight, mul_comm]

private theorem sum_prod_lotWeight : ∑ t ∈ Fintype.piFinset (lotsOf S), ∏ y,
    lotWeight L (t y) = ∏ y, (1 + L * (gatesOf S y).card) := by
  rw [← prod_univ_sum]
  exact prod_congr rfl (fun y _ => sum_lotsOf S L y)

private theorem sum_prod_lotWeight_none (x : Fin n) :
    ∑ t ∈ Fintype.piFinset (lotsOf S), (∏ y, lotWeight L (t y)) * (if t x = none then 1 else 0)
      = ∏ y ∈ univ.erase x, (1 + L * (gatesOf S y).card) := by
  let G : Fin n → Option (Fin m) → ℕ := fun y o =>
    if y = x then (if o = none then lotWeight L o else 0) else lotWeight L o
  have e1 : ∀ t : Lots n m,
      (∏ y, lotWeight L (t y)) * (if t x = none then 1 else 0) = ∏ y, G y (t y) := by
    intro t
    by_cases ht : t x = none
    · rw [ite_eq_left ht, mul_one]
      apply prod_congr rfl
      intro y _
      by_cases hy : y = x
      · subst hy
        simp [G, ht]
      · simp [G, hy]
    · rw [ite_eq_right ht, mul_zero]
      symm
      apply prod_eq_zero (mem_univ x)
      simp [G, ht]
  rw [sum_congr rfl (fun t _ => e1 t), ← prod_univ_sum, ← mul_prod_erase univ _ (mem_univ x)]
  have h1 : ∑ o ∈ lotsOf S x, G x o = 1 := by
    simp only [G, ite_true]
    rw [sum_ite_eq' (lotsOf S x) none (fun o => lotWeight L o)]
    simp [lotsOf, lotWeight]
  rw [h1, one_mul]
  apply prod_congr rfl
  intro y hy
  have hyx : y ≠ x := ne_of_mem_erase hy
  simp only [G, hyx, ite_false]
  exact sum_lotsOf S L y

private theorem sum_outcomes (g : Lots n m → ℕ) :
    ∑ ω ∈ outcomes S, g ω.1 =
      Fintype.card (Fin m → Choice n) * ∑ t ∈ Fintype.piFinset (lotsOf S), g t := by
  rw [outcomes, sum_product, mul_sum]
  apply sum_congr rfl
  intro t _
  simp

/-- The total weight and the weight of "`x` is free": `(1 + L δ_x) · e_x = W`. -/
private theorem weight_free (x : Fin n) :
    (1 + L * (gatesOf S x).card) * ∑ ω ∈ outcomes S, weight L ω * (if ω.1 x = none then 1 else 0)
      = ∑ ω ∈ outcomes S, weight L ω := by
  have e1 : ∑ ω ∈ outcomes S, weight L ω * (if ω.1 x = none then 1 else 0)
      = Fintype.card (Fin m → Choice n) * ∏ y ∈ univ.erase x, (1 + L * (gatesOf S y).card) := by
    exact (sum_outcomes S (fun t : Lots n m => (∏ y,
        lotWeight L (t y)) * (if t x = none then 1 else 0))).trans
      (by rw [sum_prod_lotWeight_none])
  have e2 : ∑ ω ∈ outcomes S, weight L ω = Fintype.card (Fin m → Choice n) * ∏ y,
      (1 + L * (gatesOf S y).card) := by
    exact (sum_outcomes S (fun t : Lots n m => ∏ y,
        lotWeight L (t y))).trans (by rw [sum_prod_lotWeight])
  rw [e1, e2, ← mul_prod_erase univ _ (mem_univ x)]
  ring

end Weights

section FinalFree

variable (S : Fin m → Finset (Fin n)) (L : ℕ) (f : Fin m → BitString n → Bool)
    (β : Fin m → BitString n)

/-- Step 3: for a nonconstant gate `h`, all free support variables except the largest one. -/
@[expose] def dropped (ω : Outcome n m) (h : Fin m) : Finset (Fin n) :=
  (freeSet ω.1 ∩ S h).filter (fun x => ∃ y ∈ freeSet ω.1 ∩ S h, x < y)

/-- `x` is dropped for gate `h` when it is a free support variable of `h` below another one. -/
theorem mem_dropped {ω : Outcome n m} {h : Fin m} {x : Fin n} :
    x ∈ dropped S ω h ↔ x ∈ freeSet ω.1 ∩ S h ∧ ∃ y ∈ freeSet ω.1 ∩ S h, x < y :=
  mem_filter

open scoped Classical in
/-- The variables that remain free at the end. -/
@[expose] noncomputable def finalFree (ω : Outcome n m) : Finset (Fin n) :=
  freeSet ω.1 \ (univ.filter (fun h => NonConst f β ω h)).biUnion (dropped S ω)

open scoped Classical in
/-- `x` remains free at the end when it is free after step 2 and no nonconstant gate drops it. -/
theorem mem_finalFree {ω : Outcome n m} {x : Fin n} :
    x ∈ finalFree S f β ω ↔ x ∈ freeSet ω.1 ∧ ∀ h, NonConst f β ω h → x ∉ dropped S ω h := by
  simp [finalFree]

/-- The finally free variables are free after step 2. -/
theorem finalFree_subset (ω : Outcome n m) : finalFree S f β ω ⊆ freeSet ω.1 := sdiff_subset

/-- Every outcome has positive weight when `L ≥ 1`. -/
theorem weight_pos {L : ℕ} (hL : 1 ≤ L) (ω : Outcome n m) : 0 < weight L ω := by
  apply prod_pos
  intro x _
  cases ω.1 x <;> simp [lotWeight]
  omega

private theorem card_dropped (ω : Outcome n m)
    (h : Fin m) : (dropped S ω h).card ≤ freeSupport S ω.1 h - 1 := by
  unfold dropped freeSupport
  set V := freeSet ω.1 ∩ S h
  rcases V.eq_empty_or_nonempty with hV | hV
  · rw [hV]
    simp
  · have hmax : V.max' hV ∉ V.filter (fun x => ∃ y ∈ V, x < y) := by
      intro hm
      obtain ⟨y, hy, hlt⟩ := (mem_filter.1 hm).2
      exact absurd (le_max' V y hy) (not_le.2 hlt)
    have : (V.filter (fun x => ∃ y ∈ V, x < y)) ⊆ V.erase (V.max' hV) := by
      intro x hx
      exact mem_erase.2 ⟨fun e => hmax (e ▸ hx), (mem_filter.1 hx).1⟩
    calc _ ≤ (V.erase (V.max' hV)).card := card_le_card this
      _ = V.card - 1 := card_erase_of_mem (max'_mem V hV)

open scoped Classical in
private theorem card_freeSet_le (ω : Outcome n m) :
    (freeSet ω.1).card ≤ (finalFree S f β ω).card +
      ∑ h, (if NonConst f β ω h then 1 else 0) * (freeSupport S ω.1 h - 1) := by
  unfold finalFree
  calc (freeSet ω.1).card ≤
      (freeSet ω.1 \ (univ.filter (fun h => NonConst f β ω h)).biUnion (dropped S ω)).card
        + ((univ.filter (fun h => NonConst f β ω h)).biUnion (dropped S ω)).card :=
            card_le_card_sdiff_add_card
    _ ≤ _ := by
        apply Nat.add_le_add_left
        calc _ ≤ ∑ h ∈ univ.filter (fun h => NonConst f β ω h),
            (dropped S ω h).card := card_biUnion_le
          _ ≤ ∑ h ∈ univ.filter (fun h => NonConst f β ω h), (freeSupport S ω.1 h - 1) :=
              sum_le_sum (fun h _ => card_dropped S ω h)
          _ = ∑ h, (if NonConst f β ω h then 1 else 0) * (freeSupport S ω.1 h - 1) := by
              rw [sum_filter]
              apply sum_congr rfl
              intro h _
              split_ifs <;> simp

/-- After step 3, every function depends on at most one finally free variable. -/
theorem atMostOneFree_finalFree (hS : ∀ i α α', (∀ x ∈ S i, α x = α' x) → f i α = f i α')
    (ω : Outcome n m) (h : Fin m) :
    AtMostOneFree (f h) (assignment β ω.1 ω.2) (finalFree S f β ω) := by
  classical
  have hsub : finalFree S f β ω ⊆ freeSet ω.1 := finalFree_subset S f β ω
  have herw : ∀ α, AgreesOff (finalFree S f β ω) (assignment β ω.1 ω.2) α →
      AgreesOff (freeSet ω.1) (assignment β ω.1 ω.2) α :=
    fun α hα x hx => hα x (fun h' => hx (hsub h'))
  by_cases hc : NonConst f β ω h
  · refine ⟨(freeSet ω.1 ∩ S h) \ dropped S ω h, ?_, ?_⟩
    · -- at most one element: all but the largest are dropped
      apply card_le_one.2
      intro a ha b hb
      obtain ⟨ha1, ha2⟩ := mem_sdiff.1 ha
      obtain ⟨hb1, hb2⟩ := mem_sdiff.1 hb
      rcases lt_trichotomy a b with hab | hab | hab
      · exact absurd (mem_filter.2 ⟨ha1, b, hb1, hab⟩) ha2
      · exact hab
      · exact absurd (mem_filter.2 ⟨hb1, a, ha1, hab⟩) hb2
    · intro α α' h1 h2 hT
      apply hS h
      intro x hx
      by_cases hxF : x ∈ finalFree S f β ω
      · apply hT
        obtain ⟨hxR, hxW⟩ := mem_sdiff.1 hxF
        refine mem_sdiff.2 ⟨mem_inter.2 ⟨hxR, hx⟩, fun hw => hxW ?_⟩
        exact mem_biUnion.2 ⟨h, mem_filter.2 ⟨mem_univ _, hc⟩, hw⟩
      · rw [h1 x hxF, h2 x hxF]
  · refine ⟨∅, by simp, ?_⟩
    intro α α' h1 h2 _
    unfold NonConst at hc
    push Not at hc
    exact hc α α' (herw α h1) (herw α' h2)

end FinalFree

section Averaging

variable (S : Fin m → Finset (Fin n)) (f : Fin m → BitString n → Bool) (β : Fin m → BitString n)
  (hf : ∀ i, Monotone fun x => f i (x + β i))
  (hS : ∀ i α α', (∀ x ∈ S i, α x = α' x) → f i α = f i α')

private theorem sum_card_gatesOf : ∑ x : Fin n, (gatesOf S x).card = ∑ h, (S h).card := by
  have := Finset.sum_comm' (s := (univ : Finset (Fin m))) (t := fun h => S h) (t' := univ)
    (s' := fun x => gatesOf S x) (f := fun _ _ => (1 : ℕ)) (fun h x => by simp [gatesOf])
  simp only [sum_const, smul_eq_mul, mul_one] at this
  exact this.symm

include hf hS

open scoped Classical in
/-- The expected number of finally free variables, as a count:
`n · Σ w ≤ (4k² + 2) · Σ w · |finalFree|`. -/
theorem expected_finalFree (k : ℕ) (hk : 1 ≤ k) (hsum : ∑ h, (S h).card ≤ n * k) :
    n * ∑ ω ∈ outcomes S, weight (2 * k) ω ≤
      (4 * k * k + 2) * ∑ ω ∈ outcomes S, weight (2 * k) ω * (finalFree S f β ω).card := by
  set L := 2 * k with hL
  -- the quantities
  let W : ℕ := ∑ ω ∈ outcomes S, weight L ω
  let e : Fin n → ℕ := fun x => ∑ ω ∈ outcomes S, weight L ω * (if ω.1 x = none then 1 else 0)
  let A : ℕ := ∑ ω ∈ outcomes S, weight L ω * (finalFree S f β ω).card
  let B : Fin m → ℕ := fun h => ∑ ω ∈ outcomes S,
    weight L ω * ((if NonConst f β ω h then 1 else 0) * (freeSupport S ω.1 h - 1))
  have hW : ∀ x, (1 + L * (gatesOf S x).card) * e x = W := fun x => weight_free S L x
  -- `|R| = Σ_x [free]` and `u_h = Σ_{x ∈ S h} [free]`
  have hR : ∀ ω : Outcome n m, (freeSet ω.1).card = ∑ x, (if ω.1 x = none then 1 else 0) :=
    fun ω => by rw [freeSet, card_filter]
  have hu : ∀ ω : Outcome n m, ∀ h, freeSupport S ω.1 h = ∑ x ∈ S h,
      (if ω.1 x = none then 1 else 0) := by
    intro ω h
    rw [freeSupport, ← card_filter]
    congr 1
    ext x
    simp [freeSet, and_comm]
  -- step 1: `Σ w |R| ≤ A + Σ_h Σ w [χ] (u - 1)`
  have s1 : ∑ x, e x ≤ A + ∑ h, B h := by
    have : ∑ x, e x = ∑ ω ∈ outcomes S, weight L ω * (freeSet ω.1).card := by
      simp only [e]
      rw [sum_comm]
      apply sum_congr rfl
      intro ω _
      rw [hR ω, mul_sum]
    simp only [B]
    rw [this, sum_comm (s := (univ : Finset (Fin m)))]
    change _ ≤ ∑ ω ∈ outcomes S, weight L ω * (finalFree S f β ω).card + _
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro ω _
    rw [← mul_sum, ← mul_add]
    exact Nat.mul_le_mul_left _ (card_freeSet_le S f β ω)
  -- step 2: Lemma 5.2 with `q u = u - 1`
  have s2 : ∀ h, L * B h ≤ ∑ x ∈ S h, e x := by
    intro h
    have := lemma_5_2 S L f β hf hS h (fun u => u - 1)
    simp only [Nat.add_sub_cancel] at this
    refine this.trans (le_of_eq ?_)
    simp only [e]
    rw [sum_comm]
    apply sum_congr rfl
    intro ω _
    rw [hu ω h, mul_sum]
  have s3 : ∑ h, ∑ x ∈ S h, e x = ∑ x, (gatesOf S x).card * e x := by
    rw [Finset.sum_comm' (t' := univ) (s' := fun x => gatesOf S x) (fun h x => by simp [gatesOf])]
    apply sum_congr rfl
    intro x _
    rw [sum_const, smul_eq_mul]
  have s4 : L * ∑ x, e x ≤ L * A + ∑ x, (gatesOf S x).card * e x := by
    rw [← s3]
    calc L * ∑ x, e x ≤ L * (A + ∑ h, B h) := Nat.mul_le_mul_left _ s1
      _ = L * A + ∑ h, L * B h := by rw [mul_add, Finset.mul_sum (f := B)]
      _ ≤ _ := Nat.add_le_add_left (sum_le_sum (fun h _ => s2 h)) _
  -- step 3: the tangent estimate, in `ℤ`
  have hδ : ∑ x : Fin n, ((gatesOf S x).card : ℤ) ≤ n * k := by
    have := sum_card_gatesOf S
    exact_mod_cast this ▸ hsum
  have tang : ∀ x, (W : ℤ) * ((k : ℤ) * (1 + 2 * k * k) + (1 + 4 * k * k) * k
        - (1 + 4 * k * k) * (gatesOf S x).card)
      ≤ (1 + 2 * k * k) ^ 2 * ((L : ℤ) * e x - (gatesOf S x).card * e x) := by
    intro x
    have hWx : (W : ℤ) = (1 + L * (gatesOf S x).card) * e x := by exact_mod_cast (hW x).symm
    rw [hWx, hL]
    push_cast
    have : (0 : ℤ) ≤
        (e x : ℤ) * (2 * k * (1 + 4 * k * k) * (((gatesOf S x).card : ℤ) - k) ^ 2) := by
      positivity
    nlinarith [this]
  have ssum := sum_le_sum (fun x (_ : x ∈ univ) => tang x)
  rw [← mul_sum, ← mul_sum] at ssum
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← mul_sum,
    ← mul_sum, nsmul_eq_mul] at ssum
  have s4z : (L : ℤ) * ∑ x, (e x : ℤ) ≤ L * A + ∑ x, ((gatesOf S x).card : ℤ) * e x := by
    exact_mod_cast s4
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  have key : (n : ℤ) * W * k * (1 + 2 * k * k) ≤ (1 + 2 * k * k) ^ 2 * (2 * k) * A := by
    rw [hL] at s4z ssum
    push_cast at s4z ssum
    have h5 : (0 : ℤ) ≤ (1 + 2 * k * k) ^ 2 := by positivity
    have h6 : (0 : ℤ) ≤ W := by positivity
    nlinarith [mul_le_mul_of_nonneg_left s4z h5, mul_le_mul_of_nonneg_left hδ
      (mul_nonneg h6 (by positivity : (0 : ℤ) ≤ 1 + 4 * k * k))]
  have hp : (0 : ℤ) < k * (1 + 2 * k * k) := by positivity
  have key2 : (n : ℤ) * W ≤ (4 * k * k + 2) * A :=
    le_of_mul_le_mul_left (by nlinarith [key] : (k * (1 + 2 * k * k)) * ((n : ℤ) * W) ≤
      (k * (1 + 2 * k * k)) * ((4 * k * k + 2) * A)) hp
  exact_mod_cast key2

open scoped Classical in
/-- **Lemma 3.1** [Impagliazzo, Paturi and Saks, Lemma 3.1]: functions with orientations and total
support size at most `n k` (`k ≥ 1`) all depend on at most one free variable after a restriction
leaving at least `n / (4k² + 2)` variables free. -/
theorem main_lemma (k : ℕ) (hk : 1 ≤ k) (hsum : ∑ h, (S h).card ≤ n * k) :
    ∃ ρ : BitString n, ∃ F : Finset (Fin n), n ≤ (4 * k * k + 2) * F.card ∧
      ∀ h, AtMostOneFree (f h) ρ F := by
  have key3 := expected_finalFree S f β hf hS k hk hsum
  set L := 2 * k with hL
  -- averaging: some outcome is at least as good as the mean
  refine Classical.byContradiction fun hno => ?_
  push Not at hno
  have hlt : ∀ ω ∈ outcomes S,
      (4 * k * k + 2) * (weight L ω * (finalFree S f β ω).card) < n * weight L ω := by
    intro ω _
    have hpos : 0 < weight L ω := weight_pos (by omega) ω
    have := hno (assignment β ω.1 ω.2) (finalFree S f β ω)
    have h7 : (4 * k * k + 2) * (finalFree S f β ω).card < n := by
      rcases Nat.lt_or_ge ((4 * k * k + 2) * (finalFree S f β ω).card) n with h8 | h8
      · exact h8
      · obtain ⟨h, hne⟩ := this h8
        exact absurd (atMostOneFree_finalFree S f β hS ω h) hne
    calc (4 * k * k + 2) * (weight L ω * (finalFree S f β ω).card)
        = weight L ω * ((4 * k * k + 2) * (finalFree S f β ω).card) := by ring
      _ < weight L ω * n := Nat.mul_lt_mul_of_pos_left h7 hpos
      _ = n * weight L ω := by ring
  have hne : (outcomes S).Nonempty := ⟨(fun _ => none, fun _ => choice0),
      by simp [outcomes, lotsOf]⟩
  have := sum_lt_sum_of_nonempty hne hlt
  rw [← mul_sum, ← mul_sum] at this
  exact absurd key3 (not_le.2 this)

end Averaging


section Relative

variable (z : BitString n) (F : Finset (Fin n))

/-- `AtMostOneFree` for `f ∘ lift z F` on `(zk, Fk)` gives `AtMostOneFree` for `f` on the lifted
subcube. -/
theorem AtMostOneFree.of_lift {f : BitString n → Bool} {zk : BitString F.card}
    {Fk : Finset (Fin F.card)} (hk : AtMostOneFree (fun γ => f (lift z F γ)) zk Fk) :
    AtMostOneFree f (lift z F zk) (Fk.map (embed F)) := by
  obtain ⟨T, hT, hT'⟩ := hk
  refine ⟨T.map (embed F), by rwa [card_map], ?_⟩
  intro x y hx hy hag
  rw [← lift_proj z F (agreesOff_of_lift z F hx), ← lift_proj z F (agreesOff_of_lift z F hy)]
  apply hT' _ _ (agreesOff_proj z F hx) (agreesOff_proj z F hy)
  intro j hj
  exact hag _ (mem_map_of_mem _ hj)

/-- A function depending only on `S` gives, after lifting, a function depending only on the
positions of `S ∩ F`. -/
private theorem congr_lift {f : BitString n → Bool} {S : Finset (Fin n)}
    (hS : ∀ x y, (∀ j ∈ S, x j = y j) → f x = f y) (γ γ' : BitString F.card)
    (hag : ∀ j ∈ univ.filter (fun j => embed F j ∈ S), γ j = γ' j) :
    f (lift z F γ) = f (lift z F γ') := by
  apply hS
  intro x hx
  by_cases hxF : x ∈ F
  · simp only [lift, hxF, ↓reduceDIte]
    apply hag
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [embed_equivFin F hxF]
    exact hx
  · simp [lift, hxF]

/-- The positions of `S ∩ F` are as many as the elements of `S ∩ F`. -/
private theorem card_filter_embed_mem (S : Finset (Fin n)) :
    (univ.filter (fun j => embed F j ∈ S)).card = (S ∩ F).card := by
  rw [← card_map (embed F)]
  congr 1
  ext x
  simp only [mem_map, Finset.mem_filter, Finset.mem_univ, true_and, mem_inter]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hj, embed_mem F j⟩
  · rintro ⟨hx, hxF⟩
    exact ⟨F.equivFin ⟨x, hxF⟩, by rwa [embed_equivFin F hxF], embed_equivFin F hxF⟩

/-- The gates `f` on the subcube `(z, F)`, as functions of the enumerated free variables. -/
@[expose] noncomputable def liftGate (f : Fin m → BitString n → Bool) (i : Fin m)
    (γ : BitString F.card) : Bool :=
  f i (lift z F γ)

/-- The orientations `β` read on the enumerated free variables. -/
@[expose] noncomputable def liftShift (β : Fin m → BitString n) (i : Fin m) : BitString F.card :=
  fun j => β i (embed F j)

/-- The supports `S` read on the enumerated free variables: the positions of `S i ∩ F`. -/
@[expose] noncomputable def liftSupport (S : Fin m → Finset (Fin n)) (i : Fin m) :
    Finset (Fin F.card) :=
  univ.filter (fun j => embed F j ∈ S i)

/-- Lifting keeps the gates unate with the restricted orientations. -/
theorem monotone_liftGate_add {f : Fin m → BitString n → Bool} {β : Fin m → BitString n}
    (hf : ∀ i, Monotone fun x => f i (x + β i)) (i : Fin m) :
    Monotone fun γ => liftGate z F f i (γ + liftShift F β i) :=
  monotone_lift_add z F (hf i)

/-- A lifted gate depends only on the positions of its support inside `F`. -/
theorem liftGate_congr {f : Fin m → BitString n → Bool} {S : Fin m → Finset (Fin n)}
    (hS : ∀ i x y, (∀ j ∈ S i, x j = y j) → f i x = f i y) (i : Fin m) (γ γ' : BitString F.card)
    (hag : ∀ j ∈ liftSupport F S i, γ j = γ' j) : liftGate z F f i γ = liftGate z F f i γ' :=
  congr_lift z F (hS i) γ γ' hag

/-- The lifted support of gate `i` has as many positions as `S i ∩ F` has elements. -/
theorem card_liftSupport (S : Fin m → Finset (Fin n)) (i : Fin m) :
    (liftSupport F S i).card = (S i ∩ F).card :=
  card_filter_embed_mem F (S i)

/-- **Lemma 3.1 relative to a subcube**: only the support variables inside `F` are counted. -/
theorem main_lemma_rel (f : Fin m → BitString n → Bool) (β : Fin m → BitString n)
    (hf : ∀ i, Monotone fun x => f i (x + β i)) (S : Fin m → Finset (Fin n))
    (hS : ∀ i x y, (∀ j ∈ S i, x j = y j) → f i x = f i y)
    (k : ℕ) (hk : 1 ≤ k) (hsum : ∑ i, (S i ∩ F).card ≤ F.card * k) :
    ∃ z' F', Refines z F z' F' ∧ F.card ≤ (4 * k * k + 2) * F'.card ∧
      ∀ i, AtMostOneFree (f i) z' F' := by
  have hsum' : ∑ i, (liftSupport F S i).card ≤ F.card * k := by
    simpa only [card_liftSupport] using hsum
  obtain ⟨zk, Fk, hc, hk'⟩ := main_lemma (liftSupport F S) (liftGate z F f) (liftShift F β)
    (monotone_liftGate_add z F hf) (liftGate_congr z F hS) k hk hsum'
  refine ⟨_, _, refines_lift z F zk Fk, ?_, fun i => AtMostOneFree.of_lift z F (hk' i)⟩
  rw [card_map]
  exact hc

end Relative

/-- **Lemma 3.1** for partial assignments: under the hypotheses of `main_lemma`, some partial
assignment `ρ` leaves at least `n / (4k² + 2)` variables free such that every `restrictFn (f i) ρ`
depends on at most one variable. -/
theorem exists_restriction_dependsOn_atMostOne (f : Fin m → BitString n → Bool)
    (β : Fin m → BitString n) (hf : ∀ i, Monotone fun x => f i (x + β i))
    (S : Fin m → Finset (Fin n)) (hS : ∀ i, DependsOn (f i) (S i : Set (Fin n)))
    (k : ℕ) (hk : 1 ≤ k) (hsum : ∑ i, (S i).card ≤ n * k) :
    ∃ ρ : PartialAssignment (Fin n), n ≤ (4 * k * k + 2) * #ρ.free ∧
      ∀ i, ∃ T : Finset (Fin n), T.card ≤ 1 ∧ DependsOn (restrictFn (f i) ρ) (T : Set (Fin n)) := by
  classical
  have hsum' : ∑ i, (S i ∩ univ).card ≤ (univ : Finset (Fin n)).card * k := by
    simpa using hsum
  obtain ⟨z', F', -, hc, hF'⟩ :=
    main_lemma_rel (fun _ => false) univ f β hf S (fun i x y h => hS i h) k hk hsum'
  refine ⟨PartialAssignment.outside F' z', ?_, fun i => ?_⟩
  · rw [PartialAssignment.free_outside]
    simpa using hc
  obtain ⟨T, hT, hT'⟩ := hF' i
  refine ⟨T, hT, fun x y hxy => ?_⟩
  simp only [restrictFn_apply, PartialAssignment.fill_outside]
  apply hT' _ _ (fun j hj => by simp [hj]) (fun j hj => by simp [hj])
  intro j hj
  by_cases hjF : j ∈ F' <;> simp [hjF, hxy j hj]

end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
