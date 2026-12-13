/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.OrderCount
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The random process `A(L)` and Lemma 5.2 of Impagliazzo, Paturi and Saks

This module formalizes the random restriction process `A(L)` of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997] and proves Lemma 5.2 as a weighted
count, so that no probability theory is needed.

The gates `f i` (`i < m`) have supports `S i`. Every variable `x` draws a lot
`t x ∈ {none} ∪ {some i | x ∈ S i}` of weight `1` for `none` (the variable stays free) and weight
`L` for `some i` (the variable is assigned to gate `i`); this matches the probabilities
`1/(1 + L δ_x)` and `L/(1 + L δ_x)` of the original. Every gate draws an ordering `σ` and a number
`t < (n + 1)!`; its cut is `t mod (|C i| + 1)`, uniform in `0, …, |C i|`, where `C i` are the
variables assigned to gate `i`. The first variables of `C i` are set to `β i`, the others to
`¬β i` (`assignment`).

Lemma 5.2 states `L · Σ w · [f h not constant] · q(u_h) ≤ Σ w · q(u_h + 1)`, where `u_h` is the
number of free variables in `S h`. The proof splits the outcomes into fibers by all data outside
gate `h` (`key`), enumerates each fiber by `(U, σt)` with `U ⊆ K` (`build`), and applies the
counting core `sum_bad_le`.

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.outcomes`,
  `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.weight`: the outcomes of `A(L)` and their weights.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.assignment`: the assignment after step 2.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.NonConst`: gate `h` is not constant afterwards.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.lemma_5_2`: Lemma 5.2 as a weighted count.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 5, Lemma 5.2][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString


open Finset

variable {n m : ℕ}

/-! ### The purely combinatorial part -/

private theorem sum_fin_mod (d M : ℕ) (hd : 0 < d) (hdM : d ∣ M) (G : ℕ → ℕ) :
    ∑ t : Fin M, G (t.val % d) = (M / d) * ∑ b ∈ range d, G b := by
  obtain ⟨q, rfl⟩ := hdM
  rw [Nat.mul_div_cancel_left q hd, Fin.sum_univ_eq_sum_range (fun t => G (t % d))]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul]
    congr 1
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    congr 1
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht]

section CoreLemma52

variable (f : BitString n → Bool) (β ρ0 : BitString n) (K : Finset (Fin n))

private theorem not_bad_empty (B : Finset (Fin n)) : ¬ Bad f β ρ0 K ∅ B := by
  intro hs
  apply hs
  intro α α' h1 h2
  have e1 : α = setBy β ρ0 K B := funext fun x => h1 x (notMem_empty x)
  have e2 : α' = setBy β ρ0 K B := funext fun x => h2 x (notMem_empty x)
  rw [e1, e2]

open scoped Classical in
/-- Lemma 5.2 for a fixed fiber. -/
private theorem weighted_bad_le (hf : Monotone fun x => f (x + β)) (L : ℕ) (q : ℕ → ℕ) :
    L * ∑ U ∈ K.powerset, ∑ σ : Equiv.Perm (Fin n), ∑ t : Fin (n + 1).factorial,
      L ^ (K \ U).card * ((if Bad f β ρ0 K U
        (firstIn (K \ U) σ (t.val % ((K \ U).card + 1))) then 1 else 0) * q U.card)
    ≤ ∑ U ∈ K.powerset, ∑ _σ : Equiv.Perm (Fin n), ∑ _t : Fin (n + 1).factorial,
      L ^ (K \ U).card * q (U.card + 1) := by
  set k := K.card with hk
  set M := (n + 1).factorial with hM
  have hKn : k ≤ n := K.card_le_univ.trans_eq (Fintype.card_fin n)
  have hcard : ∀ i, ∀ U ∈ powersetCard i K, (K \ U).card = k - i := by
    intro i U hU
    rw [mem_powersetCard] at hU
    rw [card_sdiff_of_subset hU.1, hU.2]
  -- group by `|U|`; `A i` is the left-hand side and `Rr i` the right-hand side for `|U| = i`
  have hdisj : ((range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint fun i => powersetCard i K :=
    fun _ _ _ _ hij => pairwise_disjoint_powersetCard K hij
  rw [powerset_card_biUnion, sum_biUnion hdisj, sum_biUnion hdisj]
  let A : ℕ → ℕ := fun i => ∑ U ∈ powersetCard i K, ∑ σ : Equiv.Perm (Fin n),
    ∑ t : Fin M, L ^ (K \ U).card * ((if Bad f β ρ0 K U
      (firstIn (K \ U) σ (t.val % ((K \ U).card + 1))) then 1 else 0) * q U.card)
  let Rr : ℕ → ℕ := fun i => k.choose i * n.factorial * M * L ^ (k - i) * q (i + 1)
  have hR : ∀ i ∈ range (k + 1), ∑ U ∈ powersetCard i K, ∑ _σ : Equiv.Perm (Fin n),
      ∑ _t : Fin M, L ^ (K \ U).card * q (U.card + 1) = Rr i := by
    intro i _
    rw [Finset.sum_congr rfl (fun U hU => by rw [hcard i U hU, (mem_powersetCard.1 hU).2])]
    simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, card_powersetCard,
      smul_eq_mul, Rr]
    ring
  rw [sum_congr rfl hR]
  change L * ∑ i ∈ range (k + 1), A i ≤ _
  -- `A 0 = 0`, and `L · A (j + 1) ≤ Rr j` by `sum_bad_le`
  have hA0 : A 0 = 0 := by simp [A, not_bad_empty]
  rw [mul_sum, sum_range_succ', hA0, mul_zero, add_zero]
  refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset (range_subset_range.2 k.le_succ))
  have hj : j < k := mem_range.1 hj
  obtain ⟨e, he⟩ : ∃ e, k - j = e + 1 := ⟨k - (j + 1), by omega⟩
  obtain ⟨c, hc⟩ : e + 1 ∣ M := Nat.dvd_factorial e.succ_pos (by omega)
  have hMc : M / (e + 1) = c := by rw [hc, Nat.mul_div_cancel_left c e.succ_pos]
  have e1 : A (j + 1) = L ^ e * q (j + 1) * c *
      ∑ b ∈ range (e + 1), ∑ U ∈ powersetCard (j + 1) K, ∑ σ : Equiv.Perm (Fin n),
        (if Bad f β ρ0 K U (firstIn (K \ U) σ b) then 1 else 0) := by
    simp only [A]
    rw [Finset.sum_comm (s := range _), Finset.mul_sum]
    refine sum_congr rfl fun U hU => ?_
    rw [Finset.sum_comm (s := range _), Finset.mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [(mem_powersetCard.1 hU).2, hcard (j + 1) U hU, show k - (j + 1) = e by omega,
      ← Finset.mul_sum, ← Finset.sum_mul, sum_fin_mod (e + 1) M e.succ_pos ⟨c, hc⟩
        (fun b => if Bad f β ρ0 K U (firstIn (K \ U) σ b) then 1 else 0), hMc]
    ring
  have hk2 := sum_bad_le f β ρ0 K hf (j + 1)
  rw [← hk, show k - (j + 1) = e by omega] at hk2
  have hch : (j + 1) * k.choose (j + 1) = (e + 1) * k.choose j := by
    rw [mul_comm, Nat.choose_succ_right_eq, he, mul_comm]
  calc L * A (j + 1)
      ≤ L * (L ^ e * q (j + 1) * c * ((j + 1) * k.choose (j + 1) * n.factorial)) := by
        rw [e1]
        gcongr
    _ = Rr j := by
        simp only [Rr]
        rw [hch, he, hc]
        ring

end CoreLemma52

/-! ### The process -/

/-- The lots of all variables: `none` (free) or the gate a variable is assigned to. -/
abbrev Lots (n m : ℕ) := Fin n → Option (Fin m)
/-- The ordering and the cut number drawn by a gate. -/
abbrev Choice (n : ℕ) := Equiv.Perm (Fin n) × Fin (n + 1).factorial
/-- An outcome of the process: the lots of the variables and the choices of the gates. -/
abbrev Outcome (n m : ℕ) := Lots n m × (Fin m → Choice n)

/-- A fixed default choice for a gate. -/
@[expose] def choice0 : Choice n := (1, ⟨0, Nat.factorial_pos _⟩)

section RandomProcess

variable (S : Fin m → Finset (Fin n)) (L : ℕ)

/-- The gates whose support contains `x`. -/
@[expose] def gatesOf (x : Fin n) : Finset (Fin m) := univ.filter (fun i => x ∈ S i)

/-- The lots a variable `x` may draw: `none` or a gate whose support contains `x`. -/
@[expose] def lotsOf (x : Fin n) : Finset (Option (Fin m)) :=
    insert none ((gatesOf S x).map Function.Embedding.some)

/-- A lot is admissible exactly when its gate contains the variable. -/
private theorem mem_lotsOf {x : Fin n}
    {o : Option (Fin m)} : o ∈ lotsOf S x ↔ ∀ i, o = some i → x ∈ S i := by
  cases o with
  | none => simp [lotsOf]
  | some i => simp [lotsOf, gatesOf]

/-- All outcomes with admissible lots. -/
@[expose] def outcomes : Finset (Outcome n m) := Fintype.piFinset (lotsOf S) ×ˢ univ

/-- The weight of a lot: `1` for `none` and `L` for a gate. -/
@[expose] def lotWeight (o : Option (Fin m)) : ℕ := o.elim 1 (fun _ => L)

/-- The weight of an outcome: the product of the weights of its lots. -/
@[expose] def weight (ω : Outcome n m) : ℕ := ∏ x, lotWeight L (ω.1 x)

/-- The variables that stay free. -/
@[expose] def freeSet (t : Lots n m) : Finset (Fin n) := univ.filter (fun x => t x = none)
/-- The variables assigned to gate `i`. -/
@[expose] def gateSet (t : Lots n m)
    (i : Fin m) : Finset (Fin n) := univ.filter (fun x => t x = some i)
/-- The variables of gate `i` before its cut; they are set to `β i`. -/
@[expose] def cutSet (t : Lots n m) (s : Fin m → Choice n) (i : Fin m) : Finset (Fin n) :=
  firstIn (gateSet t i) (s i).1 ((s i).2.val % ((gateSet t i).card + 1))

/-- The assignment after step 2 (free variables are set to `false`, an arbitrary choice). -/
@[expose] def assignment (β : Fin m → BitString n) (t : Lots n m)
    (s : Fin m → Choice n) : BitString n :=
  fun x => (t x).elim false (fun i => if x ∈ cutSet t s i then β i x else !β i x)

/-- After step 2, gate `h` is not constant on the free variables. -/
@[expose] def NonConst (f : Fin m → BitString n → Bool) (β : Fin m → BitString n) (ω : Outcome n m)
    (h : Fin m) : Prop :=
  ¬ ConstOn (f h) (assignment β ω.1 ω.2) (freeSet ω.1)

/-- The number of free variables in the support of gate `h`. -/
@[expose] def freeSupport (t : Lots n m) (h : Fin m) : ℕ := (freeSet t ∩ S h).card

/-! #### Fibers -/

/-- All data outside gate `h`: the lots outside `K` and the choices of the other gates. -/
private def key (h : Fin m)
    (ω : Outcome n m) : (Fin n → Option (Option (Fin m))) × (Fin m → Choice n) :=
  (fun x => if x ∈ S h ∧ (ω.1 x = none ∨ ω.1 x = some h) then none else some (ω.1 x),
    Function.update ω.2 h choice0)

private def keySet (ξ : (Fin n → Option (Option (Fin m))) × (Fin m → Choice n)) : Finset (Fin n) :=
  univ.filter (fun x => ξ.1 x = none)

private def build (h : Fin m) (ξ : (Fin n → Option (Option (Fin m))) × (Fin m → Choice n))
    (U : Finset (Fin n)) (σt : Choice n) : Outcome n m :=
  (fun x => if ξ.1 x = none then (if x ∈ U then none else some h) else (ξ.1 x).getD none,
    Function.update ξ.2 h σt)

private theorem key_eq_none {h : Fin m} {ω : Outcome n m} {x : Fin n} :
    (key S h ω).1 x = none ↔ x ∈ S h ∧ (ω.1 x = none ∨ ω.1 x = some h) := by
  simp only [key]
  split_ifs with hx <;> simp [hx]

private theorem key_eq_some {h : Fin m} {ω : Outcome n m} {x : Fin n}
    (hx : ¬ (x ∈ S h ∧ (ω.1 x = none ∨ ω.1 x = some h))) :
    (key S h ω).1 x = some (ω.1 x) := by
  simp only [key, hx, ite_false]

variable {S} in
/-- The data `ξ` of a nonempty fiber: the variables of `K` lie in `S h`, and every variable outside
`K` keeps an admissible lot that, on `S h`, is neither free nor `h`. -/
private theorem fiber_props (h : Fin m) {ξ : (Fin n → Option (Option (Fin m))) × (Fin m → Choice n)}
    (hξ : ξ ∈ (outcomes S).image (key S h)) :
    (∀ x, ξ.1 x = none → x ∈ S h) ∧
    (∀ x, ξ.1 x ≠ none → ¬ (x ∈ S h ∧ ((ξ.1 x).getD none = none ∨ (ξ.1 x).getD none = some h))) ∧
    (∀ x, ξ.1 x ≠ none → (ξ.1 x).getD none ∈ lotsOf S x) := by
  obtain ⟨ω0, hω0, hk0⟩ := mem_image.1 hξ
  have hx' : ∀ x, ξ.1 x ≠ none → ¬ (x ∈ S h ∧ (ω0.1 x = none ∨ ω0.1 x = some h)) := by
    intro x hx hc
    apply hx
    rw [← hk0]
    exact (key_eq_none S).2 hc
  have e : ∀ x, ξ.1 x ≠ none → (ξ.1 x).getD none = ω0.1 x := by
    intro x hx
    rw [← hk0, key_eq_some S (hx' x hx)]
    rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← hk0, key_eq_none] at hx
    exact hx.1
  · rw [e x hx]
    exact hx' x hx
  · rw [e x hx]
    exact Fintype.mem_piFinset.1 (mem_product.1 hω0).1 x

variable {S} in
/-- On a fiber, the free variables of `build h ξ U σt` in `S h` are exactly `U`. -/
private theorem build_freeSet (h : Fin m)
    {ξ : (Fin n → Option (Option (Fin m))) × (Fin m → Choice n)} {U : Finset (Fin n)}
    (σt : Choice n) (hξ : ξ ∈ (outcomes S).image (key S h)) (hU : U ⊆ keySet ξ) :
    freeSet (build h ξ U σt).1 ∩ S h = U := by
  obtain ⟨hKS, hout, -⟩ := fiber_props h hξ
  ext x
  simp only [freeSet, mem_inter, mem_filter, mem_univ, true_and]
  simp only [build]
  by_cases hx : ξ.1 x = none
  · simp only [hx, ite_true]
    constructor
    · rintro ⟨h1, -⟩
      by_contra hn
      simp [hn] at h1
    · intro hxU
      exact ⟨by simp [hxU], hKS x hx⟩
  · simp only [hx, ite_false]
    constructor
    · rintro ⟨h1, h2⟩
      exact absurd ⟨h2, Or.inl h1⟩ (hout x hx)
    · intro hxU
      exact absurd (hU hxU) (by simp [keySet, hx])

/-- A fiber is the image of `build`. -/
private theorem sum_fiber_eq (h : Fin m)
    (ξ : (Fin n → Option (Option (Fin m))) × (Fin m → Choice n))
    (hξ : ξ ∈ (outcomes S).image (key S h)) (G : Outcome n m → ℕ) :
    ∑ ω ∈ (outcomes S).filter (fun ω => key S h ω = ξ), G ω
      = ∑ p ∈ (keySet ξ).powerset ×ˢ (univ : Finset (Choice n)), G (build h ξ p.1 p.2) := by
  obtain ⟨hKS, hout, hval⟩ := fiber_props h hξ
  symm
  apply Finset.sum_nbij' (fun p => build h ξ p.1 p.2) (fun ω => (freeSet ω.1 ∩ S h, ω.2 h))
  · intro p hp
    rw [mem_filter, outcomes, mem_product]
    refine ⟨⟨Fintype.mem_piFinset.2 fun x => ?_, mem_univ _⟩, ?_⟩
    · by_cases hx : ξ.1 x = none
      · simp only [build, hx, ite_true]
        split_ifs
        · simp [lotsOf]
        · exact (mem_lotsOf S).2 fun i hi => Option.some_injective _ hi ▸ hKS x hx
      · simp only [build, hx, ite_false]
        exact hval x hx
    · ext1
      · funext x
        by_cases hx : ξ.1 x = none
        · rw [hx]
          apply (key_eq_none S).2
          refine ⟨hKS x hx, ?_⟩
          simp only [build, hx, ite_true]
          split_ifs <;> simp
        · rw [key_eq_some S]
          · simp only [build, hx, ite_false]
            exact Option.getD_of_ne_none hx none
          · simp only [build, hx, ite_false]
            exact hout x hx
      · obtain ⟨ω0, -, hk0⟩ := mem_image.1 hξ
        simp only [key, build, Function.update_idem]
        rw [← hk0]
        simp only [key, Function.update_idem]
  · intro ω hω
    refine mem_product.2 ⟨mem_powerset.2 fun x hx => ?_, mem_univ _⟩
    simp only [freeSet, mem_inter, mem_filter, mem_univ, true_and] at hx
    simp only [keySet, mem_filter, mem_univ, true_and]
    rw [← (mem_filter.1 hω).2, key_eq_none]
    exact ⟨hx.2, Or.inl hx.1⟩
  · intro p hp
    refine Prod.ext (build_freeSet h p.2 hξ (mem_powerset.1 (mem_product.1 hp).1)) ?_
    simp [build]
  · intro ω hω
    rw [mem_filter] at hω
    ext1
    · funext x
      simp only [build]
      by_cases hx : ξ.1 x = none
      · simp only [hx, ite_true, freeSet, mem_inter, mem_filter, mem_univ, true_and]
        have := (key_eq_none S).1 (hω.2 ▸ hx)
        rcases this.2 with h1 | h1
        · simp [h1, this.1]
        · simp [h1]
      · simp only [hx, ite_false]
        have hx' : ¬ (x ∈ S h ∧ (ω.1 x = none ∨ ω.1 x = some h)) :=
          fun hc => hx (hω.2 ▸ (key_eq_none S).2 hc)
        rw [← hω.2, key_eq_some S hx']
        rfl
    · simp only [build]
      rw [← hω.2]
      simp only [key, Function.update_idem, Function.update_eq_self]
  · exact fun _ _ => rfl

end RandomProcess

section Fibers

variable (S : Fin m → Finset (Fin n)) (L : ℕ) (h : Fin m)
  (ξ : (Fin n → Option (Option (Fin m))) × (Fin m → Choice n))

/-- The values outside the fiber variables (independent of `U` and of the choice of `h`). -/
private def fiberDefault (β : Fin m → BitString n) : BitString n :=
    assignment β (build h ξ ∅ choice0).1 (build h ξ ∅ choice0).2

/-- The weight outside `K`. -/
private def outerWeight : ℕ := ∏ x ∈ univ.filter (fun x => ξ.1 x ≠ none),
    lotWeight L ((ξ.1 x).getD none)

variable {S ξ}

variable {U : Finset (Fin n)} (σt : Choice n)

private theorem build_gateSet (hξ : ξ ∈ (outcomes S).image (key S h)) :
    gateSet (build h ξ U σt).1 h = keySet ξ \ U := by
  obtain ⟨hKS, hout, hval⟩ := fiber_props h hξ
  ext x
  simp only [gateSet, keySet, mem_sdiff, mem_filter, mem_univ, true_and]
  simp only [build]
  by_cases hx : ξ.1 x = none
  · simp only [hx, ite_true, true_and]
    split_ifs with hxU <;> simp [hxU]
  · simp only [hx, ite_false, false_and, iff_false]
    intro h1
    apply hout x hx
    refine ⟨?_, Or.inr h1⟩
    have := (mem_lotsOf S).1 (hval x hx) h h1
    exact this

private theorem build_gateSet_ne {i : Fin m} (hi : i ≠ h) :
    gateSet (build h ξ U σt).1 i = gateSet (build h ξ ∅ choice0).1 i := by
  ext x
  simp only [gateSet, mem_filter, mem_univ, true_and]
  simp only [build]
  by_cases hx : ξ.1 x = none
  · simp only [hx, ite_true]
    split_ifs <;> simp [Ne.symm hi]
  · simp [hx]

private theorem build_cutSet_ne {i : Fin m} (hi : i ≠ h) :
    cutSet (build h ξ U σt).1 (build h ξ U σt).2 i =
        cutSet (build h ξ ∅ choice0).1 (build h ξ ∅ choice0).2 i := by
  simp only [cutSet]
  rw [build_gateSet_ne h σt hi]
  simp only [build, Function.update_of_ne hi]

private theorem build_cutSet (hξ : ξ ∈ (outcomes S).image (key S h)) :
    cutSet (build h ξ U σt).1 (build h ξ U σt).2 h
      = firstIn (keySet ξ \ U) σt.1 (σt.2.val % ((keySet ξ \ U).card + 1)) := by
  simp only [cutSet]
  rw [build_gateSet h σt hξ]
  simp only [build, Function.update_self]

private theorem build_nonConst_iff (f : Fin m → BitString n → Bool) (β : Fin m → BitString n)
    (hS : ∀ i α α', (∀ x ∈ S i, α x = α' x) → f i α = f i α')
    (hξ : ξ ∈ (outcomes S).image (key S h)) (hU : U ⊆ keySet ξ) :
    NonConst f β (build h ξ U σt) h ↔
      Bad (f h) (β h) (fiberDefault h ξ β) (keySet ξ) U
        (firstIn (keySet ξ \ U) σt.1 (σt.2.val % ((keySet ξ \ U).card + 1))) := by
  obtain ⟨hKS, hout, hval⟩ := fiber_props h hξ
  unfold NonConst Bad
  apply not_congr
  apply constOn_congr (hS h)
  · rw [build_freeSet h σt hξ hU]
    exact (inter_eq_left.2 (fun x hx => hKS x (by simpa [keySet] using hU hx))).symm
  · intro x hxS hxR
    have hne : (build h ξ U σt).1 x ≠ none := fun e => hxR (by simp [freeSet, e])
    by_cases hx : ξ.1 x = none
    · -- `x ∈ K \ U` with lot `some h`
      have hxU : x ∉ U := fun hxU => hne (by simp [build, hx, hxU])
      have e1 : (build h ξ U σt).1 x = some h := by simp [build, hx, hxU]
      simp only [assignment, e1, Option.elim, setBy]
      rw [build_cutSet h σt hξ]
      have hxK : x ∈ keySet ξ := by simp [keySet, hx]
      by_cases hxB : x ∈ firstIn (keySet ξ \ U) σt.1 (σt.2.val % ((keySet ξ \ U).card + 1)) <;>
        simp [hxB, hxK]
    · -- `x ∉ K` with lot `some i` for some `i ≠ h`
      have e0 : (build h ξ U σt).1 x = (ξ.1 x).getD none := by simp [build, hx]
      have e0' : (build h ξ ∅ choice0).1 x = (ξ.1 x).getD none := by simp [build, hx]
      have hxK : x ∉ keySet ξ := by simp [keySet, hx]
      have hxB : x ∉ firstIn (keySet ξ \ U) σt.1 (σt.2.val % ((keySet ξ \ U).card + 1)) :=
        fun hb => hxK (mem_sdiff.1 (firstIn_subset _ _ _ hb)).1
      simp only [setBy, hxB, hxK, ite_false, fiberDefault, assignment]
      rw [e0, e0']
      cases ho : (ξ.1 x).getD none with
      | none => exact absurd (e0.trans ho) hne
      | some i =>
        have hi : i ≠ h := fun hih => hout x hx ⟨hxS, Or.inr (by rw [ho, hih])⟩
        simp only [Option.elim]
        rw [build_cutSet_ne h σt hi]

private theorem build_weight (hU : U ⊆ keySet ξ) :
    weight L (build h ξ U σt) = outerWeight L ξ * L ^ (keySet ξ \ U).card := by
  unfold weight outerWeight
  have hsplit := (prod_filter_mul_prod_filter_not (s := univ) (p := fun x => ξ.1 x ≠ none)
    (fun x => lotWeight L ((build h ξ U σt).1 x)))
  rw [← hsplit]
  congr 1
  · apply prod_congr rfl
    intro x hx
    have hx' : ξ.1 x ≠ none := (mem_filter.1 hx).2
    simp [build, hx']
  · -- in `K`
    have : univ.filter (fun x => ¬ ξ.1 x ≠ none) = keySet ξ := by
      ext x
      simp [keySet]
    rw [this]
    rw [← prod_sdiff hU]
    have h1 : ∏ x ∈ U, lotWeight L ((build h ξ U σt).1 x) = 1 := by
      apply prod_eq_one
      intro x hx
      have hx' : ξ.1 x = none := by simpa [keySet] using hU hx
      simp [build, hx', hx, lotWeight]
    have h2 : ∏ x ∈ keySet ξ \ U, lotWeight L ((build h ξ U σt).1 x) = L ^ (keySet ξ \ U).card := by
      rw [← prod_const]
      apply prod_congr rfl
      intro x hx
      obtain ⟨hxK, hxU⟩ := mem_sdiff.1 hx
      have hx' : ξ.1 x = none := by simpa [keySet] using hxK
      simp [build, hx', hxU, lotWeight]
    rw [h1, h2, mul_one]

end Fibers

section Lemma52

variable (S : Fin m → Finset (Fin n)) (L : ℕ) (f : Fin m → BitString n → Bool)
    (β : Fin m → BitString n) (hf : ∀ i, Monotone fun x => f i (x + β i))
  (hS : ∀ i α α', (∀ x ∈ S i, α x = α' x) → f i α = f i α')

include hf hS

open scoped Classical in
/-- **Lemma 5.2** [Impagliazzo, Paturi and Saks, Lemma 5.2] as a weighted count:
`L · E[χ_h · q(u_h)] ≤ E[q(u_h + 1)]`, where `χ_h` says that gate `h` is not constant and `u_h` is
the number of free variables in its support. -/
theorem lemma_5_2 (h : Fin m) (q : ℕ → ℕ) :
    L * ∑ ω ∈ outcomes S,
        weight L ω * ((if NonConst f β ω h then 1 else 0) * q (freeSupport S ω.1 h))
      ≤ ∑ ω ∈ outcomes S, weight L ω * q (freeSupport S ω.1 h + 1) := by
  have hmaps : ∀ ω ∈ outcomes S, key S h ω ∈ (outcomes S).image (key S h) :=
    fun ω hω => mem_image_of_mem _ hω
  rw [← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps, mul_sum]
  apply sum_le_sum
  intro ξ hξ
  rw [sum_fiber_eq S h ξ hξ, sum_fiber_eq S h ξ hξ, sum_product, sum_product]
  -- evaluation on the fiber
  have e1 : ∀ U ∈ (keySet ξ).powerset, ∀ σt ∈ (univ : Finset (Choice n)),
      weight L (build h ξ U σt) * ((if NonConst f β (build h ξ U σt) h then 1 else 0) *
        q (freeSupport S (build h ξ U σt).1 h))
      = outerWeight L ξ * (L ^ (keySet ξ \ U).card *
        ((if Bad (f h) (β h) (fiberDefault h ξ β) (keySet ξ) U
            (firstIn (keySet ξ \ U) σt.1 (σt.2.val % ((keySet ξ \ U).card + 1))) then 1 else 0) *
          q U.card)) := by
    intro U hU σt _
    rw [mem_powerset] at hU
    rw [build_weight L h σt hU, freeSupport, build_freeSet h σt hξ hU,
      if_congr (build_nonConst_iff h σt f β hS hξ hU) rfl rfl]
    ring
  have e2 : ∀ U ∈ (keySet ξ).powerset, ∀ σt ∈ (univ : Finset (Choice n)),
      weight L (build h ξ U σt) * q (freeSupport S (build h ξ U σt).1 h + 1)
      = outerWeight L ξ * (L ^ (keySet ξ \ U).card * q (U.card + 1)) := by
    intro U hU σt _
    rw [mem_powerset] at hU
    rw [build_weight L h σt hU, freeSupport, build_freeSet h σt hξ hU]
    ring
  rw [sum_congr rfl (fun U hU => sum_congr rfl (e1 U hU)),
    sum_congr rfl (fun U hU => sum_congr rfl (e2 U hU))]
  simp only [← mul_sum]
  have hk := weighted_bad_le (f h) (β h) (fiberDefault h ξ β) (keySet ξ) (hf h) L q
  simp only [← Fintype.sum_prod_type', ← mul_sum] at hk
  have hk' := Nat.mul_le_mul_left (outerWeight L ξ) hk
  linarith

end Lemma52

end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
