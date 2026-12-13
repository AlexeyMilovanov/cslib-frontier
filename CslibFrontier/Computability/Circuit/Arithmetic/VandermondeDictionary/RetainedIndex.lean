/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.RowIndex
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.RowLetters
import Mathlib.Data.Int.NatAbs
public import CslibFrontier.Probability.LogisticGrid
import Mathlib.Data.List.GetD

/-!
# Integer-budget indices for the retained rows

Multiplying a grid penalty by the number of slots gives an integer item cost. Ranking
the deviations from the favored bits identifies the retained alphabet with a consecutive
interval [OpenAI2026HamiltonianPermanent, Theorem 11.2].

## Main results

* `retainedEquivFin` numbers exactly the words meeting the real weight threshold.
* `mem_retained_iff_cost` converts the real threshold to an integer budget.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.PartyTensor.RowIndex

open Finset RowLetters

private theorem cost_ofFn {n : ℕ} (c : Fin n → ℕ) (x : Fin n → Bool) :
    cost (List.ofFn c) (List.ofFn x) = ∑ i, if x i then c i else 0 := by
  induction n with
  | zero => simp [cost]
  | succ n ih => rw [List.ofFn_succ, List.ofFn_succ, cost, Fin.sum_univ_succ, ih]

/-- The favored bit of grid slot `j` (either choice is free at the midpoint). -/
@[expose] def favored (q j : ℕ) : Bool := decide (q ≤ 2 * j + 1)

/-- Integer cost of a mismatch at grid slot `j`. -/
@[expose] def itemCost (M q j : ℕ) : ℕ := M * ((2 * (j : ℤ) + 1) - q).natAbs

private theorem penalty_bit {q : ℕ} (M : ℕ) (j : Fin q) (v : Bool) :
    (q : ℝ) * (midpointGrid q M j * (if v then 1 else 0) - max (midpointGrid q M j) 0) =
      -((if v != favored q j then itemCost M q j else 0 : ℕ) : ℝ) := by
  have hq := Fin.pos j
  let z : ℤ := 2 * (j : ℕ) + 1 - (q : ℤ)
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hz : midpointGrid q M j = M * (z : ℝ) / q := midpointGrid_eq_int _ _
  have hcost : (itemCost M q j : ℝ) = M * |(z : ℝ)| := by
    simp [itemCost, z, Nat.cast_natAbs, Int.cast_abs]
  by_cases hj : q ≤ 2 * (j : ℕ) + 1
  · have hzz : 0 ≤ z := by dsimp [z]; omega
    have hz' : 0 ≤ (z : ℝ) := by exact_mod_cast hzz
    have ht : 0 ≤ midpointGrid q M j := by rw [hz]; positivity
    rw [max_eq_left ht]
    cases v <;> simp [favored, hj, hz, hcost, abs_of_nonneg hz']
    field_simp
  · have hzz : z ≤ 0 := by dsimp [z]; omega
    have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast hzz
    have ht : midpointGrid q M j ≤ 0 := by
      rw [hz]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hz') hq'.le
    rw [max_eq_right ht]
    cases v <;> simp [favored, hj, hz, hcost, abs_of_nonpos hz']
    field_simp

variable {q b : ℕ}

/-- Slot costs repeated once per copy, in slot-major order. -/
@[expose] def rowCosts (M q b : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (q * b) => itemCost M q (finProdFinEquiv.symm i).1

/-- The mismatch mask of a packed row in slot-major order. -/
@[expose] def rowMask (x : Fin q → Fin b → Bool) : List Bool :=
  List.ofFn fun i : Fin (q * b) =>
    let (j, e) := finProdFinEquiv.symm i
    x j e != favored q j

/-- The integer budget is exactly the retained-weight test. -/
theorem mem_retained_iff_cost {A M : ℕ} (x : Fin q → Fin b → Bool) :
    x ∈ retained (midpointGrid q M) b A ↔ cost (rowCosts M q b) (rowMask x) ≤ A * q := by
  rw [mem_retained]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [weight, rowCosts, rowMask, cost]
  have he : (q : ℝ) * weight (midpointGrid q M) x = -(cost (rowCosts M q b) (rowMask x) : ℝ) := by
    rw [rowCosts, rowMask, cost_ofFn, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    simp only [weight, mul_sum]
    simp_rw [penalty_bit, Nat.cast_ite, Nat.cast_zero, ← sum_neg_distrib]
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [← mul_le_mul_iff_right₀ hq', he]
  rw [mul_neg, neg_le_neg_iff, mul_comm]
  norm_cast

private theorem masks_length (x : Fin q → Fin b → Bool) (M : ℕ) :
    (rowMask x).length = (rowCosts M q b).length := by simp [rowMask, rowCosts]

/-- The integer rank of a retained letter. -/
@[expose] def rankRow (M A : ℕ) (x : Fin q → Fin b → Bool) : ℕ :=
  rank (rowCosts M q b) (A * q) (rowMask x)

/-- A raw slot/copy lookup in a decoded row, with all parameters natural numbers. -/
@[expose] def decodeBit (M A q b k j e : ℕ) : Bool :=
  (unrank (rowCosts M q b) (A * q) k).getD (e + b * j) false != favored q j

/-- Reconstruct the original row bits from the decoded deviations. -/
@[expose] def decodeRow (M A q b k : ℕ) : Fin q → Fin b → Bool :=
  fun j e => decodeBit M A q b k j e

theorem decodeRow_rankRow {M A : ℕ} {x : Fin q → Fin b → Bool}
    (hx : x ∈ retained (midpointGrid q M) b A) : decodeRow M A q b (rankRow M A x) = x := by
  obtain ⟨_, hu⟩ := rank_spec (masks_length x M) ((mem_retained_iff_cost x).1 hx)
  funext j e
  change ((unrank (rowCosts M q b) (A * q) (rankRow M A x)).getD
    (finProdFinEquiv (j, e)).val false != favored q j) = x j e
  unfold rankRow
  rw [hu, rowMask, List.getD_eq_getElem _ _ (by
    simpa only [List.length_ofFn] using (finProdFinEquiv (j, e)).isLt)]
  simp only [List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
  cases x j e <;> cases favored q j <;> rfl

theorem decodeRow_spec {M A q b k : ℕ} (hk : k < count (rowCosts M q b) (A * q)) :
    decodeRow M A q b k ∈ retained (midpointGrid q M) b A ∧
      rankRow M A (decodeRow M A q b k) = k := by
  let xs := unrank (rowCosts M q b) (A * q) k
  obtain ⟨hlen, hc, hr⟩ := unrank_spec hk
  have hl : xs.length = q * b := hlen.trans (by simp [rowCosts])
  have he : rowMask (decodeRow M A q b k) = xs := by
    apply List.ext_getElem (by simp [rowMask, hl])
    intro i hi hi'
    let l : Fin (q * b) := ⟨i, hl ▸ hi'⟩
    change ((List.ofFn fun v : Fin (q * b) =>
      decodeRow M A q b k (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2 !=
        favored q (finProdFinEquiv.symm v).1)[i] = xs[i])
    refine (List.getElem_ofFn (f := fun v : Fin (q * b) =>
      decodeRow M A q b k (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2 !=
        favored q (finProdFinEquiv.symm v).1) hi).trans ?_
    change ((xs.getD (finProdFinEquiv (finProdFinEquiv.symm l)).val false !=
      favored q (finProdFinEquiv.symm l).1) != favored q (finProdFinEquiv.symm l).1) = xs[i]
    rw [Equiv.apply_symm_apply, List.getD_eq_getElem _ _ hi']
    cases xs[i] <;> cases favored q (finProdFinEquiv.symm l).1 <;> rfl
  exact ⟨(mem_retained_iff_cost _).2 (he ▸ hc), by rw [rankRow, he]; exact hr⟩

/-- Integer indices biject the retained row alphabet with an initial interval. -/
def retainedEquivFin {q : ℕ} (b M A : ℕ) :
    (retained (midpointGrid q M) b A) ≃ Fin (count (rowCosts M q b) (A * q)) where
  toFun x := ⟨rankRow M A x.val, (rank_spec (cs := rowCosts M q b)
    (xs := rowMask x.val) (masks_length x.val M)
    ((mem_retained_iff_cost x.val).1 x.property)).1⟩
  invFun k := ⟨decodeRow M A q b k, (decodeRow_spec k.isLt).1⟩
  left_inv x := Subtype.ext (decodeRow_rankRow (x := x.val) (M := M) (A := A) x.property)
  right_inv k := Fin.ext (decodeRow_spec k.isLt).2

@[simp] theorem retainedEquivFin_apply {q : ℕ} (b M A : ℕ)
    (x : retained (midpointGrid q M) b A) :
    ((retainedEquivFin (q := q) b M A) x).val = rankRow M A x.val := by
  unfold retainedEquivFin
  rfl

/-- The dynamic program uses exactly as many ranks as there are retained letters. -/
theorem count_eq_card_retained {q : ℕ} (b M A : ℕ) :
    count (rowCosts M q b) (A * q) = (retained (midpointGrid q M) b A).card := by
  simpa only [Fintype.card_fin, Fintype.card_coe] using
    (Fintype.card_congr (retainedEquivFin (q := q) b M A)).symm

theorem itemCost_eq_nat (M q j : ℕ) :
    itemCost M q j = M * ((2 * j + 1 - q) + (q - (2 * j + 1))) := by
  have he : (2 * (j : ℤ) + 1) = ((2 * j + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [itemCost, he]
  rcases le_total q (2 * j + 1) with h | h
  · simp only [Int.natAbs_natCast_sub_natCast_of_ge h, Nat.sub_eq_zero_of_le h, Nat.add_zero]
  · rw [Int.natAbs_natCast_sub_natCast_of_le h, Nat.sub_eq_zero_of_le h, Nat.zero_add]

theorem rowCosts_eq_range (M q b : ℕ) :
    rowCosts M q b = (List.range (q * b)).map fun i => itemCost M q (i / b) := by
  apply List.ext_getElem (by simp [rowCosts])
  intro i hi hi'
  simp [rowCosts, finProdFinEquiv, Fin.divNat]

end Cslib.PartyTensor.RowIndex
