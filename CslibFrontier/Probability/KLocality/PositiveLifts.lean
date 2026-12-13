/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import CslibFrontier.Foundations.LinearAlgebra.SquarefreeMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Hidden states for exact product odds

The visible variables are two controls `u, v` and data bits with set of ones `S`.
In a positive pairwise model, fixing the hidden state leaves one multiplier per
data bit from the hidden interactions. Flipping `v` multiplies each such factor
by a number independent of both `u` and the hidden state.

## Main definitions

* `controlledMixture` sums over a finite hidden alphabet. It allows arbitrary
  interactions among hidden bits and arbitrary factors independent of the second
  control and the hidden state. With m hidden bits the alphabet is `Fin m → Bool`.
* `andPenalty` is a nonnegative quadratic whose zero set is the graph of AND.

## Main results

* `card_add_four_le_of_product_odds` bounds how often the observed multipliers for
  flipping the second control can depend on the first. The hidden weights must be positive
  only at `v = false`.
* `controlledMixture_andPenalty` realizes a product switched by AND with a single
  hidden bit and a support cut out by the zero set of `andPenalty`.
* `card_add_four_le_of_and_product` gives a growing lower bound on the number of
  hidden states for the same visible masses with positive reference weights.
* `exists_positive_controlledMixture_iff` shows that for a common multiplier
  `c > 0` different from one, exactly `1 + ⌈N / 4⌉` states suffice and are necessary
  in this larger model. The construction uses the extra freedom in the common
  factor and the dependence of state effects on the first control.

## Proof idea

For the upper bound, split the bits into two blocks of at most `2 * r` bits each.
The even and odd coefficients of `∏ k ∈ range (2 * r + 1), (c ^ k - X)` supply two
positive weight vectors after removing signs. Evaluating at the roots gives exactly
the desired changes of moments within a block. Swap the roles of the vectors for the
second block.

For positive multipliers the switched table has full support. With five
multipliers equal to two, the bound excludes one hidden bit since `5 + 4 > 4 * 2`.
This is an algebraic statement about exact unnormalized masses.

## References

The motivation is the question about exact positive lifts in
[Schlesinger and Grochow][SchlesingerGrochow2026], lines 1216–1254 of `main.tex`
at revision `692eb639f66fabe12b3fac5b697db8b930d4a225`. The comparison here
uses the multiplicative form of pairwise interactions and allows more general
finite mixtures on the lower-bound side.
-/

public section

namespace Cslib.BitString

variable {K H J : Type*} [CommSemiring K] [Fintype H]

/-- Unnormalized visible mass after summing over `H`. For data assignment `S`, the factor
`base u S` is common to every state and both values of `v`. The direct effects `b` of
`v` on the data are shared across both values of `u`. The state effects `z` may depend
on `u`, and the weights `w` may depend on both controls. -/
@[expose] def controlledMixture (base : Bool → Finset J → K) (w : Bool → Bool → H → K)
    (b : J → K) (z : Bool → H → J → K) (u v : Bool) (S : Finset J) : K :=
  base u S * ∑ i, w u v i * ∏ j ∈ S, ((if v then b j else 1) * z u i j)

/-- A quadratic penalty for using state `h` in place of `u && v`. -/
@[expose] def andPenalty (u v h : Bool) : ℤ :=
  (u.toNat : ℤ) * v.toNat + 3 * h.toNat - 2 * (u.toNat + (v.toNat : ℤ)) * h.toNat

/-- The zero set of this nonnegative quadratic is precisely the graph of AND. -/
theorem andPenalty_spec (u v h : Bool) :
    0 ≤ andPenalty u v h ∧ (andPenalty u v h = 0 ↔ h = (u && v)) := by
  cases u <;> cases v <;> cases h <;> decide

/-- Restricting to the zero set of a quadratic penalty realizes a product switched by
two controls with a single hidden bit. -/
theorem controlledMixture_andPenalty (t : J → K) (u v : Bool) (S : Finset J) :
    controlledMixture (fun _ _ => 1)
      (fun a b h => if andPenalty a b h = 0 then 1 else 0) (fun _ => 1)
      (fun _ h j => if h then t j else 1) u v S =
    if u && v then ∏ j ∈ S, t j else 1 := by
  cases u <;> cases v <;> simp [controlledMixture, (andPenalty_spec _ _ _).2]

variable {K H J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype H] [Nonempty H]

omit [Fintype H] in
private theorem exists_missing_value [Finite H] (z : H → K) (hz : ∀ i, 0 < z i)
    {a b : K} (hab : a ≠ b) :
    ∃ i, ∀ k, b * z k ≠ a * z i := by
  let := Fintype.ofFinite H
  rcases hab.lt_or_gt with h | h
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun k => b * z k)
      Finset.univ_nonempty
    exact ⟨i, fun k => ((mul_lt_mul_of_pos_right h (hz i)).trans_le
      (hi k (Finset.mem_univ k))).ne'⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => b * z k)
      Finset.univ_nonempty
    exact ⟨i, fun k => ((hi k (Finset.mem_univ k)).trans_lt
      (mul_lt_mul_of_pos_right h (hz i))).ne⟩

/-- Positive weights contain a positive fiber of the `a`-rescaled points that avoids every
`b`-rescaled point, provided `a ≠ b`. This is the shared separation step in the positive
hidden-state bounds. -/
theorem exists_positive_fiber_avoiding_rescale (p z : H → K)
    (hp : ∀ i, 0 < p i) (hz : ∀ i, 0 < z i) {a b : K} (hab : a ≠ b) :
    ∃ c, (∀ i, b * z i ≠ c) ∧ 0 < ∑ i, if a * z i = c then p i else 0 := by
  obtain ⟨i, hi⟩ := exists_missing_value z hz hab
  refine ⟨a * z i, hi, Finset.sum_pos' ?_ ⟨i, Finset.mem_univ _, by simpa using hp i⟩⟩
  intro k _
  change 0 ≤ if a * z k = a * z i then p k else 0
  split
  · exact (hp k).le
  · exact le_rfl

private theorem shift_bound (p q : H → K) (x : H → J → K) (a b : J → K) (s : Finset J)
    (hp : ∀ i, 0 < p i) (hx : ∀ i j, j ∈ s → 0 < x i j) (hne : ∀ j ∈ s, a j ≠ b j)
    (heq : ∀ t ⊆ s, (∑ i, p i * ∏ j ∈ t, (a j * x i j)) =
      ∑ i, q i * ∏ j ∈ t, (b j * x i j)) :
    s.card + 2 ≤ 2 * Fintype.card H := by
  let w : H ⊕ H → K := Sum.elim p (fun i => -q i)
  let z : H ⊕ H → J → K := Sum.elim (fun i j => a j * x i j) (fun i j => b j * x i j)
  rw [two_mul, ← Fintype.card_sum]
  refine card_add_two_le_of_squarefree_moments z w s ?_ ?_ ?_
  · obtain ⟨i⟩ := ‹Nonempty H›
    exact fun h => (hp i).ne' (congrFun h (.inl i))
  · intro t ht
    simp only [Fintype.sum_sum_type, w, z, Sum.elim_inl, Sum.elim_inr, neg_mul,
      Finset.sum_neg_distrib, heq t ht, add_neg_cancel]
  · intro j hj
    obtain ⟨c, hc, hpos⟩ := exists_positive_fiber_avoiding_rescale p (fun k => x k j) hp
      (fun k => hx k j hj) (hne j hj)
    refine ⟨c, ?_⟩
    simp only [Fintype.sum_sum_type, w, z, Sum.elim_inl, Sum.elim_inr, hc, ↓reduceIte,
      Finset.sum_const_zero, add_zero]
    exact ne_of_gt hpos

/-- An original hidden-state bound for exact multiplicative odds. If the ratio of the two
visible masses at fixed `u` is a product over selected data bits (up to a row constant),
each bit whose multiplier changes between the two rows costs one of `4 * card H - 4`
positions. Only the `false` weights must be positive. Even signed `true` weights are allowed. -/
theorem card_add_four_le_of_product_odds (base : Bool → Finset J → K)
    (w : Bool → Bool → H → K) (b : J → K) (z : Bool → H → J → K)
    (t : Bool → J → K) (d : Bool → K) (s : Finset J)
    (hb : ∀ u S, S ⊆ s → base u S ≠ 0) (hw : ∀ u i, 0 < w u false i)
    (hz : ∀ u i j, j ∈ s → 0 < z u i j)
    (hne : ∀ j ∈ s, t false j ≠ t true j)
    (hodds : ∀ u S, S ⊆ s → (∏ j ∈ S, t u j) * controlledMixture base w b z u false S =
      d u * controlledMixture base w b z u true S) :
    s.card + 4 ≤ 4 * Fintype.card H := by
  classical
  let changed (u : Bool) := s.filter fun j => t u j ≠ b j
  have bound (u : Bool) : (changed u).card + 2 ≤ 2 * Fintype.card H := by
    refine shift_bound (w u false) (fun i => d u * w u true i) (z u) (t u) b _ (hw u)
      (fun i j hj => hz u i j (Finset.mem_filter.mp hj).1)
      (fun _ hj => (Finset.mem_filter.mp hj).2) ?_
    intro S hS
    have hs := hS.trans (Finset.filter_subset _ _)
    have h := hodds u S hs
    simp only [controlledMixture, Bool.false_eq_true, ↓reduceIte, one_mul] at h
    rw [mul_left_comm, mul_left_comm (d u), mul_right_inj' (hb u S hs),
      Finset.mul_sum, Finset.mul_sum] at h
    simpa only [Finset.prod_mul_distrib, mul_assoc, mul_left_comm, mul_comm] using h
  have cover : s ⊆ changed false ∪ changed true := by
    intro j hj
    by_cases h : t false j = b j
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,
        fun e => hne j hj (h.trans e.symm)⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h⟩)
  have hc := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have h₀ := bound false
  have h₁ := bound true
  omega

omit [Nonempty H] in
/-- An exact representation of the switched product with `N` nonidentity multipliers
and positive reference weights needs at least `1 + ⌈N / 4⌉` hidden states. In particular,
`m` hidden bits give `N + 4 ≤ 4 * 2 ^ m` by `Fintype.card_fun`. -/
theorem card_add_four_le_of_and_product [Fintype J] (t : J → K)
    (ht : ∀ j, t j ≠ 1) (base : Bool → Finset J → K)
    (w : Bool → Bool → H → K) (b : J → K) (z : Bool → H → J → K)
    (hw : ∀ u i, 0 < w u false i) (hz : ∀ u i j, 0 < z u i j)
    (h : ∀ u v S, controlledMixture base w b z u v S =
      if u && v then ∏ j ∈ S, t j else 1) :
    Fintype.card J + 4 ≤ 4 * Fintype.card H := by
  let _ : Nonempty H := by
    by_contra hn
    let _ : IsEmpty H := not_nonempty_iff.mp hn
    have hh := h false false ∅
    simp [controlledMixture] at hh
  have hb (u : Bool) (S : Finset J) : base u S ≠ 0 := by
    intro e
    simpa [controlledMixture, e] using h u false S
  have hi := card_add_four_le_of_product_odds base w b z
    (fun u j => if u then t j else 1) (fun _ => 1) Finset.univ (fun u S _ => hb u S) hw
    (fun u i j _ => hz u i j)
    (fun j _ => (ht j).symm) (by
      intro u S _
      cases u <;> simp [h])
  simpa only [Finset.card_univ] using hi

/- Write the even powers of a polynomial as a function of the square of its argument. -/
private def evenEval {n : ℕ} (p : Fin n → K) (x : K) : K :=
  ∑ i, p i * (x ^ 2) ^ i.val

private theorem extend_coefficients {r : ℕ} (p q : Fin (r + 1) → K)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∃ w : Fin (r + 2) → K, (∀ i, 0 < w i) ∧
      ∀ x, evenEval w x = evenEval p x + evenEval q x * x ^ 2 := by
  let f : Fin (r + 2) → K := Fin.snoc p 0
  let g : Fin (r + 2) → K := Fin.cons 0 q
  have hf (i) : 0 ≤ f i := by
    cases i using Fin.lastCases with
    | last => simp [f]
    | cast i => simpa [f] using (hp i).le
  refine ⟨fun i => f i + g i, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [f, g] using hp 0
    | succ i => exact add_pos_of_nonneg_of_pos (hf _) (by simpa [g] using hq i)
  · intro x
    simp only [evenEval, add_mul, Finset.sum_add_distrib]
    rw [Fin.sum_univ_castSucc (fun i => f i * (x ^ 2) ^ i.val),
      Fin.sum_univ_succ (fun i => g i * (x ^ 2) ^ i.val)]
    simp [f, g, pow_succ, Finset.sum_mul, mul_assoc]

/-- The even and odd coefficients (with signs removed) of the polynomial with roots
`1, c, ..., c ^ (2*r)`. Add two roots at a time to preserve strict positivity. -/
private theorem alternating_coefficients (r : ℕ) (c : K) (hc : 0 < c) :
    ∃ p q : Fin (r + 1) → K, (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧
      ∀ x, evenEval p x - x * evenEval q x =
        ∏ k ∈ Finset.range (2 * r + 1), (c ^ k - x) := by
  induction r with
  | zero =>
    exact ⟨fun _ => 1, fun _ => 1, fun _ => one_pos, fun _ => one_pos,
      fun x => by simp [evenEval]⟩
  | succ r ih =>
    obtain ⟨p, q, hp, hq, he⟩ := ih
    let a := c ^ (2 * r + 1)
    let b := c ^ (2 * r + 2)
    have ha : 0 < a := pow_pos hc _
    have hb : 0 < b := pow_pos hc _
    obtain ⟨P, hP, hPe⟩ := extend_coefficients
      (fun i => a * b * p i) (fun i => p i + (a + b) * q i)
      (fun i => mul_pos (mul_pos ha hb) (hp i))
      (fun i => add_pos (hp i) (mul_pos (add_pos ha hb) (hq i)))
    obtain ⟨Q, hQ, hQe⟩ := extend_coefficients
      (fun i => a * b * q i + (a + b) * p i) q
      (fun i => add_pos (mul_pos (mul_pos ha hb) (hq i))
        (mul_pos (add_pos ha hb) (hp i))) hq
    refine ⟨P, Q, hP, hQ, fun x => ?_⟩
    rw [hPe, hQe, show 2 * (r + 1) + 1 = 2 * r + 1 + 1 + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ, ← he]
    change _ = (evenEval p x - x * evenEval q x) * (a - x) * (b - x)
    simp only [evenEval, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring

private theorem balanced_weights (r : ℕ) (c : K) (hc : 0 < c) :
    ∃ p q z : Fin (r + 1) → K, (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧ (∀ i, 0 < z i) ∧
      ∀ k ≤ 2 * r, (∑ i, p i * z i ^ k) = c ^ k * ∑ i, q i * z i ^ k := by
  obtain ⟨p, q, hp, hq, he⟩ := alternating_coefficients r c hc
  refine ⟨p, q, fun i => (c ^ 2) ^ i.val, hp, hq, fun i => pow_pos (pow_pos hc _) _, ?_⟩
  intro k hk
  have hk' := he (c ^ k)
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) (sub_self _),
    sub_eq_zero] at hk'
  have comm (i : Fin (r + 1)) : ((c ^ 2) ^ i.val) ^ k = ((c ^ k) ^ 2) ^ i.val := by
    simp only [← pow_mul]
    ac_rfl
  simpa only [comm, evenEval] using hk'

private theorem two_blocks [Fintype J] (r : ℕ) (h : Fintype.card J ≤ 4 * r) :
    ∃ color : J → Bool, ∀ (S : Finset J) (u : Bool),
      (S.filter fun j => color j = u).card ≤ 2 * r := by
  have hcard : Fintype.card J ≤ Fintype.card (Bool × Fin (2 * r)) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun j => (e j).1, fun S u => ?_⟩
  have hi : Set.InjOn (fun j => (e j).2) ↑(S.filter fun j => (e j).1 = u) := by
    intro i hi j hj he
    exact e.injective (Prod.ext ((Finset.mem_filter.mp hi).2.trans
      (Finset.mem_filter.mp hj).2.symm) he)
  exact (Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hi).trans
    (by simp)

/-- The bound is sharp in `controlledMixture` for equal nonidentity multipliers. The
construction uses state effects depending on `u` and an unrestricted common factor.
Both features matter for interpreting the model. -/
theorem exists_positive_controlledMixture_iff [Fintype J] (r : ℕ) (c : K)
    (hc : 0 < c) (hc1 : c ≠ 1) :
    (∃ (base : Bool → Finset J → K) (w : Bool → Bool → Fin (r + 1) → K)
        (b : J → K) (z : Bool → Fin (r + 1) → J → K),
      (∀ u S, 0 < base u S) ∧ (∀ u v i, 0 < w u v i) ∧ (∀ j, 0 < b j) ∧
      (∀ u i j, 0 < z u i j) ∧ ∀ u v S, controlledMixture base w b z u v S =
        if u && v then c ^ S.card else 1) ↔ Fintype.card J ≤ 4 * r := by
  constructor
  · rintro ⟨base, w, b, z, _, hw, _, hz, h⟩
    have hi := card_add_four_le_of_and_product (fun _ : J => c) (fun _ => hc1)
      base w b z (fun u => hw u false) hz (by simpa only [Finset.prod_const] using h)
    rw [Fintype.card_fin] at hi
    omega
  intro h
  obtain ⟨color, hcolor⟩ := two_blocks r h
  obtain ⟨p, q, t, hp, hq, ht, he⟩ := balanced_weights r c hc
  let w (u v : Bool) (i) := if u = v then p i else q i
  let b (j) := if color j = false then c else 1
  let z (u : Bool) (i) (j) := if color j = u then t i else 1
  have hw (u v i) : 0 < w u v i := by
    dsimp only [w]
    split
    · exact hp i
    · exact hq i
  have hz (u i j) : 0 < z u i j := by
    dsimp only [z]
    split
    · exact ht i
    · exact one_pos
  let A (u v : Bool) (S : Finset J) := ∑ i, w u v i * ∏ j ∈ S, z u i j
  have ha (u S) : 0 < A u false S := Finset.sum_pos
    (fun i _ => mul_pos (hw u false i) (Finset.prod_pos fun j _ => hz u i j))
    Finset.univ_nonempty
  refine ⟨fun u S => (A u false S)⁻¹, w, b, z, fun u S => inv_pos.mpr (ha u S), hw,
    fun j => ?_, hz, fun u v S => ?_⟩
  · dsimp only [b]
    split
    · exact hc
    · exact one_pos
  cases v
  · simpa only [controlledMixture, Bool.false_eq_true, ↓reduceIte, one_mul, Bool.and_false]
      using inv_mul_cancel₀ (ha u S).ne'
  have ratio : (∏ j ∈ S, b j) * A u true S = A u false S * (if u then c ^ S.card else 1) := by
    let n (v : Bool) := (S.filter fun j => color j = v).card
    have hn : n false + n true = S.card := by
      simpa [n] using S.card_filter_add_card_filter_not (fun j => color j = false)
    have prod (v : Bool) (a : K) : (∏ j ∈ S, if color j = v then a else 1) = a ^ n v := by
      rw [← Finset.prod_filter, Finset.prod_const]
    have hm := he (n u) (hcolor S u)
    simp only [b, A, z, prod]
    cases u
    · simpa [w] using hm.symm
    · simp only [w, Bool.true_eq_false, ↓reduceIte, hm, ← hn, pow_add]
      ac_rfl
  have hh := congrArg (fun v => (A u false S)⁻¹ * v) ratio
  rw [inv_mul_cancel_left₀ (ha u S).ne'] at hh
  simpa only [controlledMixture, Bool.and_true, ↓reduceIte, Finset.prod_mul_distrib,
    A, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hh

end Cslib.BitString

