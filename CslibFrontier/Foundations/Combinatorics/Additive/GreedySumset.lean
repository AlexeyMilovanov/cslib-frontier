/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Greedy covers in terms of the size of the sumset

Pick an uncovered sum and select both endpoints of any representation. Each new
sum has no representation using a previously selected endpoint. This order
condition becomes a tricolored sum-free condition on words with fixed letter
counts. A linear map isolates at least half the target sums from all competing
pair sums. Thus the dimension used by the slice rank bound depends only on the
number of distinct sums in the power.

The estimate in terms of the pair sumset and the variable distinguished part
are original claims. The ambient-dimension cover is due to Ellenberg.

The original result `mixed_pow_le` treats a tricolored sum-free family over two
prime fields. The two linear maps
must also avoid collisions between sums agreeing in one coordinate. The sum of
the products of the row and column sizes over marked cells is at most the square
of the sumset size. Grouping cells by scale therefore allows the two maps to be
chosen with small joint image. This gives a quantitative bound for mixed primes
without a subgroup covering theorem.

## Main results

* `Cslib.GreedySumset.length_bound` bounds ordered triples with a distinguished
  part that may vary with the index.
* `Cslib.GreedySumset.exists_cover` gives a two-sided cover satisfying the finite
  power estimate simultaneously for all powers and admissible dimensions.
* `Cslib.GreedySumset.mixed_pow_le` bounds a tricolored family by a power of
  the pair sumset size over a product of two prime fields. Its exponent inputs
  can be certified by
  `Cslib.Combinatorics.SliceRankMethod.lowDegMonomialCount_pow_le_of_weight`.

## References

* [J. S. Ellenberg, *Sumsets as unions of sumsets of subsets*, Theorem 1 and
  Question 7][Ellenberg2017Sumsets]
-/

open Finset Matrix
open scoped Pointwise

namespace Cslib.GreedySumset

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

private theorem zero_count [DecidableEq ι] (v : ι → ZMod p) (hv : v ≠ 0) (k : ℕ) :
    #{M : Matrix (Fin k) ι (ZMod p) | M *ᵥ v = 0} * p ^ k =
      Fintype.card (Matrix (Fin k) ι (ZMod p)) := by
  have hr : #{M : Fin k → ι → ZMod p | ∀ i, M i ⬝ᵥ v = 0} = #{r | r ⬝ᵥ v = 0} ^ k := by
    rw [← Fintype.card_piFinset_const]
    exact congrArg Finset.card (Finset.ext fun M => by simp [Fintype.mem_piFinset])
  change #{M : Fin k → ι → ZMod p | _} * _ = Fintype.card (Fin k → ι → ZMod p)
  simpa only [funext_iff, mulVec, Pi.zero_apply, hr, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, mul_pow] using congrArg (· ^ k) (card_filter_dotProduct_eq_mul_card hv 0)

variable {k : ℕ}

private theorem avoid {α R : Type*} [Fintype α] [Fintype R] [Nonempty R]
    (bad : α → Finset R) (hbad : ∀ i, 2 * #(bad i) ≤ Fintype.card R) :
    ∃ (M : R) (S : Finset α), Fintype.card α ≤ 2 * #S ∧ ∀ i ∈ S, M ∉ bad i := by
  classical
  let B (M : R) := univ.filter fun i => M ∈ bad i
  obtain ⟨M, _, hm⟩ := exists_le_of_sum_le (s := univ) (f := fun M => 2 * #(B M))
    (g := fun _ => Fintype.card α) univ_nonempty (by
      have h := sum_le_sum (s := univ) fun i _ => hbad i
      rw [← mul_sum, sum_const, card_univ, smul_eq_mul] at h ⊢
      simp only [B, card_filter]
      rw [sum_comm, mul_comm (Fintype.card R)]
      simpa only [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id] using h)
  refine ⟨M, (B M)ᶜ, by rw [card_compl]; omega, ?_⟩
  exact fun i hi he => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, he⟩)

variable {q l : ℕ} [Fact q.Prime] {κ : Type*} [Fintype κ]

private abbrev Maps (p k : ℕ) (ι : Type*) := Matrix (Fin k) ι (ZMod p)

open scoped Classical in
private noncomputable def hit (k : ℕ) (v w : ι → ZMod p) : Finset (Maps p k ι) :=
  univ.filter fun M => M *ᵥ (v - w) = 0

private theorem isolate {α : Type*} [Fintype α] (z : α → ι → ZMod p)
    (W : Finset (ι → ZMod p)) (hk : 2 * #W ≤ p ^ k) :
    ∃ (M : Matrix (Fin k) ι (ZMod p)) (S : Finset α), Fintype.card α ≤ 2 * #S ∧
      ∀ i ∈ S, ∀ w ∈ W, M *ᵥ w = M *ᵥ z i → w = z i := by
  classical
  let R := Maps p k ι
  let bad (i : α) : Finset R := (W.erase (z i)).biUnion fun w =>
    hit k w (z i)
  have hbad (i : α) : 2 * #(bad i) ≤ Fintype.card R := by
    let U (w : ι → ZMod p) := hit k w (z i)
    have h : #(bad i) * p ^ k ≤ #(W.erase (z i)) * Fintype.card R := by
      refine (Nat.mul_le_mul_right _ (card_biUnion_le (s := W.erase (z i)) (t := U))).trans ?_
      rw [sum_mul]
      simp only [U, hit]
      rw [sum_congr rfl (fun w hw =>
        zero_count (w - z i) (sub_ne_zero.mpr (mem_erase.mp hw).1) k), sum_const, smul_eq_mul]
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fact.out : p.Prime).pos k)
    have hw := (Nat.mul_le_mul_left 2 (card_le_card (erase_subset (z i) W))).trans hk
    calc
      _ ≤ 2 * #(W.erase (z i)) * Fintype.card R := by
        simpa [mul_assoc] using Nat.mul_le_mul_left 2 h
      _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right (Fintype.card R) hw
  obtain ⟨M, S, hs, hi⟩ := avoid bad hbad
  refine ⟨M, S, hs, ?_⟩
  intro i hmem w hw he
  by_contra hn
  exact hi i hmem (mem_biUnion.mpr
    ⟨w, mem_erase.mpr ⟨hn, hw⟩, mem_filter.mpr ⟨mem_univ _, by rw [mulVec_sub, he, sub_self]⟩⟩)

open scoped Classical in
private theorem hit_count (k : ℕ) (v w : ι → ZMod p) :
    #(hit k v w) * p ^ k = Fintype.card (Maps p k ι) * (if v = w then p ^ k else 1) := by
  split
  · subst w
    simp [hit]
  · rw [mul_one]
    exact zero_count _ (sub_ne_zero.mpr (by assumption)) _

open scoped Classical in
private theorem joint_count (k l : ℕ) (v w : (ι → ZMod p) × (κ → ZMod q)) (h : v ≠ w) :
    #(hit k v.1 w.1 ×ˢ hit l v.2 w.2) * (p ^ k * q ^ l) ≤
      Fintype.card (Maps p k ι × Maps q l κ) *
        (1 + (if v.1 = w.1 then p ^ k else 0) + if v.2 = w.2 then q ^ l else 0) := by
  rw [card_product, mul_mul_mul_comm, hit_count, hit_count, Fintype.card_prod,
    mul_mul_mul_comm]
  apply Nat.mul_le_mul_left
  split_ifs <;> simp_all
  grind

open scoped Classical in
private theorem joint_bad (k l : ℕ) (W : Finset ((ι → ZMod p) × (κ → ZMod q)))
    (z : (ι → ZMod p) × (κ → ZMod q)) (hv : 8 * #W ≤ p ^ k * q ^ l)
    (hp : 8 * #{w ∈ W | w.2 = z.2} ≤ p ^ k) (hq : 8 * #{w ∈ W | w.1 = z.1} ≤ q ^ l) :
    2 * #((W.erase z).biUnion fun w => hit k w.1 z.1 ×ˢ hit l w.2 z.2) ≤
      Fintype.card (Maps p k ι × Maps q l κ) := by
  -- Collisions cost 1/(PQ) off both axes, 1/Q in a row and 1/P in a column.
  let C (v : (ι → ZMod p) × (κ → ZMod q)) :=
    1 + (if v.1 = z.1 then p ^ k else 0) + if v.2 = z.2 then q ^ l else 0
  let R := Fintype.card (Maps p k ι × Maps q l κ)
  have hc : 2 * ∑ v ∈ W, C v ≤ p ^ k * q ^ l := by
    unfold C
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    have h₁ := Nat.mul_le_mul_right (q ^ l) hp
    have h₂ := Nat.mul_le_mul_right (p ^ k) hq
    rw [mul_comm (q ^ l)] at h₂
    simp only [mul_assoc] at h₁ h₂
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos k)
    (pow_pos (Fact.out : q.Prime).pos l))
  rw [mul_assoc]
  refine le_trans (b := 2 * (R * ∑ v ∈ W, C v)) (Nat.mul_le_mul_left 2 ?_) ?_
  · refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul, mul_sum]
    exact (sum_le_sum fun v hv => joint_count k l v z (mem_erase.mp hv).1).trans
      (sum_le_sum_of_subset (erase_subset _ _))
  · rw [mul_left_comm]
    exact Nat.mul_le_mul_left R hc

open Combinatorics.SliceRankMethod

-- Both ambient bounds apply to the same surviving indices.
private theorem mixed_rank {J : Type*} [Fintype J]
    (x y z : J → (Fin k → ZMod p) × (Fin l → ZMod q))
    (hd : ∀ i j u, x i + y j + z u = 0 ↔ i = j ∧ j = u) :
    Fintype.card J ≤ 3 * min (lowDegMonomialCount p k * q ^ l)
      (lowDegMonomialCount q l * p ^ k) := by
  let e := (Fintype.equivFin J).symm
  have h (i j u) := hd (e i) (e j) (e u)
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    e.injective.eq_iff] at h
  rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min <;> rw [← mul_assoc]
  · simpa [Fintype.card_fun, ZMod.card] using card_tricoloredSumFree_prod_le_lowDeg p
      (fun i => (x (e i)).1) (fun i => (y (e i)).1) (fun i => (z (e i)).1)
      (fun i => (x (e i)).2) (fun i => (y (e i)).2) (fun i => (z (e i)).2) h
  · simpa [Fintype.card_fun, ZMod.card] using card_tricoloredSumFree_prod_le_lowDeg q
      (fun i => (x (e i)).2) (fun i => (y (e i)).2) (fun i => (z (e i)).2)
      (fun i => (x (e i)).1) (fun i => (y (e i)).1) (fun i => (z (e i)).1)
      (fun i j u => and_comm.trans (h i j u))

open scoped Classical in
private theorem mixed_compress {J : Type*} [Fintype J]
    (x y z : J → (ι → ZMod p) × (κ → ZMod q))
    (W : Finset ((ι → ZMod p) × (κ → ZMod q))) (hW : ∀ i j, x i + y j ∈ W)
    (hd : ∀ i j u, x i + y j + z u = 0 ↔ i = j ∧ j = u)
    (hv : 8 * #W ≤ p ^ k * q ^ l)
    (h : ∀ i, 8 * #{w ∈ W | w.2 = (-z i).2} ≤ p ^ k ∧
      8 * #{w ∈ W | w.1 = (-z i).1} ≤ q ^ l) :
    Fintype.card J ≤ 6 * min (lowDegMonomialCount p k * q ^ l)
      (lowDegMonomialCount q l * p ^ k) := by
  let bad (i : J) := (W.erase (-z i)).biUnion fun w =>
    hit k w.1 (-z i).1 ×ˢ hit l w.2 (-z i).2
  obtain ⟨⟨P, Q⟩, S, hs, hi⟩ :=
    avoid bad (fun i => joint_bad k l W _ hv (h i).1 (h i).2)
  let F (a : (ι → ZMod p) × (κ → ZMod q)) := (P *ᵥ a.1, Q *ᵥ a.2)
  have hu : ∀ i j u : S, F (x i) + F (y j) + F (z u) = 0 ↔ i = j ∧ j = u := by
    intro i j u
    rw [← Subtype.val_inj, ← Subtype.val_inj, ← hd]
    constructor
    · intro he
      rw [add_eq_zero_iff_eq_neg]
      by_contra hn
      refine hi _ u.property (mem_biUnion.mpr ⟨_, mem_erase.mpr ⟨hn, hW i j⟩, ?_⟩)
      simpa [hit, Prod.ext_iff, F, sub_eq_add_neg, mulVec_add] using he
    · intro he
      simpa [F, mulVec_add] using congrArg F he
  have ht := mixed_rank (fun i : S => F (x i)) (fun i : S => F (y i))
    (fun i : S => F (z i)) hu
  rw [Fintype.card_coe] at ht
  omega

-- A marked cell is determined by any point in its column and any
-- point in its row. Thus the corresponding rectangles are disjoint.
private theorem grid_mass {A B I : Type*} [DecidableEq A] [DecidableEq B] [Fintype I]
    (W : Finset (A × B)) (τ : I → A × B) (hinj : Function.Injective τ) :
    (∑ i, #{w ∈ W | w.2 = (τ i).2} * #{w ∈ W | w.1 = (τ i).1}) ≤ #W ^ 2 := by
  let R (i : I) := {w ∈ W | w.2 = (τ i).2} ×ˢ {w ∈ W | w.1 = (τ i).1}
  have h : #(univ.sigma R) ≤ #(W ×ˢ W) := by
    refine card_le_card_of_injOn (fun u => u.2) ?_ ?_
    · rintro ⟨i, x, y⟩ hu
      obtain ⟨hx, hy⟩ := mem_product.mp (mem_sigma.mp hu).2
      exact mem_product.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hy).1⟩
    · rintro ⟨i, u⟩ hi ⟨j, v⟩ hj (rfl : u = v)
      obtain ⟨hx, hy⟩ := mem_product.mp (mem_sigma.mp hi).2
      obtain ⟨hx', hy'⟩ := mem_product.mp (mem_sigma.mp hj).2
      have e := hinj (show τ i = τ j from Prod.ext
        ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hy').2)
        ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2))
      rw [e]
  simpa only [card_sigma, R, card_product, sq] using h

-- Discard cells with unusually large rectangles, then take a largest
-- class of cells by binary column scale.
private theorem grid_bucket {I : Type*} [Fintype I] [Nonempty I] (M : ℕ)
    (u v : I → ℕ) (hu : ∀ i, 0 < u i) (hm : ∀ i, u i ≤ M)
    (h : (∑ i, u i * v i) ≤ M ^ 2) :
    ∃ (S : Finset I) (a : ℕ), Fintype.card I ≤ 2 * (Nat.log 2 M + 1) * #S ∧
      0 < a ∧ a ≤ M ∧ ∀ i ∈ S, u i ≤ 2 * a ∧ v i * (Fintype.card I * a) ≤ 2 * M ^ 2 := by
  classical
  let n := Fintype.card I
  let P (i : I) := n * (u i * v i) ≤ 2 * M ^ 2
  let T := univ.filter P
  have hT : n ≤ 2 * #T := by
    have hM : 0 < M := (hu (Classical.arbitrary I)).trans_le (hm _)
    have hsum := sum_le_sum (s := univ) fun i _ =>
      show 2 * M ^ 2 ≤ (if P i then 2 * M ^ 2 else 0) + n * (u i * v i) by
        unfold P
        split <;> omega
    rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← sum_filter, sum_const,
      smul_eq_mul, ← mul_sum] at hsum
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2) hM)
    change n * (2 * M ^ 2) ≤ #T * (2 * M ^ 2) + _ at hsum
    linarith only [hsum, Nat.mul_le_mul_left n h]
  let f i := Nat.log 2 (u i)
  let U b := T.filter fun i => f i = b
  have ht : T.Nonempty := card_pos.mp (by
    have : 0 < n := Fintype.card_pos
    omega)
  obtain ⟨b, hb, hmax⟩ := (T.image f).exists_max_image (fun b => #(U b)) (ht.image f)
  have hU := T.card_le_mul_card_image (f := f) #(U b) hmax
  have hsize : #(T.image f) ≤ Nat.log 2 M + 1 := by
    rw [← card_range (Nat.log 2 M + 1)]
    exact card_le_card (image_subset_iff.mpr fun i _ =>
      mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hm i))))
  refine ⟨U b, 2 ^ b, ?_, by positivity, ?_, ?_⟩
  · linarith only [hT, hU, Nat.mul_le_mul_left #(U b) hsize]
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    exact (Nat.pow_log_le_self 2 (hu i).ne').trans (hm i)
  · intro i hi
    obtain ⟨hit, rfl⟩ := mem_filter.mp hi
    have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u i)
    rw [pow_succ'] at hx
    refine ⟨hx.le, le_trans ?_ (show n * (u i * v i) ≤ _ from (mem_filter.mp hit).2)⟩
    rw [mul_comm (v i), mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (hu i).ne'))

private theorem grid_scale (n M a p q : ℕ) (hn : 0 < n) (hm : n ≤ M) (ha : 0 < a)
    (ha' : a ≤ M) (hp : 1 < p) (hq : 1 < q) :
    ∃ k l : ℕ, n * (p ^ k * q ^ l) ≤ 256 * p * q * M ^ 2 ∧ 8 * M ≤ p ^ k * q ^ l ∧
      16 * a ≤ p ^ k ∧ 16 * M ^ 2 ≤ q ^ l * (n * a) := by
  let t := 16 * M ^ 2 / (n * a)
  have he := Nat.mul_pos hn ha
  have hd : 0 < t := Nat.div_pos (by nlinarith [Nat.mul_le_mul hm ha']) he
  let k := (Nat.log p (16 * a)).succ
  let l := (Nat.log q t).succ
  have h₁ : 16 * a ≤ p ^ k := (Nat.lt_pow_succ_log_self hp _).le
  have h₂ : 16 * M ^ 2 ≤ q ^ l * (n * a) :=
    ((Nat.div_lt_iff_lt_mul he).mp (Nat.lt_pow_succ_log_self hq _)).le
  refine ⟨k, l, ?_, ?_, h₁, h₂⟩
  · have hk : p ^ k ≤ p * (16 * a) := by
      rw [show k = _ + 1 from rfl, pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
    have hl : q ^ l * (n * a) ≤ q * (16 * M ^ 2) := by
      rw [show l = _ + 1 from rfl, pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le he).mp (Nat.pow_log_le_self q hd.ne'))
    linarith only [Nat.mul_le_mul_left n (Nat.mul_le_mul_right (q ^ l) hk),
      Nat.mul_le_mul_left (16 * p) hl]
  · apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [Nat.mul_le_mul_right M hm, h₂, Nat.mul_le_mul_left n
      (Nat.mul_le_mul_right (q ^ l) h₁), Nat.zero_le (M ^ 2)]

open scoped Classical in
private theorem grid {A B I : Type*} [DecidableEq A] [DecidableEq B] [Fintype I] [Nonempty I]
    (W : Finset (A × B)) (τ : I → A × B) (hinj : Function.Injective τ)
    (hmem : ∀ i, τ i ∈ W) (p q : ℕ) (hp : 1 < p) (hq : 1 < q) :
    ∃ (S : Finset I) (k l : ℕ), Fintype.card I ≤ 2 * (Nat.log 2 #W + 1) * #S ∧
      Fintype.card I * (p ^ k * q ^ l) ≤ 256 * p * q * #W ^ 2 ∧ 8 * #W ≤ p ^ k * q ^ l ∧
      ∀ i ∈ S, 8 * #{w ∈ W | w.2 = (τ i).2} ≤ p ^ k ∧
        8 * #{w ∈ W | w.1 = (τ i).1} ≤ q ^ l := by
  let u i := #{w ∈ W | w.2 = (τ i).2}
  let v i := #{w ∈ W | w.1 = (τ i).1}
  have hm : Fintype.card I ≤ #W := by
    rw [← card_univ]
    exact card_le_card_of_injOn τ (fun i _ => hmem i) hinj.injOn
  obtain ⟨S, a, hs, ha, ha', hu⟩ := grid_bucket #W u v
    (fun i => card_pos.mpr ⟨τ i, mem_filter.mpr ⟨hmem i, rfl⟩⟩)
    (fun i => card_filter_le _ _) (grid_mass W τ hinj)
  obtain ⟨k, l, ht, hw, hk, hl⟩ := grid_scale (Fintype.card I) #W a p q
    Fintype.card_pos hm ha ha' hp hq
  refine ⟨S, k, l, hs, ht, hw, ?_⟩
  intro i hi
  obtain ⟨h₁, h₂⟩ := hu i hi
  change 8 * u i ≤ _ ∧ 8 * v i ≤ _
  refine ⟨by omega, Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (Fintype.card_pos (α := I)) ha)⟩
  rw [mul_assoc]
  omega

omit [Fintype ι] [Fintype κ] in
/-- A bound in terms of the pair sumset alone for tricolored sum-free families over
two prime fields. The dimensions of the two compressed factors are chosen jointly.
The primes need not be distinct. -/
private theorem mixed_bound {J : Type*} [Fintype J] [Finite ι] [Finite κ]
    (x y z : J → (ι → ZMod p) × (κ → ZMod q))
    (W : Finset ((ι → ZMod p) × (κ → ZMod q))) (hW : ∀ i j, x i + y j ∈ W)
    (hd : ∀ i j u, x i + y j + z u = 0 ↔ i = j ∧ j = u) :
    ∃ k l : ℕ, Fintype.card J * (p ^ k * q ^ l) ≤ 256 * p * q * #W ^ 2 ∧
      Fintype.card J ≤ 12 * (Nat.log 2 #W + 1) *
        min (lowDegMonomialCount p k * q ^ l) (lowDegMonomialCount q l * p ^ k) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  cases isEmpty_or_nonempty J with
  | inl he => exact ⟨0, 0, by simp, by simp⟩
  | inr he =>
    have hinj : Function.Injective (fun i => -z i) := by
      intro i j e
      have eq : z i = z j := neg_injective e
      exact ((hd i i j).mp (by rw [← eq]; exact (hd i i i).mpr ⟨rfl, rfl⟩)).2
    have hmem (i : J) : -z i ∈ W := by
      rw [← add_eq_zero_iff_eq_neg.mp ((hd i i i).mpr ⟨rfl, rfl⟩)]
      exact hW i i
    obtain ⟨S, k, l, hs, hsize, hv, h⟩ := grid W _ hinj hmem p q
      (Fact.out : p.Prime).one_lt (Fact.out : q.Prime).one_lt
    have ht := mixed_compress (fun i : S => x i) (fun i : S => y i) (fun i : S => z i)
      W (fun i j => hW i j) (by intro i j u; rw [hd, Subtype.val_inj, Subtype.val_inj])
      hv (fun i => h _ i.property)
    rw [Fintype.card_coe] at ht
    refine ⟨k, l, hsize, hs.trans ?_⟩
    linarith only [Nat.mul_le_mul_left (2 * (Nat.log 2 #W + 1)) ht]

-- Tensor powers remove a polynomial loss. Taking t = (v+1)sd makes a
-- strict gap grow at least as fast as (2^s)^d relative to v^t.
private theorem remove_loss {u v C d : ℕ}
    (h : ∀ t : ℕ, u ^ t ≤ (C * (t + 1)) ^ d * v ^ t) : u ≤ v := by
  by_cases hd : d = 0
  · simpa [hd] using h 1
  by_contra! hu
  by_cases hv : v = 0
  · have := h 1
    simp [hv] at this
    omega
  have grow (n : ℕ) : (v + n + 1) * v ^ n ≤ u ^ (n + 1) := by
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      rw [pow_succ v, pow_succ u (n + 1), mul_left_comm, ← mul_assoc]
      exact le_trans (by nlinarith only [Nat.zero_le n, Nat.zero_le (v ^ n)])
        (Nat.mul_le_mul ih (show v + 1 ≤ u from hu))
  have h₂ : 2 * v ^ (v + 1) ≤ u ^ (v + 1) := by
    rw [pow_succ v]
    nlinarith only [grow v, Nat.zero_le (v ^ v)]
  let R := C * ((v + 1) * d + 1)
  let a := 3 * R + 1
  let s := a + a
  have hs : C * ((v + 1) * (s * d) + 1) < 2 ^ s := by
    have ha : a < 2 ^ a := Nat.lt_two_pow_self
    calc
      _ ≤ R * (s + 1) := by unfold R; ring_nf; omega
      _ < a * a := by unfold s a; nlinarith
      _ ≤ _ := by rw [show s = a + a from rfl, pow_add]; exact Nat.mul_le_mul ha.le ha.le
  have H := Nat.pow_le_pow_left h₂ (s * d)
  rw [← pow_mul u] at H
  replace H := H.trans (h _)
  rw [mul_pow, ← pow_mul v, pow_mul 2] at H
  exact (Nat.pow_lt_pow_left hs hd).not_ge (Nat.le_of_mul_le_mul_right H
    (Nat.pow_pos (Nat.pos_of_ne_zero hv)))

-- Multiply the two slice-rank bounds with the complementary weights.
private theorem rank_trade {P Q X Y a b d : ℕ}
    (hx : X ^ (a + d) ≤ P ^ a) (hy : Y ^ (b + d) ≤ Q ^ b) :
    min (X * Q) (Y * P) ^ (a + b + d + d) ≤ (P * Q) ^ (a + b + d) := by
  rw [show a + b + d + d = a + d + (b + d) by omega, pow_add]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_left _ _) _)
    (Nat.pow_le_pow_left (min_le_right _ _) _)).trans ?_
  rw [mul_pow, mul_pow]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy)).trans
    (by simp only [mul_pow, pow_add]; exact le_of_eq (by ring))

private theorem eliminate_volume {n P Q X Y A B M r d : ℕ}
    (hv : n * (P * Q) ≤ B * M ^ 2) (hn : n ≤ A * min (X * Q) (Y * P))
    (hr : min (X * Q) (Y * P) ^ (r + d) ≤ (P * Q) ^ r) (hb : 0 < B) :
    n ^ (2 * r + d) ≤ (A * B) ^ (r + d) * (M ^ (2 * r)) := by
  calc
    _ = n ^ (r + d) * n ^ r := by rw [← pow_add]; ring_nf
    _ ≤ (A * min (X * Q) (Y * P)) ^ (r + d) * n ^ r :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
    _ ≤ A ^ (r + d) * ((P * Q) ^ r * n ^ r) := by
      rw [mul_pow, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
    _ ≤ A ^ (r + d) * ((B * M ^ 2) ^ r) := by
      rw [← mul_pow, mul_comm (P * Q)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
    _ ≤ _ := by
      rw [mul_pow B, mul_pow A, pow_mul, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega)))

-- One coordinate per nonzero test suffices, even for an infinite coordinate type.
private theorem test_coords {I J A : Type*} [Finite J] [Zero A] (f : J → I → A) :
    ∃ S : Finset I, ∀ j, (∀ i : S, f j i = 0) → f j = 0 := by
  classical
  let _ := Fintype.ofFinite J
  have h (j : {j // f j ≠ 0}) : ∃ i, f j.val i ≠ 0 := by
    by_contra! he
    exact j.property (funext he)
  choose g hg using h
  refine ⟨univ.image g, fun j hj => ?_⟩
  by_contra he
  exact hg ⟨j, he⟩ (hj ⟨_, mem_image_of_mem g (mem_univ ⟨j, he⟩)⟩)

omit [Fintype ι] [Fintype κ] in
/-- Original result. Transfer any pair of rational monomial-count savings to a power saving in
the size of the pair sumset. There is no multiplicative constant or dependence on
the ambient dimensions. For instance, over binary and ternary vector spaces the
weights 1/2 and 3/5 certify `a = b = 12` and `d = 1`, giving `m ^ 51 ≤ #W ^ 50`. -/
public theorem mixed_pow_le {J : Type*} [Fintype J]
    (x y z : J → (ι → ZMod p) × (κ → ZMod q))
    (W : Finset ((ι → ZMod p) × (κ → ZMod q))) (hW : ∀ i j, x i + y j ∈ W)
    (hd : ∀ i j u, x i + y j + z u = 0 ↔ i = j ∧ j = u)
    {a b d : ℕ}
    (hp : ∀ k, lowDegMonomialCount p k ^ (a + d) ≤ (p ^ k) ^ a)
    (hq : ∀ l, lowDegMonomialCount q l ^ (b + d) ≤ (q ^ l) ^ b) :
    Fintype.card J ^ (2 * (a + b + d) + d) ≤ #W ^ (2 * (a + b + d)) := by
  classical
  let test (j : J × J × J) := x j.1 + y j.2.1 + z j.2.2
  obtain ⟨S, hs⟩ := test_coords (fun j => (test j).1)
  obtain ⟨T, ht⟩ := test_coords (fun j => (test j).2)
  let B := 256 * p * q
  refine remove_loss (C := 12 * (#W + 1) * B) (d := a + b + d + d) fun t => ?_
  let lift (f : Fin t → (ι → ZMod p) × (κ → ZMod q)) :=
    (fun i : Fin t × S => (f i.1).1 i.2, fun i : Fin t × T => (f i.1).2 i.2)
  let V := univ.image (fun g : Fin t → W => lift (fun i => (g i).val))
  have hv : #V ≤ #W ^ t := card_image_le.trans (by simp)
  obtain ⟨k, l, hsize, hn⟩ := mixed_bound (fun u : Fin t → J => lift (x ∘ u))
    (fun u => lift (y ∘ u)) (fun u => lift (z ∘ u)) V
    (fun u v => mem_image.mpr ⟨fun i => ⟨_, hW (u i) (v i)⟩, mem_univ _, rfl⟩) (by
      intro u v w
      constructor
      · intro he
        have e (i : Fin t) := (hd (u i) (v i) (w i)).mp (Prod.ext
          (hs (u i, v i, w i) fun j => congrFun (congrArg Prod.fst he) (i, j))
          (ht (u i, v i, w i) fun j => congrFun (congrArg Prod.snd he) (i, j)))
        exact ⟨funext fun i => (e i).1, funext fun i => (e i).2⟩
      · rintro ⟨rfl, rfl⟩
        have e (i : Fin t) := (hd (u i) (u i) (u i)).mpr ⟨rfl, rfl⟩
        exact Prod.ext (funext fun i => congrFun (congrArg Prod.fst (e i.1)) i.2)
          (funext fun i => congrFun (congrArg Prod.snd (e i.1)) i.2))
  have hb : 0 < B := Nat.mul_pos (Nat.mul_pos (by decide) (Fact.out : p.Prime).pos)
    (Fact.out : q.Prime).pos
  have h := eliminate_volume hsize hn (rank_trade (hp k) (hq l)) hb
  rw [Fintype.card_fun, Fintype.card_fin, pow_right_comm _ t] at h
  have hlog : Nat.log 2 #V ≤ #W * t := by
    rw [← Nat.log_pow (by decide : 1 < 2) (#W * t), pow_mul]
    exact Nat.log_mono_right (hv.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  rw [pow_right_comm #W]
  refine h.trans (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) (Nat.pow_le_pow_left hv _))
  change 12 * (Nat.log 2 #V + 1) * B ≤ _
  rw [mul_right_comm _ B (t + 1), mul_assoc 12 (#W + 1)]
  exact Nat.mul_le_mul_right _ (by nlinarith)

variable {m t : ℕ}

private def hist (u : Fin t → Fin m) (i : Fin m) : ℕ := #{a | u a = i}

private theorem layer {u v w : Fin t → Fin m} (hv : hist u = hist v) (hw : hist u = hist w)
    (h : ∀ i, (∀ a, u a = i → i ≤ v a ∧ i ≤ w a) ∨
      (∀ a, v a = i → i ≤ u a ∧ i ≤ w a) ∨ (∀ a, w a = i → i ≤ u a ∧ i ≤ v a)) :
    u = v ∧ v = w := by
  -- Higher letters already agree. Equal counts upgrade each forced inclusion to equality.
  have agree (i : Fin m) : ∀ a, (u a = i ↔ v a = i) ∧ (u a = i ↔ w a = i) := by
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      have same (f g : Fin t → Fin m) (he : hist f = hist g)
          (hle : ∀ a, f a = i → i ≤ g a) (hgt : ∀ j > i, ∀ a, g a = j → f a = j) :
          ∀ a, f a = i ↔ g a = i := by
        suffices ({a | f a = i} : Finset _) = ({a | g a = i} : Finset _) by
          simpa using Finset.ext_iff.mp this
        refine eq_of_subset_of_card_le ?_ (congrFun he i).ge
        simp only [subset_iff, mem_filter, mem_univ, true_and]
        grind
      rcases h i with e | e | e
      · have := same u v hv (fun a ha => (e a ha).1) (by grind)
        have := same u w hw (fun a ha => (e a ha).2) (by grind)
        grind
      · have := same v u hv.symm (fun a ha => (e a ha).1) (by grind)
        have := same v w (hv.symm.trans hw) (fun a ha => (e a ha).2) (by grind)
        grind
      · have := same w u hw.symm (fun a ha => (e a ha).1) (by grind)
        have := same w v (hw.symm.trans hv) (fun a ha => (e a ha).2) (by grind)
        grind
  constructor <;> ext a <;> specialize agree (u a) a <;> grind

omit [Fintype ι] in
private theorem compress [Finite ι] {α : Type*} [Fintype α] (x y z : α → ι → ZMod p)
    (W : Finset (ι → ZMod p)) (hW : ∀ i j, x i + y j ∈ W) (hk : 2 * #W ≤ p ^ k)
    (hd : ∀ i j l, x i + y j + z l = 0 ↔ i = j ∧ j = l) :
    Fintype.card α ≤ 6 * lowDegMonomialCount p k := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨M, S, hs, hi⟩ := isolate (fun i => -z i) W hk
  let e := S.equivFin.symm
  have h := card_tricoloredSumFree_le_lowDeg p (fun i => M *ᵥ x (e i))
    (fun i => M *ᵥ y (e i)) (fun i => M *ᵥ z (e i)) (by
      intro i j l
      rw [← mulVec_add, add_eq_zero_iff_eq_neg, ← mulVec_neg,
        Iff.intro (hi _ (e l).property _ (hW (e i) (e j)))
          (congrArg (M *ᵥ ·)), ← add_eq_zero_iff_eq_neg, hd]
      simp [e])
  omega

omit [Fintype ι] in
private theorem power_bound [Finite ι] (x y z : Fin m → ι → ZMod p)
    (hd : ∀ i, x i + y i + z i = 0)
    (hg : ∀ i, (∀ j l, x i + y j + z l = 0 → i ≤ j ∧ i ≤ l) ∨
      (∀ j l, x j + y i + z l = 0 → i ≤ j ∧ i ≤ l) ∨
      (∀ j l, x j + y l + z i = 0 → i ≤ j ∧ i ≤ l))
    (W : Finset (ι → ZMod p)) (hW : ∀ i j, x i + y j ∈ W)
    (hk : 2 * #W ^ t ≤ p ^ k) (S : Finset (Fin t → Fin m))
    (hs : ∀ u ∈ S, ∀ v ∈ S, hist u = hist v) : #S ≤ 6 * lowDegMonomialCount p k := by
  classical
  let lift (f : Fin m → ι → ZMod p) (u : S) (a : Fin t × ι) := f (u.val a.1) a.2
  let V := univ.image fun g : Fin t → W => fun a : Fin t × ι => (g a.1).val a.2
  have hv : #V ≤ #W ^ t := card_image_le.trans (by simp)
  rw [← Fintype.card_coe]
  refine compress (lift x) (lift y) (lift z) V ?_ ((Nat.mul_le_mul_left 2 hv).trans hk) ?_
  · intro u v
    exact mem_image.mpr ⟨fun i => ⟨_, hW (u.val i) (v.val i)⟩, mem_univ _, rfl⟩
  intro u v w
  constructor
  · intro h
    have he (a : Fin t) : x (u.val a) + y (v.val a) + z (w.val a) = 0 :=
      funext fun b => congrFun h (a, b)
    have hvw := layer (hs _ u.property _ v.property) (hs _ u.property _ w.property) (by
      intro i
      rcases hg i with hx | hy | hz <;> grind)
    exact ⟨Subtype.ext hvw.1, Subtype.ext hvw.2⟩
  · rintro ⟨rfl, rfl⟩
    exact funext fun a => congrFun (hd (u.val a.1)) a.2

omit [Fintype ι] in
/-- In each zero-sum triple at least one occurrence has no solution using an earlier
occurrence from another part. Bound the length of any such sequence in terms of a
set containing the pair sums from the first two parts. Permuting the parts gives
the estimate for any of the three pair sumsets. -/
public theorem length_bound [Finite ι] (x y z : Fin m → ι → ZMod p)
    (hd : ∀ i, x i + y i + z i = 0)
    (hg : ∀ i, (∀ j l, x i + y j + z l = 0 → i ≤ j ∧ i ≤ l) ∨
      (∀ j l, x j + y i + z l = 0 → i ≤ j ∧ i ≤ l) ∨
      (∀ j l, x j + y l + z i = 0 → i ≤ j ∧ i ≤ l))
    (W : Finset (ι → ZMod p)) (hW : ∀ i j, x i + y j ∈ W)
    (t k : ℕ) (hk : 2 * #W ^ t ≤ p ^ k) :
    m ^ t ≤ (t + 1) ^ m * (6 * lowDegMonomialCount p k) := by
  let f (u : Fin t → Fin m) (i : Fin m) : Fin (t + 1) :=
    ⟨hist u i, Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩
  have h := (univ : Finset (Fin t → Fin m)).card_le_mul_card_image
    (f := f) (6 * lowDegMonomialCount p k) (by
      intro b _
      apply power_bound x y z hd hg W hW hk
      intro u hu v hv
      have he := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      exact funext fun i => congrArg Fin.val (congrFun he i))
  rw [mul_comm] at h
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
    h.trans (Nat.mul_le_mul_right _ (card_le_univ _))

private theorem maximal {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) :
    ∃ (m : ℕ) (x y : Fin m → G), (∀ i, x i ∈ A ∧ y i ∈ B) ∧
      (∀ i j l, x j + y l = x i + y i → i ≤ j ∧ i ≤ l) ∧
      A + B ⊆ (univ.image x + B) ∪ (A + univ.image y) := by
  classical
  let P (m : ℕ) := ∃ x y : Fin m → G, (∀ i, x i ∈ A ∧ y i ∈ B) ∧
    ∀ i j, (∀ b ∈ B, x j + b = x i + y i → i ≤ j) ∧ (∀ a ∈ A, a + y j = x i + y i → i ≤ j)
  have hb (m) (h : P m) : m ≤ #A := by
    obtain ⟨x, y, hxy, h⟩ := h
    have hi : Function.Injective x := fun i j e =>
      le_antisymm ((h i j).1 _ (hxy i).2 (by rw [e])) ((h j i).1 _ (hxy j).2 (by rw [e]))
    simpa [card_image_of_injective _ hi] using
      card_le_card (show univ.image x ⊆ A from image_subset_iff.mpr fun i _ => (hxy i).1)
  have h₀ : P 0 := ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let m := Nat.findGreatest P #A
  have hm : P m := Nat.findGreatest_spec (Nat.zero_le _) h₀
  obtain ⟨x, y, hxy, h⟩ := hm
  refine ⟨m, x, y, hxy, fun i j l he =>
    ⟨(h i j).1 _ (hxy l).2 he, (h i l).2 _ (hxy j).1 he⟩, ?_⟩
  intro s hs
  obtain ⟨a, ha, b, hb', rfl⟩ := mem_add.mp hs
  by_contra hn
  have hnew : P (m + 1) := by
    refine ⟨Fin.snoc x a, Fin.snoc y b, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using And.intro ha hb'
      | cast i => simpa using hxy i
    intro i j
    cases j using Fin.lastCases with
    | last => exact ⟨fun _ _ _ => Fin.le_last _, fun _ _ _ => Fin.le_last _⟩
    | cast j =>
      cases i using Fin.lastCases with
      | cast i => simpa using h i j
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        refine ⟨fun b' hb'' he => ?_, fun a' ha' he => ?_⟩
        · exact (hn (mem_union_left _ (mem_add.mpr
            ⟨_, mem_image_of_mem x (mem_univ j), _, hb'', he⟩))).elim
        · exact (hn (mem_union_right _ (mem_add.mpr
            ⟨_, ha', _, mem_image_of_mem y (mem_univ j), he⟩))).elim
  exact Nat.not_succ_le_self m (Nat.le_findGreatest (hb _ hnew) hnew)

/-- Cover the sumset with at most `m` representatives on each side. The dimension
parameter in the estimate depends only on the size of the sumset and the power. -/
public theorem exists_cover (A B : Finset (ι → ZMod p)) :
    ∃ (X Y : Finset (ι → ZMod p)) (m : ℕ), X ⊆ A ∧ Y ⊆ B ∧
      A + B = (X + B) ∪ (A + Y) ∧ #X ≤ m ∧ #Y ≤ m ∧
      ∀ t k : ℕ, 2 * #(A + B) ^ t ≤ p ^ k →
        m ^ t ≤ (t + 1) ^ m * (6 * lowDegMonomialCount p k) := by
  obtain ⟨m, x, y, hxy, h, hc⟩ := maximal A B
  have hx : univ.image x ⊆ A := image_subset_iff.mpr fun i _ => (hxy i).1
  have hy : univ.image y ⊆ B := image_subset_iff.mpr fun i _ => (hxy i).2
  refine ⟨_, _, m, hx, hy, Subset.antisymm hc (union_subset
    (add_subset_add hx Subset.rfl) (add_subset_add Subset.rfl hy)), ?_, ?_, ?_⟩
  · simpa using (card_image_le (s := univ) (f := x))
  · simpa using (card_image_le (s := univ) (f := y))
  exact length_bound x y (fun i => -(x i + y i)) (fun i => add_neg_cancel _)
    (fun i => Or.inr (Or.inr fun j l he => h i j l (by rwa [add_neg_eq_zero] at he)))
    (A + B) (fun i j => add_mem_add (hxy i).1 (hxy j).2)

end Cslib.GreedySumset
