/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.Combinatorics.CrossDistance
import CslibFrontier.Foundations.Data.BitString.WordOps

/-!
# Monotone functions on two middle layers

The lower and upper middle layers have weights `⌊n/2⌋` and `⌈n/2⌉`. On their product,
an intersection threshold gives a Hamming distance test, and any Boolean function
can be extended monotonically to the full product of cubes. These are library-original
applications of the geometry of the two layers.

## Main definitions

* `intersectionThreshold` accepts when the two strings share more than `n/4` ones.
* `sliceExtension` uses an arbitrary two-party function at total weight `n`.

## Main results

* `monotone_intersectionThreshold` and `monotone_sliceExtension` establish monotonicity
  in the product order.
* `min_card_le_of_intersectionThreshold` bounds both colors of monochromatic
  rectangles on the two layers by the same Hamming ball size.
* `sliceExtension_eq_of_mem_weightLayer` recovers the given function on the two layers.
-/

public section

namespace Cslib.Communication

open BitString Finset

variable {n : ℕ}

/-- A threshold over the `n` disjoint conjunctions, accepting strictly above `n / 4`. -/
@[expose] def intersectionThreshold (x y : BitString n) : Bool :=
  threshold n (n / 4 + 1) (fun i => x i && y i)

/-- Increasing either input preserves an accepting intersection. -/
theorem monotone_intersectionThreshold :
    Monotone (Function.uncurry (intersectionThreshold (n := n))) := by
  intro x y h
  apply monotone_threshold
  exact fun i => Bool.le_and ((h.1 i).trans' (Bool.and_le_left _ _))
    ((h.2 i).trans' (Bool.and_le_right _ _))

private theorem le_hammingDist_xor_of_intersectionThreshold {x y : BitString n}
    (hx : x ∈ weightLayer n (n / 2)) (hy : y ∈ weightLayer n (n - n / 2))
    {c : Bool} (hc : intersectionThreshold x y = c) :
    n - 2 * ((n + 1) / 4) ≤ hammingDist x (fun i => y i ^^ c) := by
  have hsum : weight (x + y) + 2 * weight (fun i => x i && y i) = weight x + weight y :=
    weight_add_add_two_mul_weight_mul x y
  rw [mem_weightLayer.mp hx, mem_weightLayer.mp hy, Nat.add_sub_of_le (Nat.div_le_self _ _)] at hsum
  rw [hammingDist_eq_weight_add]
  cases c with
  | false =>
    rw [← Bool.not_eq_true, intersectionThreshold, threshold_eq_true_iff] at hc
    simp only [Bool.xor_false]
    change n - 2 * ((n + 1) / 4) ≤ weight (x + y)
    omega
  | true =>
    rw [intersectionThreshold, threshold_eq_true_iff] at hc
    have heq : x + (fun i => y i ^^ true) = fun i => !(x + y) i := by
      funext i
      simp only [Pi.add_apply]
      cases x i <;> cases y i <;> rfl
    rw [heq, weight_not, Fintype.card_fin]
    omega

/-- On the lower and upper middle layers, a rectangle on which the intersection test
is constant has a small side. Complementing the columns for output `true` reduces
both colors to the same cross-distance estimate. For `n = 4k + 2` the radius is `k`. -/
theorem min_card_le_of_intersectionThreshold {A B : Finset (BitString n)}
    (hA : A ⊆ weightLayer n (n / 2)) (hB : B ⊆ weightLayer n (n - n / 2))
    {c : Bool} (h : ∀ x ∈ A, ∀ y ∈ B, intersectionThreshold x y = c) :
    min #A #B ≤ ballSize n ((n + 1) / 4) := by
  by_cases hn : n = 0
  · subst n
    exact (min_le_left _ _).trans (by simpa [BitString] using card_le_univ A)
  let f : BitString n ↪ BitString n :=
    ⟨fun y i => y i ^^ c, fun _ _ he => funext fun i => Bool.xor_left_inj.mp (congrFun he i)⟩
  rw [← card_map (f := f) (s := B)]
  apply min_card_le_ballSize_of_hammingDist_ge (d := n - 2 * ((n + 1) / 4)) _ _
    (by omega) (by omega)
  intro x hx z hz
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
  exact le_hammingDist_xor_of_intersectionThreshold (hA hx) (hB hy) (h x hx y hy)

/-- Extend the restriction of `E` to total weight `n` by zero below and one above. -/
@[expose] def sliceExtension (E : BitString n → BitString n → Bool) (x y : BitString n) : Bool :=
  if weight x + weight y = n then E x y else decide (n < weight x + weight y)

/-- The extension is monotone even for arbitrary `E`. Comparable pairs at the same total
weight agree in both inputs. -/
theorem monotone_sliceExtension (E : BitString n → BitString n → Bool) :
    Monotone (Function.uncurry (sliceExtension E)) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hy⟩
  change x ≤ x' at hx
  change y ≤ y' at hy
  have h₁ := monotone_weight hx
  have h₂ := monotone_weight hy
  by_cases he : weight x + weight y = weight x' + weight y'
  · rw [eq_of_le_of_weight_eq hx (by omega), eq_of_le_of_weight_eq hy (by omega)]
  change sliceExtension E x y ≤ sliceExtension E x' y'
  by_cases h : weight x + weight y < n
  · rw [sliceExtension, ite_eq_right h.ne, decide_eq_false (by omega)]
    exact Bool.false_le _
  · unfold sliceExtension
    rw [ite_eq_right (show weight x' + weight y' ≠ n by omega),
      decide_eq_true (show n < weight x' + weight y' by omega)]
    exact Bool.le_true _

/-- Restricting to the lower and upper middle layers recovers the original function. -/
theorem sliceExtension_eq_of_mem_weightLayer (E : BitString n → BitString n → Bool)
    {x y : BitString n} (hx : x ∈ weightLayer n (n / 2))
    (hy : y ∈ weightLayer n (n - n / 2)) :
    sliceExtension E x y = E x y := by
  rw [sliceExtension, ite_eq_left (by
    rw [mem_weightLayer.mp hx, mem_weightLayer.mp hy, Nat.add_sub_of_le (Nat.div_le_self _ _)])]

end Cslib.Communication
