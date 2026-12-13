/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Parity
public import CslibFrontier.Computability.Circuit.Boolean.SemiCircuit.OfCircuit
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Khrapchenko's bound for formulas with few XOR gates

Khrapchenko's bound (`Cslib.Circuits.Formula.sq_card_hammingEdges_le`) fails over the full binary
basis `B₂` (`Cslib.Circuits.fullSignature 2 Bool`): parity of `n` bits has a `B₂` formula with `n`
leaves (`Cslib.Circuits.Boolean.b2FormulaSize_parity`). The only obstruction is the XOR gates.
Call a binary operation of `B₂` an *XOR gate* if it changes whenever either of its arguments
changes, that is, if it is `x ⊕ y` or `¬(x ⊕ y)`; `Boolean.SemiCircuit.xorB2Cost` charges `1` for
these and `0` for every other operation (`Boolean.SemiCircuit.xorB2Cost_fn_eq_one`), so
`F.cost xorB2Cost` counts the XOR gates of `F`.

A `B₂` formula with `k` XOR gates and leaf size `L` that is true on `A` and false on `B` satisfies
`|E(A, B)| ^ 2 ≤ (k + 1) L |A| |B|`, where `E(A, B)` are the pairs of `A × B` at Hamming distance
one (`Formula.sq_card_hammingEdges_le_xorB2Cost`). For `k = 0` this is Khrapchenko's bound
[Khrapchenko1971b], [Jukna, Section 6.8][Jukna2012], extended from De Morgan gates to all binary
gates other than XOR. Consequently a `B₂` formula with `k` XOR gates computing the parity of `n`
bits has `n ^ 2 ≤ (k + 1) L` (`Boolean.sq_le_mul_leafSize_of_computes_parity_b2`). This
interpolates between `n ^ 2 ≤ L` for De Morgan formulas
(`Boolean.sq_le_leafSize_of_computes_parity`) and `n ≤ L` with `n - 1` XOR gates, and it is tight
for every `k`: splitting the `n = (k + 1) m` bits into `k + 1` blocks, with `m` a power of two,
computing the parity of each block by a De Morgan formula of leaf size `m ^ 2`
(`Boolean.isLeast_leafSize_parity_two_pow`) and joining the blocks with `k` XOR gates gives
`L = (k + 1) m ^ 2 = n ^ 2 / (k + 1)`.

The proof is the induction of Khrapchenko's bound. At a binary gate `g(u, v)`, an edge between
`A` and `B` changes `u` or leaves `u` fixed and changes `v`. If `g` is not an XOR gate, fixing
one argument to a suitable value `t` makes `g` constant, so `A` or `B` avoids that value; then the
edges of `u` and of `v` lie in two rectangles with a common side, and the Cauchy–Schwarz step costs
nothing, as for AND and OR. At an XOR gate the edges of `u` and the edges of `v` each spread over
all of `A × B`, and the Cauchy–Schwarz step adds the two constants, which is where the `+ 1` per
XOR gate comes from.

## Main results

* `Cslib.Circuits.Formula.sq_card_hammingEdges_le_xorB2Cost`: Khrapchenko's bound for `B₂`
  formulas with `k` XOR gates.
* `Cslib.Circuits.Boolean.sq_le_mul_leafSize_of_computes_parity_b2`: a `B₂` formula with `k` XOR
  gates computing parity has leaf size at least `n ^ 2 / (k + 1)`.

## References

* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits

open Finset Boolean.SemiCircuit

variable {n : ℕ} {A B : Finset (BitString n)}

/-- XOR and XNOR have XOR cost `1`. -/
example : xorB2Cost (.fn fun v : Fin 2 → Bool => v 0 ^^ v 1) = 1 ∧
    xorB2Cost (.fn fun v : Fin 2 → Bool => !(v 0 ^^ v 1)) = 1 :=
  ⟨xorB2Cost_fn_eq_one (by decide), xorB2Cost_fn_eq_one (by decide)⟩

/-- Projections, negations and constants have XOR cost `0`. -/
example : xorB2Cost (.fn fun v : Fin 2 → Bool => v 0) = 0 ∧
    xorB2Cost (.fn fun v : Fin 2 → Bool => !v 1) = 0 ∧ xorB2Cost (.con false) = 0 :=
  ⟨by simp [xorB2Cost, show binaryB2Cost (.fn fun v : Fin 2 → Bool => v 0) = 0 by decide],
    by simp [xorB2Cost, show binaryB2Cost (.fn fun v : Fin 2 → Bool => !v 1) = 0 by decide],
    by simp [xorB2Cost]⟩

namespace Formula

/-- Khrapchenko's bound with constant `c` and leaf size `L` for a function `u`: whenever `u`
separates `A` from `B`, there are at most `√(c L |A| |B|)` edges between them. -/
private def KhrBound (u : BitString n → Bool) (c L : ℕ) : Prop :=
  ∀ A B : Finset (BitString n), (∀ a ∈ A, ∀ b ∈ B, u a ≠ u b) →
    #(hammingEdges A B) ^ 2 ≤ c * L * #A * #B

private theorem KhrBound.mono {u : BitString n → Bool} {c c' L : ℕ} (h : KhrBound u c L)
    (hc : c ≤ c') : KhrBound u c' L := fun A B hAB =>
  (h A B hAB).trans (by gcongr)

/-- It suffices to bound the pairs on which `u` is true on `A` and false on `B`. -/
private theorem khrBound_of_true_false {u : BitString n → Bool} {c L : ℕ}
    (h : ∀ A B : Finset (BitString n), (∀ a ∈ A, u a = true) → (∀ b ∈ B, u b = false) →
      #(hammingEdges A B) ^ 2 ≤ c * L * #A * #B) : KhrBound u c L := by
  intro A B hAB
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp [hammingEdges]
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simp [hammingEdges]
  have hA (a) (ha : a ∈ A) : u a = !u b₀ := Bool.eq_not_of_ne (hAB a ha b₀ hb₀)
  have hB (b) (hb : b ∈ B) : u b = !u a₀ := Bool.eq_not_of_ne (hAB a₀ ha₀ b hb).symm
  cases hs : u b₀
  · exact h A B (by simpa [hs] using hA) fun b hb => by simpa [hA a₀ ha₀, hs] using hB b hb
  · rw [card_hammingEdges_comm]
    exact (h B A (fun b hb => by simpa [hA a₀ ha₀, hs] using hB b hb)
      (by simpa [hs] using hA)).trans_eq (by ring)

/-- Splitting `A` splits the edges. -/
private theorem card_hammingEdges_filter_add_filter_not_left (p : BitString n → Prop)
    [DecidablePred p] :
    #(hammingEdges (A.filter p) B) + #(hammingEdges (A.filter fun a => ¬p a) B) =
      #(hammingEdges A B) := by
  rw [card_hammingEdges_comm _ B, card_hammingEdges_comm _ B, card_hammingEdges_comm A B]
  exact card_hammingEdges_filter_add_card_hammingEdges_filter_not p

/-- Bounds with the same constant on the two parts of `A` add up. -/
private theorem sq_card_hammingEdges_le_of_split_left (p : BitString n → Prop) [DecidablePred p]
    {c L₁ L₂ : ℕ} (h₁ : #(hammingEdges (A.filter p) B) ^ 2 ≤ c * L₁ * #(A.filter p) * #B)
    (h₂ : #(hammingEdges (A.filter fun a => ¬p a) B) ^ 2 ≤
      c * L₂ * #(A.filter fun a => ¬p a) * #B) :
    #(hammingEdges A B) ^ 2 ≤ c * (L₁ + L₂) * #A * #B := by
  rw [← card_hammingEdges_filter_add_filter_not_left p,
    ← card_filter_add_card_filter_not (s := A) p]
  exact (sq_add_le_add_mul_add (p₁ := L₁) (q₁ := c * #(A.filter p) * #B) (p₂ := L₂)
    (q₂ := c * #(A.filter fun a => ¬p a) * #B) (h₁.trans_eq (by ring))
    (h₂.trans_eq (by ring))).trans_eq (by ring)

/-- At any binary gate the constants add: the edges where `u` changes lie in
`{u = 1} × {u = 0} ∪ {u = 0} × {u = 1}`, the others in `{u = 1} × {u = 1} ∪ {u = 0} × {u = 0}`,
where `v` changes. -/
private theorem khrBound_gate_add {u v : BitString n → Bool} {G : Bool → Bool → Bool}
    {c₁ c₂ L₁ L₂ : ℕ} (hu : KhrBound u c₁ L₁) (hv : KhrBound v c₂ L₂) :
    KhrBound (fun x => G (u x) (v x)) (c₁ + c₂) (L₁ + L₂) := by
  intro A B h
  set A₁ := A.filter fun a => u a = true
  set A₀ := A.filter fun a => ¬u a = true
  set B₁ := B.filter fun b => u b = true
  set B₀ := B.filter fun b => ¬u b = true
  have hE : #(hammingEdges A B) = (#(hammingEdges A₁ B₀) + #(hammingEdges A₀ B₁)) +
      (#(hammingEdges A₁ B₁) + #(hammingEdges A₀ B₀)) := by
    have e₁ : #(hammingEdges A B₁) + #(hammingEdges A B₀) = #(hammingEdges A B) :=
      card_hammingEdges_filter_add_card_hammingEdges_filter_not _
    have e₂ : #(hammingEdges A₁ B₁) + #(hammingEdges A₀ B₁) = #(hammingEdges A B₁) :=
      card_hammingEdges_filter_add_filter_not_left _
    have e₃ : #(hammingEdges A₁ B₀) + #(hammingEdges A₀ B₀) = #(hammingEdges A B₀) :=
      card_hammingEdges_filter_add_filter_not_left _
    omega
  have hAc : #A₁ + #A₀ = #A := card_filter_add_card_filter_not _
  have hBc : #B₁ + #B₀ = #B := card_filter_add_card_filter_not _
  have mem {S : Finset (BitString n)} {q : BitString n → Prop} [DecidablePred q] {x}
      (hx : x ∈ S.filter q) : x ∈ S ∧ q x := mem_filter.1 hx
  -- edges along which `u` changes
  have e₁ := hu A₁ B₀ fun a ha b hb => by rw [(mem ha).2]; exact Ne.symm (mem hb).2
  have e₂ := hu A₀ B₁ fun a ha b hb => by rw [(mem hb).2]; exact (mem ha).2
  -- edges along which `u` stays and `v` changes
  have e₃ := hv A₁ B₁ fun a ha b hb hab =>
    h a (mem ha).1 b (mem hb).1 (by
      change G (u a) (v a) = G (u b) (v b)
      rw [(mem ha).2, (mem hb).2, hab])
  have e₄ := hv A₀ B₀ fun a ha b hb hab =>
    h a (mem ha).1 b (mem hb).1 (by
      change G (u a) (v a) = G (u b) (v b)
      rw [Bool.eq_not_of_ne (mem ha).2, Bool.eq_not_of_ne (mem hb).2, hab])
  have hx := sq_add_le_add_mul_add (p₁ := c₁ * L₁ * #A₁) (q₁ := #B₀) (p₂ := c₁ * L₁ * #A₀)
    (q₂ := #B₁) (e₁.trans_eq (by ring)) (e₂.trans_eq (by ring))
  have hy := sq_add_le_add_mul_add (p₁ := c₂ * L₂ * #A₁) (q₁ := #B₁) (p₂ := c₂ * L₂ * #A₀)
    (q₂ := #B₀) (e₃.trans_eq (by ring)) (e₄.trans_eq (by ring))
  rw [hE]
  refine (sq_add_le_add_mul_add (p₁ := c₁ * #A * #B) (q₁ := L₁) (p₂ := c₂ * #A * #B) (q₂ := L₂)
    (hx.trans_eq ?_) (hy.trans_eq ?_)).trans_eq (by ring)
  · rw [← hAc, ← hBc]; ring
  · rw [← hAc, ← hBc]; ring

/-- At a gate that is constant once its first argument is `t`, the constants do not add: one of
`A`, `B` avoids `u = t`, and the edges of `u` and of `v` lie in two rectangles with a common
side. -/
private theorem khrBound_gate_of_const {u v : BitString n → Bool} {G : Bool → Bool → Bool}
    {c₁ c₂ L₁ L₂ : ℕ} (hu : KhrBound u c₁ L₁) (hv : KhrBound v c₂ L₂) {t : Bool}
    (ht : G t false = G t true) : KhrBound (fun x => G (u x) (v x)) (max c₁ c₂) (L₁ + L₂) := by
  have hG (y z : Bool) : G t y = G t z := by cases y <;> cases z <;> simp [ht]
  have key {A B : Finset (BitString n)} (h : ∀ a ∈ A, ∀ b ∈ B, G (u a) (v a) ≠ G (u b) (v b))
      (hB : ∀ b ∈ B, u b ≠ t) : #(hammingEdges A B) ^ 2 ≤ max c₁ c₂ * (L₁ + L₂) * #A * #B := by
    refine sq_card_hammingEdges_le_of_split_left (fun a => u a = t)
      ((hu.mono (le_max_left c₁ c₂)) _ _ fun a ha b hb => ?_)
      ((hv.mono (le_max_right c₁ c₂)) _ _ fun a ha b hb hab => ?_)
    · rw [(mem_filter.1 ha).2]; exact Ne.symm (hB b hb)
    · refine h a (mem_filter.1 ha).1 b hb ?_
      rw [Bool.eq_not_of_ne (mem_filter.1 ha).2, Bool.eq_not_of_ne (hB b hb), hab]
  intro A B h
  by_cases hB : ∀ b ∈ B, u b ≠ t
  · exact key h hB
  · simp only [ne_eq, not_forall, not_not] at hB
    obtain ⟨b₀, hb₀, hb₀t⟩ := hB
    have hA (a) (ha : a ∈ A) : u a ≠ t := fun hat =>
      h a ha b₀ hb₀ (by
        change G (u a) (v a) = G (u b₀) (v b₀)
        rw [hat, hb₀t]; exact hG _ _)
    rw [card_hammingEdges_comm]
    exact (key (fun b hb a ha => (h a ha b hb).symm) hA).trans_eq (by ring)

private theorem khrBound (F : Formula (fullSignature 2 Bool) n) :
    KhrBound (F.eval fullInterpretation) (F.cost xorB2Cost + 1) F.leafSize := by
  induction F with
  | input i =>
    exact khrBound_of_true_false fun A B hA hB =>
      ((input i : Formula Boolean.signature n).sq_card_hammingEdges_le hA hB).trans_eq (by simp)
  | gate op args ih =>
    cases op with
    | con c =>
      refine khrBound_of_true_false fun A B hA hB => ?_
      rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp [hammingEdges]
      rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · simp [hammingEdges]
      exact absurd ((hA a ha).symm.trans (hB b hb)) (by decide)
    | fn g =>
      let i₀ : Fin ((fullSignature 2 Bool).Arity (.fn g)) := ⟨0, by simp [fullSignature]⟩
      let i₁ : Fin ((fullSignature 2 Bool).Arity (.fn g)) := ⟨1, by simp [fullSignature]⟩
      have hev : (gate (σ := fullSignature 2 Bool) (.fn g) args).eval fullInterpretation = fun x =>
          (fun y z => g ![y, z]) ((args i₀).eval fullInterpretation x)
            ((args i₁).eval fullInterpretation x) := by
        funext x
        change g (fun j : Fin 2 => (args j).eval fullInterpretation x) = g ![_, _]
        exact congrArg g (funext fun j => by fin_cases j <;> rfl)
      have hleaf : (gate (σ := fullSignature 2 Bool) (.fn g) args).leafSize =
          (args i₀).leafSize + (args i₁).leafSize :=
        (leafSize_gate _ args).trans (Fin.sum_univ_two fun j : Fin 2 => (args j).leafSize)
      have hcost : (gate (σ := fullSignature 2 Bool) (.fn g) args).cost xorB2Cost =
          (args i₀).cost xorB2Cost + (args i₁).cost xorB2Cost + xorB2Cost (.fn g) :=
        (cost_gate xorB2Cost _ args).trans (congrArg (· + xorB2Cost (.fn g))
          (Fin.sum_univ_two fun j : Fin 2 => (args j).cost xorB2Cost))
      rw [hev, hleaf, hcost]
      by_cases hx : ∀ x y : Bool, g ![!x, y] ≠ g ![x, y] ∧ g ![x, !y] ≠ g ![x, y]
      · have := xorB2Cost_fn_eq_one hx
        exact (khrBound_gate_add (G := fun y z => g ![y, z]) (ih i₀) (ih i₁)).mono (by omega)
      · simp only [ne_eq, not_forall, not_and_or, not_not] at hx
        obtain ⟨x, y, hxy | hxy⟩ := hx
        · -- `g` is constant once its second argument is `y`
          rw [add_comm (args i₀).leafSize]
          exact (khrBound_gate_of_const (G := fun z y => g ![y, z]) (ih i₁) (ih i₀) (t := y)
            (by cases x <;> simp_all)).mono (by omega)
        · -- `g` is constant once its first argument is `x`
          exact (khrBound_gate_of_const (G := fun y z => g ![y, z]) (ih i₀) (ih i₁) (t := x)
            (by cases y <;> simp_all)).mono (by omega)

/-- **Khrapchenko's bound with XOR gates.** A `B₂` formula with `k` XOR gates that is true on `A`
and false on `B` has `|E(A, B)| ^ 2 ≤ (k + 1) L |A| |B|`, where `L` is its leaf size and
`E(A, B)` are the pairs at Hamming distance one. -/
theorem sq_card_hammingEdges_le_xorB2Cost (F : Formula (fullSignature 2 Bool) n)
    (hA : ∀ a ∈ A, F.eval fullInterpretation a = true)
    (hB : ∀ b ∈ B, F.eval fullInterpretation b = false) :
    #(hammingEdges A B) ^ 2 ≤ (F.cost xorB2Cost + 1) * F.leafSize * #A * #B :=
  khrBound F A B fun a ha b hb => by simp [hA a ha, hB b hb]

end Formula

namespace Boolean

/-- **Khrapchenko's bound for parity with XOR gates.** A `B₂` formula with `k` XOR gates computing
the parity of `n` bits has `n ^ 2 ≤ (k + 1) L`, where `L` is its leaf size. -/
theorem sq_le_mul_leafSize_of_computes_parity_b2 {F : Formula (fullSignature 2 Bool) n}
    (hF : F.Computes fullInterpretation (parity n)) :
    n ^ 2 ≤ (F.cost SemiCircuit.xorB2Cost + 1) * F.leafSize :=
  sq_le_of_sq_card_hammingEdges_parity_le (F.sq_card_hammingEdges_le_xorB2Cost
    (fun a ha => (hF a).trans (mem_filter.1 ha).2) fun b hb => (hF b).trans (mem_filter.1 hb).2)

end Boolean

end Cslib.Circuits
