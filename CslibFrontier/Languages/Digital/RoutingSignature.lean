/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Routing signatures: a capacitance bound from symmetric routing

A declared model of the load capacitance of a wire on an FPGA: the wire occupies a list of routing
resources (local tracks, span-4 and span-12 segments, logic-cell input pins, ...), each of a
*resource type* `τ`, and its capacitance is the sum of theirs. The capacitance of every resource
of type `τ` lies in a declared interval `[c τ - δ τ, c τ + δ τ]`, which covers both process
variation and the differences between resources of one type across the chip.

If the two rails of a dual-rail pair occupy the same multiset of resource types (the same
*routing signature*), their capacitances differ by at most `∑ 2 δ τ` over that multiset
(`Cslib.Digital.abs_sum_sub_sum_le_of_perm`), whatever the nominal values `c τ` are. A signature
is given as counts per type (`Cslib.Digital.typesOf`), and the bound is then
`∑ τ, n τ * 2 δ τ` (`Cslib.Digital.sum_typesOf`).

Nothing here models coupling between wires: a resource's capacitance is a number in its interval,
whatever its neighbours carry.

## Main definitions

* `Cslib.Digital.typesOf`: the multiset of a signature given by counts.

## Main results

* `Cslib.Digital.abs_sum_sub_sum_le_of_perm`: equal type multisets bound the difference.
* `Cslib.Digital.sum_typesOf`: the bound in terms of counts.
-/

@[expose] public section

namespace Cslib.Digital

private theorem sum_add_sub_sum_sub {τ : Type*} (c δ : τ → ℝ) (L : List τ) :
    (L.map fun t => c t + δ t).sum - (L.map fun t => c t - δ t).sum =
      (L.map fun t => 2 * δ t).sum := by
  rw [sub_eq_iff_eq_add', ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun t _ => by ring)

/-- **Equal routing signatures bound the capacitance difference.** Two lists of resources (type,
capacitance) with the same multiset of types, every capacitance within `δ τ` of `c τ` for its
type `τ`: the total capacitances differ by at most the sum of `2 δ τ` over the types. -/
theorem abs_sum_sub_sum_le_of_perm {τ : Type*} {l₁ l₂ : List (τ × ℝ)} {c δ : τ → ℝ}
    (hperm : (l₁.map Prod.fst).Perm (l₂.map Prod.fst))
    (h₁ : ∀ x ∈ l₁, |x.2 - c x.1| ≤ δ x.1) (h₂ : ∀ x ∈ l₂, |x.2 - c x.1| ≤ δ x.1) :
    |(l₁.map Prod.snd).sum - (l₂.map Prod.snd).sum| ≤
      ((l₁.map Prod.fst).map fun t => 2 * δ t).sum := by
  -- every list sum is between the sums of `c - δ` and `c + δ` over its types
  have hb (l : List (τ × ℝ)) (h : ∀ x ∈ l, |x.2 - c x.1| ≤ δ x.1) :
      ((l.map Prod.fst).map fun t => c t - δ t).sum ≤ (l.map Prod.snd).sum ∧
        (l.map Prod.snd).sum ≤ ((l.map Prod.fst).map fun t => c t + δ t).sum := by
    simp only [List.map_map]
    refine ⟨List.sum_le_sum fun x hx => ?_, List.sum_le_sum fun x hx => ?_⟩ <;>
      have := abs_le.1 (h x hx) <;> simp only [Function.comp_apply] <;> linarith
  have hp (g : τ → ℝ) : ((l₂.map Prod.fst).map g).sum = ((l₁.map Prod.fst).map g).sum :=
    (hperm.map g).sum_eq.symm
  obtain ⟨a₁, b₁⟩ := hb l₁ h₁
  obtain ⟨a₂, b₂⟩ := hb l₂ h₂
  rw [hp] at a₂ b₂
  have := sum_add_sub_sum_sub c δ (l₁.map Prod.fst)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- The multiset of a routing signature given by counts: `n.getD t 0` resources of type `t`, for
the types `t < n.length`. -/
def typesOf (n : List ℕ) : List ℕ :=
  (List.range n.length).flatMap fun t => List.replicate (n.getD t 0) t

/-- **The bound in terms of counts**: the sum of `g` over the multiset of a signature is
`∑ t, n t * g t`. -/
theorem sum_typesOf (n : List ℕ) (g : ℕ → ℝ) :
    ((typesOf n).map g).sum =
      ((List.range n.length).map fun t => (n.getD t 0 : ℝ) * g t).sum := by
  simp only [typesOf, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def, List.map_replicate, List.sum_replicate, nsmul_eq_mul]

/-! Client: two rails over one local track, one span-4 segment and one input pin. -/

/-- Two rails, each over one local track (type `0`), one span-4 segment (type `1`) and one
logic-cell input pin (type `2`), in different orders, every capacitance within `δ τ` of `c τ`:
their capacitances differ by at most the bound of the signature with counts `[1, 1, 1]`, which is
`2 δ 0 + 2 δ 1 + 2 δ 2`. -/
private example {c δ : ℕ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (ha₀ : |a₀ - c 1| ≤ δ 1) (ha₁ : |a₁ - c 0| ≤ δ 0) (ha₂ : |a₂ - c 2| ≤ δ 2)
    (hb₀ : |b₀ - c 0| ≤ δ 0) (hb₁ : |b₁ - c 2| ≤ δ 2) (hb₂ : |b₂ - c 1| ≤ δ 1) :
    |(a₀ + a₁ + a₂) - (b₀ + b₁ + b₂)| ≤ ((typesOf [1, 1, 1]).map fun t => 2 * δ t).sum ∧
      ((typesOf [1, 1, 1]).map fun t => 2 * δ t).sum = 2 * δ 0 + 2 * δ 1 + 2 * δ 2 := by
  have h := abs_sum_sub_sum_le_of_perm (l₁ := [(1, a₀), (0, a₁), (2, a₂)])
    (l₂ := [(0, b₀), (2, b₁), (1, b₂)]) (c := c) (δ := δ)
    (by simp only [List.map_cons, List.map_nil]; decide) (by simp [*]) (by simp [*])
  have ht : typesOf [1, 1, 1] = [0, 1, 2] := by decide
  refine ⟨?_, ?_⟩
  · simp only [ht, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h ⊢
    calc |(a₀ + a₁ + a₂) - (b₀ + b₁ + b₂)|
        = |a₀ + (a₁ + (a₂ + 0)) - (b₀ + (b₁ + (b₂ + 0)))| := by ring_nf
      _ ≤ 2 * δ 1 + (2 * δ 0 + (2 * δ 2 + 0)) := h
      _ = 2 * δ 0 + (2 * δ 1 + (2 * δ 2 + 0)) := by ring
  · rw [sum_typesOf]
    simp [List.range_succ]
    ring

end Cslib.Digital
