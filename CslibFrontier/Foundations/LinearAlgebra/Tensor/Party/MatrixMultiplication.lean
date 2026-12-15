/-
Copyright (c) 2026 Samuel Schlesinger, Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unit exponents and matrix multiplication as three wires

The unit exponent `F.unitExponent π` of a spectral point `F` is the exponent `g` of the unit
tensor with a leg at `π a` for every `a` ([AnthropicVPVNP2026], Lemma A.2): it depends only on
the set of parties holding a leg (`unitExponent_congr_range`), is `0` at one party
(`unitExponent_const`) and at most the wire exponent at two (`unitExponent_le_of_two`), moves
boundedly (`unitExponent_le_move`), and commutes with pull-backs (`pull_unitExponent`).

For matrix multiplication, the left input sees the row and shared indices, the right input the
shared and column indices, and the output the row and column indices. Thus the three wires have
dimensions `p`, `q`, `r` on the pairs output–left, left–right, right–output. A decomposition of
`Tensor.mm p q r` with `s` terms is equivalent to supplying those wires from a common label
of size `s` (`wires_le_unit_iff_rank_mm`).
A spectral point therefore bounds their product by the value of the shared label.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Lemma A.2 (§A.2) and the proof of Lemma E.9 (hyperedges are convex); module `Nc.Price.Hyper`
* [OpenAI, *The matrix multiplication exponent is nine
  fourths*][OpenAI2026MatrixExponentNineFourths],
  §1.3, Figure 1 and the displayed perimeter inequality. The figure pairs the output with a
  matrix indexed by `(k, i)`. `Tensor.mm` indexes the product itself by `(i, k)`. The
  rectangular comparison uses the same coefficient identity with independent dimensions.
-/

public section

namespace Cslib.PartyTensor

section

variable (K : Type*) [CommSemiring K] (p q r : ℕ)

/-- The row, inner and column wires of a `p × q` by `q × r` matrix product.
Parties 0 and 1 are the inputs and party 2 is the output. -/
abbrev matrixWires : PartyTensor K (Fin 3) := wires K ![0, 0, 1] ![2, 1, 2] ![p, q, r]

private def leftIndex (x : (matrixWires K p q r).Index 0) : Fin p × Fin q :=
  (x 0 ⟨0, by decide⟩, x 1 ⟨0, by decide⟩)

private def rightIndex (x : (matrixWires K p q r).Index 1) : Fin q × Fin r :=
  (x 1 ⟨1, by decide⟩, x 2 ⟨0, by decide⟩)

private def outputIndex (x : (matrixWires K p q r).Index 2) : Fin p × Fin r :=
  (x 0 ⟨1, by decide⟩, x 2 ⟨1, by decide⟩)

private theorem triangle_entry (x : ∀ i, (matrixWires K p q r).Index i) :
    (matrixWires K p q r).entry x =
      (Tensor.mm p q r : Tensor K _ _ _) (leftIndex K p q r (x 0))
        (rightIndex K p q r (x 1)) (outputIndex K p q r (x 2)) := by
  let source : Fin 3 → Fin 3 := ![0, 0, 1]
  let target : Fin 3 → Fin 3 := ![2, 1, 2]
  let dim : Fin 3 → ℕ := ![p, q, r]
  let z (e : Fin 3) (j : Fin 2) : Fin (dim e) :=
    x ((![source e, target e] : Fin 2 → Fin 3) j) e ⟨j, rfl⟩
  change (∏ e : Fin 3, (unit K (Fin 2) (dim e)).entry (z e)) = _
  simp only [Fin.prod_univ_three, unit_two_entry, Tensor.mm_apply]
  let a := leftIndex K p q r (x 0)
  let b := rightIndex K p q r (x 1)
  let c := outputIndex K p q r (x 2)
  change (if a.1 = c.1 then (1 : K) else 0) * (if a.2 = b.1 then 1 else 0) *
    (if b.2 = c.2 then 1 else 0) = if a.1 = c.1 ∧ a.2 = b.1 ∧ b.2 = c.2 then 1 else 0
  simp only [ite_mul, one_mul, zero_mul, ite_and]

/-- A rank bound for rectangular matrix multiplication is equivalent to supplying the three
index wires from one shared label. Dimensions and the rank bound may be zero. -/
theorem wires_le_unit_iff_rank_mm {s : ℕ} :
    matrixWires K p q r ≤ unit K (Fin 3) s ↔
      Tensor.Rank s (Tensor.mm p q r : Tensor K _ _ _) := by
  rw [le_unit_iff]
  constructor
  · rintro ⟨u, hu⟩
    -- An index at a vertex specifies the two incident wires. The opposite wire has no leg there.
    let left (x : Fin p × Fin q) : (matrixWires K p q r).Index 0 :=
      Fin.cons (fun _ => x.1) (Fin.cons (fun _ => x.2) (Fin.cons
        (fun j => False.elim ((by decide : ∀ i : Fin 2, (![1, 2] : Fin 2 → Fin 3) i ≠ 0)
          j.val j.property)) (fun i => Fin.elim0 i)))
    let right (y : Fin q × Fin r) : (matrixWires K p q r).Index 1 :=
      Fin.cons (fun j => False.elim ((by decide : ∀ i : Fin 2, (![0, 2] : Fin 2 → Fin 3) i ≠ 1)
        j.val j.property))
        (Fin.cons (fun _ => y.1) (Fin.cons (fun _ => y.2) (fun i => Fin.elim0 i)))
    let out (z : Fin p × Fin r) : (matrixWires K p q r).Index 2 :=
      Fin.cons (fun _ => z.1) (Fin.cons
        (fun j => False.elim ((by decide : ∀ i : Fin 2, (![0, 1] : Fin 2 → Fin 3) i ≠ 2)
          j.val j.property)) (Fin.cons (fun _ => z.2) (fun i => Fin.elim0 i)))
    refine ⟨Matrix.of fun l x => u l 0 (left x), Matrix.of fun l y => u l 1 (right y),
      Matrix.of fun z l => u l 2 (out z), ?_⟩
    funext x y z
    let v : ∀ i, (matrixWires K p q r).Index i :=
      Fin.cons (left x) (Fin.cons (right y) (Fin.cons (out z) (fun i => Fin.elim0 i)))
    have h := (hu v).symm.trans (triangle_entry K p q r v)
    rw [Tensor.restrict_unit]
    simpa only [Fin.prod_univ_three] using! h
  · rintro ⟨a, b, c, habc⟩
    let u (l : Fin s) : (i : Fin 3) → (matrixWires K p q r).Index i → K :=
      Fin.cons (fun x => a l (leftIndex K p q r x)) (Fin.cons (fun y => b l (rightIndex K p q r y))
        (Fin.cons (fun z => c (outputIndex K p q r z) l) (fun i => Fin.elim0 i)))
    refine ⟨u, fun x => ?_⟩
    rw [triangle_entry]
    have hxyz := congr($(habc) (leftIndex K p q r (x 0)) (rightIndex K p q r (x 1))
      (outputIndex K p q r (x 2)))
    simpa only [Tensor.restrict_unit, Fin.prod_univ_three] using! hxyz.symm

end

namespace SpectralPoint

section UnitExponent

section CommSemiring

variable {K : Type*} [CommSemiring K] {I J A B : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (F : SpectralPoint K I)

/-- The unit exponent depends only on the set of parties that hold a leg. -/
theorem unitExponent_congr_range (π : A → I) (π' : B → I) (h : Set.range π = Set.range π') :
    F.unitExponent π = F.unitExponent π' := by
  rw [unitExponent, unitExponent, F.congr (antisymmRel_push_unit_congr π π' h 2)]

/-- The unit exponents of a pull-back are those of the images. -/
@[simp] theorem pull_unitExponent (f : J → I) (π : A → J) :
    (F.pull f).unitExponent π = F.unitExponent (f ∘ π) := by
  rw [unitExponent, unitExponent, pull_apply, F.congr (antisymmRel_push_push f π _)]

end CommSemiring

section Field

variable {K : Type*} [Field K] {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  (F : SpectralPoint K I)

/-- The value at the unit tensor of size `2` is `2` to the unit exponent. -/
theorem apply_push_unit_two [Nonempty I] (π : A → I) :
    F (push π (unit K A 2)) = 2 ^ F.unitExponent π := by
  exact_mod_cast F.apply_push_unit π (q := 2) (by norm_num)

/-- If all legs are at one party, the unit exponent is `0`. -/
theorem unitExponent_const (q : I) : F.unitExponent (fun _ : A => q) = 0 :=
  have : Nonempty I := ⟨q⟩
  le_antisymm (Real.logb_nonpos (by norm_num) (F.nonneg _)
    (F.toUpperFunctional.push_const_le q _)) (F.unitExponent_nonneg _)

/-- If all legs are at the parties `p` and `q`, the unit exponent is at most their wire
exponent. -/
theorem unitExponent_le_of_two (π : A → I) (p q : I) (h : ∀ a, π a = p ∨ π a = q) :
    F.unitExponent π ≤ F.wireExponent p q := by
  by_cases hp : ∀ a, π a = p
  · simpa only [funext hp, unitExponent_const] using F.wireExponent_nonneg p q
  by_cases hq : ∀ a, π a = q
  · simpa only [funext hq, unitExponent_const] using F.wireExponent_nonneg p q
  obtain ⟨a, ha⟩ := not_forall.1 hp
  obtain ⟨b, hb⟩ := not_forall.1 hq
  refine (F.unitExponent_congr_range π ![p, q] ?_).le
  ext x
  simp only [Set.mem_range, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun ⟨c, hc⟩ => hc ▸ h c, fun hx =>
    hx.elim (fun hx => ⟨b, hx ▸ (h b).resolve_right hb⟩)
      fun hx => ⟨a, hx ▸ (h a).resolve_left ha⟩⟩

/-- Moving the leg `a` from `π' a` to `π a` raises the unit exponent at most by the sum of the
wire exponents along the moves. -/
theorem unitExponent_le_move [Nonempty I] (π π' : A → I) :
    F.unitExponent π ≤ F.unitExponent π' + ∑ a, F.wireExponent (π a) (π' a) := by
  have h := F.apply_push_le π π' (unit K A 2)
  have h1 (a : A) : (Fintype.card ((unit K A 2).Index a) : ℝ) = 2 :=
    show (Fintype.card (Fin 2) : ℝ) = 2 by simp
  simp only [h1] at h
  rw [apply_push_unit_two, apply_push_unit_two, ← Real.rpow_sum_of_pos (by norm_num),
    ← Real.rpow_add (by norm_num)] at h
  linarith [(Real.rpow_le_rpow_left_iff (by norm_num)).1 h]

end Field

end UnitExponent

variable {K : Type*} {I : Type} [Field K] [Fintype I] [DecidableEq I] (F : SpectralPoint K I)

/-- The value of a rectangular matrix product at a spectral point factors along its
three edges. Positive dimensions avoid the indeterminate zero-to-zero power. -/
theorem apply_matrixWires {K : Type*} [Field K] (G : SpectralPoint K (Fin 3)) {p q r : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    G (matrixWires K p q r) = (p : ℝ) ^ G.wireExponent 0 2 * (q : ℝ) ^ G.wireExponent 0 1 *
      (r : ℝ) ^ G.wireExponent 1 2 := by
  have hd : ∀ i : Fin 3, 1 ≤ (![p, q, r] : Fin 3 → ℕ) i := by
    intro i
    fin_cases i <;> assumption
  rw [matrixWires, G.apply_wires _ _ hd, Fin.prod_univ_three]
  rfl

/-- A spectral point prices the three wires of rectangular matrix multiplication at most as
highly as the shared label of a rank decomposition. The three sites may coincide. -/
theorem wireProduct_le_of_rank_mm (a b c : I) {p q r s : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (h : Tensor.Rank s (Tensor.mm p q r : Tensor K _ _ _)) :
    (p : ℝ) ^ F.wireExponent a c * (q : ℝ) ^ F.wireExponent a b *
      (r : ℝ) ^ F.wireExponent b c ≤ (s : ℝ) ^ F.unitExponent ![a, b, c] := by
  let G := F.pull ![a, b, c]
  have H := G.monotone ((wires_le_unit_iff_rank_mm K p q r).mpr h)
  have hs := (Nat.mul_pos hp hr).trans_le (Tensor.mul_le_of_rank_mm hq h)
  rw [G.apply_matrixWires hp hq hr,
    ← G.congr (antisymmRel_push_id (unit K (Fin 3) s)), G.apply_push_unit id hs] at H
  simpa [G] using H

/-- The perimeter inequality of [OpenAI2026MatrixExponentNineFourths], §1.3. The triangle's
perimeter times the width in bits of a matrix index is at most the shared-label exponent
times the width in bits of the rank label. -/
theorem perimeter_mul_logb_le_of_rank_mm (a b c : I) {n s : ℕ} (hn : 0 < n)
    (h : Tensor.Rank s (Tensor.mm n n n : Tensor K _ _ _)) :
    (F.wireExponent a c + F.wireExponent a b + F.wireExponent b c) * Real.logb 2 n ≤
      F.unitExponent ![a, b, c] * Real.logb 2 s := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs' : 0 < (s : ℝ) := by
    exact_mod_cast (Nat.mul_pos hn hn).trans_le (Tensor.mul_self_le_of_rank_mm h)
  rw [← Real.logb_rpow_eq_mul_logb_of_pos hn', ← Real.logb_rpow_eq_mul_logb_of_pos hs']
  apply Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos hn' _)
  simpa only [Real.rpow_add hn'] using F.wireProduct_le_of_rank_mm a b c hn hn hn h

end SpectralPoint

end Cslib.PartyTensor
