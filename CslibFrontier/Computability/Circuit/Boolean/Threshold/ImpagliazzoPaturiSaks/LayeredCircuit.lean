/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import
    CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.LeveledCircuit

/-!
# Layered threshold circuits

This module prepares Theorem 3 of [Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997]. A
leveled circuit is layered (`LeveledCircuit.IsLayered`) if only gates of level one read inputs and
every gate-to-gate wire joins neighboring levels. Its wires split into input wires and gate-to-gate
wires (`LeveledCircuit.wires_eq_add`).

When the first level of a layered circuit is absorbed into the second, as in
`LeveledCircuit.collapse`, the absorbed gates may also drop their input wires
(`LeveledCircuit.collapseLayered`). The result is layered again, the gate values above level one
are unchanged on the subcube, and the only new input wires are the output wires of the level-one
gates that still depend on a free variable (`LeveledCircuit.inputWires_collapseLayered_le`).
The variant of Lemma 6.1 (`main_lemma_weighted_rel`) keeps their number small.

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.IsLayered`: layered circuits.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.collapseLayered`: absorbing the
  first level of a layered circuit.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.eval_collapseLayered`: the gate
  values above level one are unchanged.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.LeveledCircuit.inputWires_collapseLayered_le`:
  the new input wires.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 6][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString Finset

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

namespace LeveledCircuit

variable (C : LeveledCircuit n R)

/-- A leveled circuit is layered if only gates of level one read inputs and every gate-to-gate
wire goes from one level to the next. -/
structure IsLayered : Prop where
  /-- Only gates of level one read inputs. -/
  level_eq_one : ∀ j x, C.w j x ≠ 0 → C.level j = 1
  /-- Gate-to-gate wires join neighboring levels. -/
  level_eq_succ : ∀ j i, C.v j i ≠ 0 → C.level j = C.level i + 1

/-- The input wires from the variables in `F`. -/
@[expose] def inputWires (F : Finset (Fin n)) : ℕ := ∑ j, (F.filter (fun x => C.w j x ≠ 0)).card

/-- The gate-to-gate wires. -/
@[expose] def gateWires : ℕ := ∑ j, (univ.filter (fun i => C.v j i ≠ 0)).card

/-- The number of gates reading gate `i`. -/
@[expose] def fanout (i : Fin C.N) : ℕ := (univ.filter (fun j => C.v j i ≠ 0)).card

/-- The wires split into input wires and gate-to-gate wires. -/
theorem wires_eq_add (F : Finset (Fin n)) : C.wires F = C.inputWires F + C.gateWires := by
  unfold wires inputWires gateWires
  rw [sum_add_distrib]

/-- The fan-outs add up to the gate-to-gate wires. -/
theorem sum_fanout : ∑ i, C.fanout i = C.gateWires := by
  unfold fanout gateWires
  simp only [card_filter]
  exact sum_comm

section CollapseLayered

variable (ρ1 : BitString n) (T : Fin C.N → Finset (Fin n))

/-- `collapse`, where in addition the absorbed gates of level one lose their input wires. -/
@[expose, reducible] def collapseLayered : LeveledCircuit n R :=
  { collapse C ρ1 T with w := fun j x => if C.level j = 1 then 0 else (collapse C ρ1 T).w j x }

/-- Above level one, `collapseLayered` and `collapse` have the same gate values. -/
private theorem eval_collapseLayered_eq (α : BitString n) :
    ∀ L, ∀ j, C.level j = L → C.level j ≠ 1 →
    (collapseLayered C ρ1 T).eval α j = (collapse C ρ1 T).eval α j := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro j hj hj1
  rw [LeveledCircuit.eval_gate (collapseLayered C ρ1 T) α j,
      LeveledCircuit.eval_gate (collapse C ρ1 T) α j]
  have hw : (collapseLayered C ρ1 T).w j = (collapse C ρ1 T).w j := by
    funext x
    change (if C.level j = 1 then 0 else (collapse C ρ1 T).w j x) = _
    rw [ite_eq_right hj1]
  have hs : (∑ i, if (collapseLayered C ρ1 T).eval α i then (collapseLayered C ρ1 T).v j i else 0)
      = ∑ i, if (collapse C ρ1 T).eval α i then (collapse C ρ1 T).v j i else 0 := by
    apply sum_congr rfl
    intro i _
    have hv : (collapseLayered C ρ1 T).v j i = (collapse C ρ1 T).v j i := rfl
    rw [hv]
    by_cases hvz : (collapse C ρ1 T).v j i = 0
    · have hvz' : (if C.level i = 1 then (0 : R) else C.v j i) = 0 := hvz
      simp [hvz']
    · have hi1 : C.level i ≠ 1 := by
        intro h
        apply hvz
        change (if C.level i = 1 then 0 else C.v j i) = 0
        rw [ite_eq_left h]
      have hlt : (collapse C ρ1 T).level i < (collapse C ρ1 T).level j := by
        by_contra h3
        exact hvz ((collapse C ρ1 T).v_eq_zero j i h3)
      rw [level_collapse, level_collapse, ite_eq_right hi1, ite_eq_right hj1] at hlt
      have : C.level i < C.level j := by
        have := C.one_le_level i
        omega
      rw [ih (C.level i) (hj ▸ this) i rfl hi1]
  unfold gateValue
  rw [hw, hs]

variable {C ρ1 T}

/-- On the subcube `(ρ1, F1)`, the gates above level one keep their values. -/
theorem eval_collapseLayered {F1 : Finset (Fin n)} (hT : ∀ i, C.level i = 1 → (T i).card ≤ 1 ∧
      ∀ α α', AgreesOff F1 ρ1 α → AgreesOff F1 ρ1 α' → (∀ x ∈ T i,
          α x = α' x) → C.eval α i = C.eval α' i)
    {α : BitString n} (hα : AgreesOff F1 ρ1 α) (j : Fin C.N) (hj1 : C.level j ≠ 1) :
    (collapseLayered C ρ1 T).eval α j = C.eval α j :=
  (eval_collapseLayered_eq C ρ1 T α _ j rfl hj1).trans (eval_collapse hT hα _ j rfl)

/-- In a layered circuit, an input wire `x` of gate `j` after collapsing comes from a level-one
gate `i` feeding `j` whose free variable is `x`. -/
private theorem exists_of_collapseLayered_w_ne_zero (hC : C.IsLayered) {j : Fin C.N} {x : Fin n}
    (hw : (collapseLayered C ρ1 T).w j x ≠ 0) :
    C.level j ≠ 1 ∧ ∃ i, C.level i = 1 ∧ freeVar C T i = some x ∧ C.v j i ≠ 0 := by
  have hw2 : (if C.level j = 1 then 0 else C.w j x + ∑ i,
      (if C.level i = 1 ∧ freeVar C T i = some x then litDelta C ρ1 T j i else 0)) ≠ 0 := hw
  split_ifs at hw2 with hj1
  · exact absurd rfl hw2
  have hw0 : C.w j x = 0 := by
    by_contra h
    exact hj1 (hC.level_eq_one j x h)
  rw [hw0, zero_add] at hw2
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hw2
  split_ifs at hi with hc
  · exact ⟨hj1, i, hc.1, hc.2, fun hv0 => hi (by simp [litDelta, hv0])⟩
  · exact absurd rfl hi

/-- Collapsing keeps a circuit layered. -/
theorem IsLayered.collapseLayered (hC : C.IsLayered) : (collapseLayered C ρ1 T).IsLayered := by
  constructor
  · intro j x hw
    change (if C.level j = 1 then 1 else C.level j - 1) = 1
    obtain ⟨hj1, i, hi1, -, hv⟩ := exists_of_collapseLayered_w_ne_zero hC hw
    have := hC.level_eq_succ j i hv
    rw [ite_eq_right hj1]
    omega
  · intro j i hv
    change (if C.level j = 1 then 1 else C.level j - 1) =
        (if C.level i = 1 then 1 else C.level i - 1) + 1
    have hv2 : (if C.level i = 1 then 0 else C.v j i) ≠ 0 := hv
    split_ifs at hv2 with hi1
    · exact absurd rfl hv2
    · have h1 := hC.level_eq_succ j i hv2
      have h2 := C.one_le_level i
      rw [ite_eq_right hi1, ite_eq_right (by omega)]
      omega

/-- Collapsing does not add gate-to-gate wires. -/
theorem gateWires_collapseLayered_le : (collapseLayered C ρ1 T).gateWires ≤ C.gateWires := by
  unfold gateWires
  apply sum_le_sum
  intro j _
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  have h2 : (if C.level i = 1 then 0 else C.v j i) ≠ 0 := hi
  split_ifs at h2
  · exact absurd rfl h2
  · exact h2

/-- The new input wires are output wires of the level-one gates that still depend on a free
variable. -/
theorem inputWires_collapseLayered_le (hC : C.IsLayered) (F1 : Finset (Fin n)) :
    (collapseLayered C ρ1 T).inputWires F1 ≤
      ∑ i ∈ univ.filter (fun i => (freeVar C T i).isSome),
          (if C.level i = 1 then C.fanout i else 0) := by
  unfold inputWires
  calc ∑ j, (F1.filter (fun x => (collapseLayered C ρ1 T).w j x ≠ 0)).card
      ≤ ∑ j : Fin C.N, (univ.filter
          (fun i => C.level i = 1 ∧ (freeVar C T i).isSome ∧ C.v j i ≠ 0)).card := by
        apply sum_le_sum
        intro j _
        calc _ ≤ ((univ.filter (fun i => C.level i = 1 ∧ (freeVar C T i).isSome ∧
            C.v j i ≠ 0)).biUnion
                (fun i => (freeVar C T i).toFinset)).card := by
              apply card_le_card
              intro x hx
              obtain ⟨_, hw⟩ := mem_filter.1 hx
              obtain ⟨-, i, hi1, hix, hv⟩ := exists_of_collapseLayered_w_ne_zero hC hw
              exact mem_biUnion.2
                ⟨i, mem_filter.2 ⟨mem_univ _, hi1, by simp [hix], hv⟩, by simp [hix]⟩
          _ ≤ ∑ i ∈ univ.filter (fun i => C.level i = 1 ∧ (freeVar C T i).isSome ∧ C.v j i ≠ 0),
                ((freeVar C T i).toFinset).card := card_biUnion_le
          _ ≤ ∑ i ∈ univ.filter (fun i => C.level i = 1 ∧ (freeVar C T i).isSome ∧ C.v j i ≠ 0),
              1 := by
              apply sum_le_sum
              intro i _
              cases freeVar C T i <;> simp
          _ = _ := by simp
    _ = _ := by
        rw [sum_filter]
        simp only [card_filter, fanout]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        by_cases h1 : C.level i = 1 <;> by_cases h2 : (freeVar C T i).isSome <;> simp [h1, h2]

end CollapseLayered

end LeveledCircuit


end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
