/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Netlist
public import Cslib.Computability.Circuit.Boolean.Basic
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# The step map of a netlist as a Boolean circuit

For fixed inputs `u`, the step map `N.step u : BitString regs → BitString regs` of a netlist is
computed by a circuit of CSLib's De Morgan basis (`Cslib.Circuits.Boolean.signature`: `NOT`,
`AND`, `OR` and the two constants) with at most `∑ c + 2` gates, summing the cost
`c = Cslib.Digital.Op.deMorganCost` of each gate of the netlist
(`Cslib.Digital.Netlist.exists_circuit_step`): an `XOR` or `XNOR` gate takes four De Morgan
gates and `NOT`, `AND`, `OR` one, all counted as four; a lookup table at most `161`, the
disjunctive normal form of its truth table (`Cslib.Circuits.Synthesis.any_all_literal`: at most
`16` rows of four literals); and the inputs `u` and the reads beyond the last signal are the two
constants. This is the form of step map that the iteration library
`Cslib.Circuits.Boolean.Iteration` takes, so its results about iterates (such as
`Cslib.Circuits.Boolean.Iteration.fixed_power`) apply to `(N.step u)^[t]`.

The construction is by induction on the gates, through CSLib's `Cslib.Circuits.Synthesis` and
its De Morgan rules (`Cslib.Circuits.Synthesis.not`, `.and`, `.or`, and
`Cslib.Circuits.Synthesis.xor` for `XOR`); `XNOR` is `(a && b) || !(a || b)`. The netlist need
not be well formed: a missing operand, or one that names a signal not yet computed, reads `false`,
as `Cslib.Digital.Netlist.step` does.

## Main definitions

* `Cslib.Digital.Op.deMorganCost`.

## Main results

* `Cslib.Digital.Netlist.exists_circuit_step`.
-/

public section

/-- The number of De Morgan gates that `Cslib.Digital.Netlist.exists_circuit_step` spends on a
gate: `161` for a lookup table (the disjunctive normal form of its truth table), `4` for the
others. -/
@[expose] def Cslib.Digital.Op.deMorganCost : Cslib.Digital.Op → ℕ
  | .lut4 _ => 161
  | _ => 4

namespace Cslib.Digital.Netlist

open Cslib.Circuits

variable {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}

/-- `XNOR` as `(f && g) || !(f || g)`: four gates, like `XOR`
(`Cslib.Circuits.Synthesis.xor`). -/
private theorem synth_xnor (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => !(f x ^^ g x)} 4 := by
  have hf' := Synthesis.of_mem (I := Boolean.interpretation) hf
  have hg' := Synthesis.of_mem (I := Boolean.interpretation) hg
  exact Synthesis.congr_iff ((hf'.and hg').or (hf'.or hg').not) fun x => by
    cases f x <;> cases g x <;> decide

/-- The functions of all signal numbers of `E`, as functions of the state; a number beyond the
end gives the constant `false`. -/
private def signalFns (E : (Fin n → Bool) → List Bool) : Set ((Fin n → Bool) → Bool) :=
  Set.range fun j x => (E x).getD j false

/-- The disjunctive normal form of a truth table: row `i` is accepted when bit `i` of `init` is
set and the four operand values are the bits of `i`. -/
private theorem any_rows_eq (init : BitVec 16) (b0 b1 b2 b3 : Bool) :
    ((List.range 16).filter fun i => init.getLsbD i).any (fun i =>
      decide (b0 = decide (i % 2 = 1)) && decide (b1 = decide (i / 2 % 2 = 1)) &&
        decide (b2 = decide (i / 4 % 2 = 1)) && decide (b3 = decide (i / 8 % 2 = 1))) =
      init.getLsbD (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat) := by
  rw [List.any_filter]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [List.range_succ]

/-- A lookup table over four available functions, as the disjunctive normal form of its truth
table: at most `16` rows of four literals. -/
private theorem synth_lut4 {F : ℕ → (Fin n → Bool) → Bool} (hF : ∀ i, F i ∈ s)
    (init : BitVec 16) :
    Synthesis Boolean.interpretation s
      {fun x => interpretation (.lut4 init) fun a => F a.val x} 161 := by
  let D := ((List.range 16).filter fun i => init.getLsbD i).map fun i =>
    [(F 0, decide (i % 2 = 1)), (F 1, decide (i / 2 % 2 = 1)), (F 2, decide (i / 4 % 2 = 1)),
      (F 3, decide (i / 8 % 2 = 1))]
  have hD : D.length ≤ 16 := by
    simpa [D] using (List.length_filter_le _ (List.range 16)).trans (by simp)
  have hlit : ∀ c ∈ D, ∀ l ∈ c, l.1 ∈ s := by
    intro c hc l hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> exact hF _
  refine (Synthesis.congr_iff (Synthesis.any_all_literal (D := D) (w := 4)
    (fun c hc => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc; rfl) hlit) fun x => ?_).mono
    subset_rfl subset_rfl (by omega)
  have h := any_rows_eq init (F 0 x) (F 1 x) (F 2 x) (F 3 x)
  simp only [D, List.any_map, Function.comp_def, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_assoc] at h ⊢
  rw [h]
  exact Iff.rfl

private theorem synth_gate (E : (Fin n → Bool) → List Bool) (m : ℕ)
    (hlen : ∀ x, (E x).length = m) (op : Op) (args : List ℕ) :
    Synthesis Boolean.interpretation (signalFns E)
      {fun x => interpretation op fun a => args[a.val]?.elim false ((E x).getD · false)}
      op.deMorganCost := by
  have h (i : ℕ) : (fun x => args[i]?.elim false ((E x).getD · false)) ∈ signalFns E := by
    cases args[i]? with
    | none =>
      exact ⟨m, funext fun x => List.getD_eq_default (E x) false (by rw [hlen x])⟩
    | some w => exact ⟨w, rfl⟩
  have hm (i : ℕ) := Synthesis.of_mem (I := Boolean.interpretation) (h i)
  cases op with
  | not => exact (hm 0).not.mono subset_rfl subset_rfl (by decide)
  | and => exact ((hm 0).and (hm 1)).mono subset_rfl subset_rfl (by decide)
  | or => exact ((hm 0).or (hm 1)).mono subset_rfl subset_rfl (by decide)
  | xor => exact (hm 0).xor (hm 1)
  | xnor => exact synth_xnor (h 0) (h 1)
  | lut4 init => exact synth_lut4 h init

private theorem synth_evalCode (gs : List (Op × List ℕ)) :
    ∀ (E : (Fin n → Bool) → List Bool) (m c : ℕ), (∀ x, (E x).length = m) →
      Synthesis Boolean.interpretation (Circuits.inputs n) (signalFns E) c →
      Synthesis Boolean.interpretation (Circuits.inputs n)
        (signalFns fun x => evalCode interpretation false (E x) gs)
        (c + (gs.map fun g => g.1.deMorganCost).sum) := by
  induction gs with
  | nil => exact fun _ _ _ _ h => h
  | cons g gs ih =>
    intro E m c hlen h
    obtain ⟨op, args⟩ := g
    have h' := h.comp ((synth_gate E m hlen op args).mono Set.subset_union_right subset_rfl le_rfl)
    have := ih (fun x => evalCodeStep interpretation false (E x, (op, args))) (m + 1)
      (c + op.deMorganCost) (fun x => by simp [evalCodeStep, hlen x]) (h'.mono subset_rfl ?_ le_rfl)
    · rw [List.map_cons, List.sum_cons, ← Nat.add_assoc]
      exact this
    rintro _ ⟨j, rfl⟩
    by_cases h1 : j < m
    · refine Or.inl ⟨j, funext fun x => ?_⟩
      simp only [evalCodeStep, List.getD_append_singleton, hlen, h1, ↓reduceIte]
    by_cases h2 : j = m
    · refine Or.inr (funext fun x => ?_)
      subst h2
      simp only [evalCodeStep, List.getD_append_singleton, hlen, lt_irrefl, ↓reduceIte]
    · refine Or.inl ⟨m, funext fun x => ?_⟩
      simp only [evalCodeStep, List.getD_append_singleton, hlen, h1, h2, ↓reduceIte]
      rw [List.getD_eq_default _ _ (by rw [hlen])]

/-- **The step map is a Boolean circuit**: for fixed inputs `u`, a De Morgan circuit with at
most `∑ c + 2` gates computes `N.step u`, summing the cost `c` (`Cslib.Digital.Op.deMorganCost`:
`161` for a lookup table, `4` for the other gates) over the gates of the netlist. -/
theorem exists_circuit_step (N : Netlist) (u : BitString N.inputs) :
    ∃ c : Circuit Boolean.signature N.regs N.regs,
      c.Computes Boolean.interpretation (N.step u) ∧
        c.size ≤ (N.gates.map fun g => g.1.deMorganCost).sum + 2 := by
  have hconst (b : Bool) :
      Synthesis Boolean.interpretation (Circuits.inputs N.regs) {fun _ => b} 1 :=
    Synthesis.nullary (I := Boolean.interpretation) (Boolean.Op.const b) rfl
  have h0 := ((Synthesis.of_subset (subset_refl (Circuits.inputs N.regs))).union
    ((hconst false).union (hconst true))).mono subset_rfl
      (t' := signalFns fun x => List.ofFn u ++ List.ofFn x) ?_ (le_refl 2)
  · obtain ⟨c, hc, hsize⟩ := (synth_evalCode N.gates _ (N.inputs + N.regs) _
      (fun x => by simp) h0).mono
      subset_rfl (t' := Set.range fun (i : Fin N.regs) x => N.step u x i)
      (by rintro _ ⟨i, rfl⟩; exact ⟨N.next.getD i 0, rfl⟩) le_rfl |>.exists_circuit_outputs
    exact ⟨c, hc, by omega⟩
  rintro _ ⟨j, rfl⟩
  simp only [List.getD_ofFn_append]
  split_ifs with h1 h2
  · cases u ⟨j, h1⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨⟨j - N.inputs, h2⟩, rfl⟩
  · exact Or.inr (Or.inl rfl)

end Cslib.Digital.Netlist
