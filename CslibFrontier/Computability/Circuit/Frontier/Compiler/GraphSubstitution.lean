/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.GraphBudget
import CslibFrontier.Computability.Circuit.Boolean.Substitution

/-!
# Graph networks for substitutions of bits

A substitution supplies each output with an input bit or a constant. The same construction
handles missing and repeated inputs and accepts arbitrary finite port labels.
-/

namespace Cslib.Circuits.Frontier.Compiler

open Boolean Function

/-- A function graph can select and repeat input coordinates or supply constant bits.
The circuit shares its two constant gates across all selected outputs. -/
public theorem HasGraphNetwork.substitution {R : Type*} [CommSemiring R] {I J : Type}
    [Finite I] [Finite J] (wire : J → I ⊕ Bool) :
    HasGraphNetwork R (fun x => Sum.elim x id ∘ wire)
      (2 * Nat.card I + 8 + 4 * Nat.card J) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let e := Fintype.equivFin I
  let d := Fintype.equivFin J
  let select := Sum.map e id ∘ wire ∘ d.symm
  let c := substituteCircuit select
  have h := (HasGraphNetwork.of_circuit (R := R) c interpretation
    c.fanInAtMost_two).reindex e d
  have hf (x : I → Bool) :
      c.eval interpretation (x ∘ e.symm) ∘ d = Sum.elim x id ∘ wire := by
    funext j
    simp only [c, eval_substituteCircuit, substitute, select, comp_apply, Equiv.symm_apply_apply]
    cases wire j <;> simp
  simpa only [hf, c, size_substituteCircuit, Nat.card_eq_fintype_card] using h

end Cslib.Circuits.Frontier.Compiler
