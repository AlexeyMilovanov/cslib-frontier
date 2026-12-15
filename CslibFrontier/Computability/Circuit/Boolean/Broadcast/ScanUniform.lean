/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Broadcast
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Uniform generation of broadcast prefix scans

The scan begins with a false constant. Each subsequent pair of gates checks the incoming
link and combines it with the new source bit. All value positions share the same link bus.

## Main results

* `propagate_uniform` generates the gate and output lists of a single prefix scan.
* `scans_uniform` generates all scans with the shared link wiring.

## References

* [Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction]
-/

public section

namespace Cslib.Circuits.Boolean.broadcastCircuit

open Turing.MultiTapeTM ComputableInPolyTime

private def scanPair (n i : ℕ) : List (Op × List ℕ) :=
  [(.and,[n+i, (n+n) + 2*i]), (.or,[i, (n+n) + (1 + 2*i)])]

private theorem program_code (n j : ℕ) (hj : j ≤ n) :
    (propagateCircuit.program n j hj).code =
      (.const false, []) :: (List.range j).flatMap (scanPair n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [propagateCircuit.program, Program.code_gate, ih, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, scanPair, List.cons_append]
    rw [List.append_assoc]
    rfl

private theorem scan_code (n : ℕ) :
    (propagateCircuit n).code = ((.const false, []) :: (List.range n).flatMap (scanPair n),
      (List.range n).map (fun i => (n+n) + 2*(i+1))) := by
  apply Prod.ext
  · exact program_code n n le_rfl
  · apply List.ext_getElem (by simp [Circuit.code])
    intro i hi hj
    simp only [Circuit.code, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rfl

/-- Generate the two gates per record, including predecessor references and all prefix outputs. -/
theorem propagate_uniform {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun p => (propagateCircuit (n p)).code) enc encCode := by
  simp only [scan_code]
  have hx := fst enc encUnary
  have hi := unary_to_binary.comp (snd enc encUnary)
  have h := unary_to_binary.comp (hn.comp hx)
  have h2 := binary_add' h h
  have hp := binary_mul' (const 2) hi
  have ha := (const (encOut := encOp) Op.and).prod
    ((binary_add' h hi).cons' ((binary_add' h2 hp).cons' (const [])))
  have ho := (const (encOut := encOp) Op.or).prod
    (hi.cons' ((binary_add' h2 (binary_add' (const 1) hp)).cons' (const [])))
  apply prod
  · exact (const (encOut := encGate) (.const false, [])).cons'
      (flatMapWithInput (range.comp hn) (ha.cons' (ho.cons' (const []))))
  · exact mapWithInput (range.comp hn) (binary_add' h2 (binary_mul' (const 2)
      (binary_add' hi (const 1))))

private def scanPins (n w : ℕ) : Fin (w * (n+n)) → Fin (w*n+n) :=
  ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv) ∘
    (fun (bit, field) => field.elim (fun record => Sum.inl (bit,record)) Sum.inr) ∘
    (((Equiv.refl _).prodCongr finSumFinEquiv).trans finProdFinEquiv).symm

private theorem scanPins_val (n w : ℕ) (i : Fin (w * (n + n))) :
    (scanPins n w i).val =
      if i.val % (n+n) < n then i.val % (n+n) + n * (i.val / (n+n))
      else w*n + (i.val % (n+n) - n) := by
  obtain ⟨⟨word,field⟩,rfl⟩ := finProdFinEquiv.surjective i
  have hd : (finProdFinEquiv (word,field)).val / (n+n) = word.val :=
    congrArg (fun u : Fin w × Fin (n+n) => u.1.val) (finProdFinEquiv.symm_apply_apply (word,field))
  have hm : (finProdFinEquiv (word,field)).val % (n+n) = field.val :=
    congrArg (fun u : Fin w × Fin (n+n) => u.2.val) (finProdFinEquiv.symm_apply_apply (word,field))
  rw [hd,hm]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) field <;>
    simp [scanPins, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]

/-- Emit the complete broadcast scan bank, sharing one link per row among all payload bits. -/
theorem scans_uniform {α : Type} {enc : α ↪ List Bool} {n w : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun p => (scans (n p) (w p)).code) enc encCode := by
  have hd := unary_add' hn hn
  have hcount := unary_mul' hw hd
  have hsrc := unary_mul' hw hn
  let ei := Circuit.encWithFinUnary enc (fun p => w p * (n p + n p))
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have hmod := unary_mod' hi (hd.comp hp)
  have hdiv := unary_div' hi (hd.comp hp)
  unfold scans
  apply Circuit.computableInPolyTime_code_comp (unary_to_binary.comp (unary_add' hsrc hn))
    (Circuit.computableInPolyTime_code_replicate (unary_to_binary.comp hd) hw
      (propagate_uniform hn))
  change ComputableInPolyTime (fun p => (Circuit.wiring signature (scanPins (n p) (w p))).code) _ _
  apply Circuit.computableInPolyTime_code_wiring hcount
  simp only [scanPins_val]
  exact unary_to_binary.comp (ite_decide (unary_lt' hmod (hn.comp hp))
    (unary_add' hmod (unary_mul' (hn.comp hp) hdiv))
    (unary_add' (hsrc.comp hp) (unary_sub' hmod (hn.comp hp))))

end Cslib.Circuits.Boolean.broadcastCircuit
