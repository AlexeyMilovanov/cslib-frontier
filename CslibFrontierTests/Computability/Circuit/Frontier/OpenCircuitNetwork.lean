/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Circuit.Frontier.Compiler.OpenBitNetwork
import CslibFrontier.Computability.Circuit.Frontier.Compiler.GraphBudget
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Normalize
import CslibFrontier.Computability.Circuit.InnerSize
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Compiling repeated and unread inputs

A binary AND reads the first input twice and ignores the second. Over the field with two
elements, setting the first bit to true gives contraction one for either value of the second bit.
A separate network has a loop and an exterior bit on one vertex. Giving it an equality leaf
must preserve the multiplicity of its accepting internal labels.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Frontier.OpenCircuitNetwork

open Cslib.Circuits Cslib.Circuits.Frontier

private def circuit : Circuit (fullSignature 2 Bool) 2 1 :=
  Circuit.oneGate (.fn fun b => b 0 && b 1) (fun _ => 0)

private def dupOutputCircuit : Circuit (fullSignature 2 Bool) 2 2 where
  program := circuit.program
  outputs _ := circuit.outputs 0

/-- Composing the duplicated-output circuit with the one-output circuit internalizes two
bits and deducts their four former exterior incidences from the size bound. -/
example : Compiler.HasGraphNetwork (ZMod 2)
    (circuit.eval fullInterpretation ∘ dupOutputCircuit.eval fullInterpretation) 24 := by
  have h₁ := Compiler.HasGraphNetwork.of_circuit (R := ZMod 2) dupOutputCircuit
    fullInterpretation dupOutputCircuit.fanInAtMost_fullSignature
  have h₂ := Compiler.HasGraphNetwork.of_circuit (R := ZMod 2) circuit
    fullInterpretation circuit.fanInAtMost_fullSignature
  apply (h₁.comp h₂).mono
  rw [Nat.card_fin]
  decide

/-- Exposing all inputs and outputs of a two-output circuit with an unread input and repeated
output coordinates gives a trivalent open graph network of volume at most `24`. Both matching
and mismatching output assignments are distinguished by contraction and local trace weights. -/
example :
    let N := Compiler.openGraphNetwork dupOutputCircuit fullInterpretation (ZMod 2)
    N.Trivalent ∧ N.volume ≤ 24 ∧
      (∀ [Fintype (Compiler.Vertex dupOutputCircuit)] [Fintype (Compiler.Edge dupOutputCircuit)]
          [DecidableEq (Compiler.Edge dupOutputCircuit)],
        N.contraction (Sum.elim (fun i => i = 0) (fun _ => true)) = 1 ∧
        N.contraction (Sum.elim (fun i => i = 0) (fun o => o = 0)) = 0) ∧
      (∀ [Fintype (Compiler.Vertex dupOutputCircuit)],
        (∏ v, N.tensor v
          (fun e => dupOutputCircuit.program.trace fullInterpretation
            (fun i => decide (i = 0)) e.signal.val)
          (Sum.elim (fun i => i = 0) (fun _ => true))) = 1 ∧
        (∏ v, N.tensor v
          (fun e => dupOutputCircuit.program.trace fullInterpretation
            (fun i => decide (i = 0)) e.signal.val)
          (Sum.elim (fun i => i = 0) (fun o => o = 0))) = 0 ∧
        (∏ v, N.tensor v (fun _ => false)
          (Sum.elim (fun i => i = 0) (fun _ => true))) = 0) := by
  have hfan : dupOutputCircuit.FanInAtMost 2 := dupOutputCircuit.fanInAtMost_fullSignature
  have hgood : ∀ o : Fin 2, dupOutputCircuit.eval fullInterpretation
      (fun i => decide (i = 0)) o = true := fun _ => rfl
  have hbad : ¬ ∀ o : Fin 2, dupOutputCircuit.eval fullInterpretation
      (fun i => decide (i = 0)) o = decide (o = 0) := fun h => by
    simpa [hgood 1] using h 1
  have htrace : (fun _ : Compiler.Edge dupOutputCircuit => false) ≠
      fun e => dupOutputCircuit.program.trace fullInterpretation
        (fun i => decide (i = 0)) e.signal.val := fun h => by
    have h0 := congrFun h (Compiler.outEdge dupOutputCircuit 0)
    rw [Compiler.signal_deliverEdge] at h0
    exact Bool.false_ne_true (h0.trans (hgood 0))
  refine ⟨Compiler.openGraphNetwork_trivalent dupOutputCircuit fullInterpretation (ZMod 2) hfan,
    Compiler.openGraphNetwork_volume_le dupOutputCircuit fullInterpretation (ZMod 2) hfan,
    ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [Compiler.openGraphNetwork_contraction]
    simp [hgood]
  · rw [Compiler.openGraphNetwork_contraction]
    simp [hbad]
  · rw [Compiler.openGraphNetwork_weight]
    simp [hgood]
  · rw [Compiler.openGraphNetwork_weight]
    simp [hbad]
  · rw [Compiler.openGraphNetwork_weight]
    simp [htrace]

example :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork (ZMod 2) (Fin 2) V E), N.Trivalent ∧ N.volume ≤ 17 ∧
        ∀ x, N.contraction x = if x 0 then 1 else 0 := by
  obtain ⟨V, E, iV, iE, dE, N, ht, hv, hc⟩ :=
    Compiler.exists_trivalent_openBitNetwork circuit fullInterpretation (ZMod 2)
      circuit.fanInAtMost_fullSignature
  refine ⟨V, E, iV, iE, dE, N, ht, hv, fun x => ?_⟩
  rw [hc]
  change (if x 0 && x 0 then (1 : ZMod 2) else 0) = _
  rw [Bool.and_self]

private def loop : OpenBitNetwork ℕ Unit Unit Unit where
  src _ := ()
  tgt _ := ()
  site _ := ()
  tensor _ α x := if α () = x () then 1 else 0
  tensor_congr _ α β h := by rw [h () (Or.inl rfl)]
  exterior_congr _ _ x y h := by rw [h () rfl]

open scoped Classical in
example : ∃ M : OpenBitNetwork ℕ Unit (Unit ⊕ Unit)
    ({e : Unit // loop.src e ≠ loop.tgt e} ⊕ Unit),
    M.IsNormalized ∧ M.volume = 4 ∧ ∀ x, M.contraction x = 1 := by
  have ht : loop.Trivalent := by intro v; cases v; simp [loop]
  obtain ⟨M, hM, _, hc⟩ := loop.exists_normalized ht
  refine ⟨M, hM, ?_, fun x => (hc x).trans ?_⟩
  · simp [OpenBitNetwork.volume, loop]
  classical
  simp only [TensorNetwork.contraction, Finset.sum_apply, Fintype.prod_unique,
    loop]
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
  change (if true = x () then 1 else 0) + (if false = x () then 1 else 0) = (1 : ℕ)
  cases x () <;> decide

/-- A three-vertex path with two free internal bits and an exterior bit at the last vertex. -/
private def path : OpenBitNetwork ℕ Unit (Fin 3) Bool where
  src e := if e then 1 else 0
  tgt e := if e then 2 else 1
  site _ := 2
  tensor _ _ _ := 1
  tensor_congr _ _ _ _ := rfl
  exterior_congr _ _ _ _ _ := rfl

/-- Group the first two vertices. One bit is summed in their table and one wire still crosses
the cut. The contracted network counts all four original labelings. -/
example : let g (i : Fin 3) := decide (i = 2)
    (path.coarsen g).volume = 4 ∧ (path.coarsen g).contraction (fun _ => false) = 4 ∧
    (path.coarsen g).Loopless ∧ (path.coarsen g).site () = true ∧
    ∀ e : {e // g (path.src e) ≠ g (path.tgt e)},
      (path.coarsen g).src e = false ∧ (path.coarsen g).tgt e = true := by
  dsimp only
  constructor
  · simp only [OpenBitNetwork.volume, Nat.card_eq_fintype_card]
    decide
  · refine ⟨?_, path.loopless_coarsen _, ?_, ?_⟩
    · rw [OpenBitNetwork.contraction_coarsen]
      simp [TensorNetwork.contraction, path]
    · simp [OpenBitNetwork.coarsen, OpenBitNetwork.group, path]
    · intro e
      simp only [OpenBitNetwork.coarsen, OpenBitNetwork.src_eraseLoops,
        OpenBitNetwork.tgt_eraseLoops, OpenBitNetwork.group]
      rcases e with ⟨b, hb⟩
      cases b
      · exact (hb rfl).elim
      · exact ⟨rfl, rfl⟩

end CslibFrontierTests.Computability.Circuit.Frontier.OpenCircuitNetwork
