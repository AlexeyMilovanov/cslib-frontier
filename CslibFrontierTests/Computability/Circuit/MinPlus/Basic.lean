/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.MinPlus.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for Tropical `(min, +)` Circuits and Matrix Multiplication Upper Bounds

Concrete `2 × 2 × 2` matrix multiplication witnesses exercising `minPlusMatMulCircuit`,
`minPlusMatMulCircuit_size`, `minPlusMatMulCircuit_addCost`, `minPlusMatMulCircuit_minCost`,
`minPlusMatMulCircuit_computes`, `ecomplexity_minPlusMatMulFn_le`,
`trace_eq_inf'_wireForms`, `mem_wireForms_triple_of_computes`, `exists_pairBirthAddGate`,
and `not_constForm_mem_output_wireForms`.
-/

namespace CslibFrontierTests.Computability.Circuit.MinPlus.Basic

open Cslib.Circuits Cslib.Circuits.MinPlus

/-- Concrete `2 × 2 × 2` naive tropical matmul circuit has exact size `12` (`8` add + `4` min via
`Program.cost`), evaluates `(A ⊗ B)_{0, 1} = min(1 + 4, 2 + 1) = 3`, and certifies the `ecomplexity`
upper bound. -/
example :
    let C := minPlusMatMulCircuit 2 2 2 (by decide)
    let A : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![5, 0]]
    let B : Fin 2 → Fin 2 → ℝ := ![![3, 4], ![2, 1]]
    C.size = 12 ∧
    C.program.cost addCost = 8 ∧
    C.program.cost minCost = 4 ∧
    C.eval interpretation (mkMatMulInput A B) (finProdFinEquiv (0, 1)) = 3 ∧
    ecomplexity interpretation (minPlusMatMulFn 2 2 2 (by decide)) ≤ (12 : ℕ) := by
  intro C A B
  refine ⟨minPlusMatMulCircuit_size 2 2 2 (by decide),
    minPlusMatMulCircuit_addCost 2 2 2 (by decide),
    minPlusMatMulCircuit_minCost 2 2 2 (by decide), ?_,
    ecomplexity_minPlusMatMulFn_le 2 2 2 (by decide)⟩
  rw [minPlusMatMulCircuit_computes 2 2 2 (by decide), minPlusMatMulFn_apply]
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq (by
      simp only [A, B]
      norm_num)
  · refine Finset.le_inf' _ _ fun k _ => ?_
    match k with
    | 0 =>
      simp only [A, B]
      norm_num
    | 1 =>
      simp only [A, B]
      norm_num

/-- `trace_eq_inf'_wireForms` relates the concrete `(1, 1)` output trace on
`minPlusMatMulCircuit 2 2 2` to the `Finset.inf'` over its syntactic `wireForms`, evaluating
`min (5 + 4) (0 + 1) = 1`. -/
example :
    let C := minPlusMatMulCircuit 2 2 2 (by decide)
    let A : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![5, 0]]
    let B : Fin 2 → Fin 2 → ℝ := ![![3, 4], ![2, 1]]
    let w := C.outputs (finProdFinEquiv (1, 1))
    (wireForms C.program w).inf' (wireForms_nonempty C.program w)
      (fun f => f.eval (mkMatMulInput A B)) = 1 := by
  intro C A B w
  rw [← trace_eq_inf'_wireForms C.program (mkMatMulInput A B) w]
  change C.eval interpretation (mkMatMulInput A B) (finProdFinEquiv (1, 1)) = 1
  rw [minPlusMatMulCircuit_computes 2 2 2 (by decide), minPlusMatMulFn_apply]
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq (by
      simp only [A, B]
      norm_num)
  · refine Finset.le_inf' _ _ fun k _ => ?_
    match k with
    | 0 =>
      simp only [A, B]
      norm_num
    | 1 =>
      simp only [A, B]
      norm_num

/-- On `minPlusMatMulCircuit 2 2 2`, output `(0, 1)` contains the linear form
`A_{0, 1} + B_{1, 1}` (`LinearForm.pairForm`) and contains no constant linear form
(`not_constForm_mem_output_wireForms`). -/
example :
    let C := minPlusMatMulCircuit 2 2 2 (by decide)
    LinearForm.pairForm (inputA 2 2 2 0 1) (inputB 2 2 2 1 1) 0 ∈
      wireForms C.program (C.outputs (finProdFinEquiv (0, 1))) ∧
    LinearForm.constForm 0 ∉
      wireForms C.program (C.outputs (finProdFinEquiv (0, 1))) := by
  intro C
  have hcomp := minPlusMatMulCircuit_computes 2 2 2 (by decide)
  exact ⟨mem_wireForms_triple_of_computes (by decide) C hcomp 0 1 1,
    not_constForm_mem_output_wireForms (by decide) C hcomp 0⟩

/-- `exists_pairBirthAddGate` locates an addition gate for `A_{0, 1} + B_{1, 1}` in
`minPlusMatMulCircuit 2 2 2`. -/
example :
    let C := minPlusMatMulCircuit 2 2 2 (by decide)
    ∃ j : Fin C.size, (C.program.lines j).op = .add ∧
      ConstReaches C.program (.gate j) (C.outputs (finProdFinEquiv (0, 1))) := by
  intro C
  have hmem : LinearForm.pairForm (inputA 2 2 2 0 1) (inputB 2 2 2 1 1) 0 ∈
      wireForms C.program (C.outputs (finProdFinEquiv (0, 1))) :=
    mem_wireForms_triple_of_computes (by decide) C
      (minPlusMatMulCircuit_computes 2 2 2 (by decide)) 0 1 1
  obtain ⟨j, hop, hreach, _⟩ := exists_pairBirthAddGate hmem
  exact ⟨j, hop, hreach⟩

/-- Ordinary-`import` unfolding of `@[expose] minPlusMatMulCircuit` and extraction via
`mem_wireForms_finSum_of_eval_eq` and `mem_wireForms_pairForm_of_eval_eq` without explicit
injectivity or distinctness hypotheses. -/
example :
    (minPlusMatMulCircuit 1 1 1 (by decide)).outputs 0 =
      (minSumCircuit 0 (fun _ => 0) (fun _ => 1)).outputs 0 ∧
    (let P : Cslib.Circuits.Program signature 2 1 :=
        Cslib.Circuits.Program.empty.gate ⟨.add, ![.input 0, .input 1]⟩;
      LinearForm.pairForm (0 : Fin 2) 1 0 ∈ wireForms P (.gate 0) ∧
      ⟨fun v => ∑ i : Fin 2, Pi.single (M := fun _ => ℕ) (![(0 : Fin 2), 1] i) 1 v, 0⟩ ∈
        wireForms P (.gate 0)) := by
  refine ⟨rfl, ?_⟩
  dsimp only
  let P : Cslib.Circuits.Program signature 2 1 :=
    Cslib.Circuits.Program.empty.gate ⟨.add, ![.input 0, .input 1]⟩
  have htrace (x : Fin 2 → ℝ) : P.trace interpretation x (.gate 0) = x 0 + x 1 := by
    change P.eval interpretation x (Fin.last 0) = x 0 + x 1
    rw [Cslib.Circuits.Program.eval_gate_last]
    simp [Cslib.Circuits.Line.eval, interpretation]
  refine ⟨mem_wireForms_pairForm_of_eval_eq fun w₁ w₂ _ _ _ _ => ?_,
    mem_wireForms_finSum_of_eval_eq fun ws _ _ _ _ => ?_⟩
  · rw [htrace]
    simp [show (1 : Fin 2) ≠ 0 by decide]
  · rw [htrace, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
    have hinj : Function.Injective ![(0 : Fin 2), 1] := fun a b => by revert a b; decide
    change Function.extend ![(0 : Fin 2), 1] ws _ (![(0 : Fin 2), 1] 0) +
        Function.extend ![(0 : Fin 2), 1] ws _ (![(0 : Fin 2), 1] 1) = ws 0 + ws 1
    rw [hinj.extend_apply, hinj.extend_apply]

end CslibFrontierTests.Computability.Circuit.MinPlus.Basic
