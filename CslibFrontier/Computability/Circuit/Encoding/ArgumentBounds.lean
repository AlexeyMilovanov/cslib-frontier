/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Basic

/-!
# Wire bounds for program codes

`Cslib.Circuits.Program.code_arguments_lt` bounds all the argument numbers of an encoded
program by its total wire count, independent of the position of each gate in the code.
-/

public section

namespace Cslib.Circuits

/-- Every argument number in the program's code names an input or gate. -/
theorem Program.code_arguments_lt {σ : Signature} {n k : ℕ} (p : Program σ n k) :
    ∀ gate ∈ p.code, ∀ j ∈ gate.2, j < n + p.code.length := by
  rw [p.length_code, p.code_eq_ofFn_lines, List.forall_mem_ofFn_iff]
  intro i
  have hl : (Line.ofCode n k (p.lines i).code).isSome := by simp
  exact (Line.isSome_ofCode_iff.mp hl).2

end Cslib.Circuits
