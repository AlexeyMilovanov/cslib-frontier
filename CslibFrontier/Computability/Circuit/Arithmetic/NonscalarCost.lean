/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic
public import Cslib.Computability.Circuit.Simulation
import CslibFrontier.Computability.Circuit.Simulation

/-!
# Nonscalar multiplications in formal arithmetic circuits

Count a multiplication exactly when neither input computes a constant polynomial. This is
a property of the formal trace. For example, a wire carrying `X ^ 2 + X` over the binary
field is nonconstant even though it vanishes at both elements of the field.

The degree method and the extraction of bilinear algorithms use the same gate count.
-/

public section

namespace Cslib.Circuits

variable {K : Type*} [CommSemiring K] {n g m : ℕ}

/-- The input at port `idx` of a multiplication gate. -/
@[expose] def Line.mulWire (line : Line (arithSignature K) n g) (h : line.op = .mul) (idx : Fin 2) :
    Wire n g :=
  line.wires (Fin.cast (congrArg (arithSignature K).Arity h).symm idx)

/-- Gate `k` of `p` is a *nonscalar multiplication* when its operation is `.mul` and neither input
wire computes a constant polynomial `C a`. -/
@[expose] def Program.IsNonscalarMulGate (p : Program (arithSignature K) n g) (k : Fin g) : Prop :=
  ∃ hop : (p.lines k).op = .mul,
    p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X
        ((p.lines k).mulWire hop 0) ∉
      Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) ∧
    p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X
        ((p.lines k).mulWire hop 1) ∉
      Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K)

/-- The number of nonscalar multiplication gates in an arithmetic program `p`. -/
@[expose] noncomputable def Program.nonscalarMulCost (p : Program (arithSignature K) n g) : ℕ :=
  open Classical in
  ∑ k : Fin g, if p.IsNonscalarMulGate k then 1 else 0

/-- The number of nonscalar multiplication gates in an arithmetic circuit `c`. -/
@[expose] noncomputable def Circuit.nonscalarMulCost (c : Circuit (arithSignature K) n m) : ℕ :=
  c.program.nonscalarMulCost

theorem Program.isNonscalarMulGate_gate_castSucc (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (k : Fin g) :
    (p.gate line).IsNonscalarMulGate k.castSucc ↔ p.IsNonscalarMulGate k := by
  unfold Program.IsNonscalarMulGate
  rw [Program.lines_gate_castSucc]
  simp only [Line.mulWire, Line.mapWires, Wire.Renaming.castSucc_apply, Function.comp_apply,
    Program.trace_gate_castSucc]

@[simp] theorem Program.nonscalarMulCost_empty :
    (Program.empty : Program (arithSignature K) n 0).nonscalarMulCost = 0 := by
  simp [Program.nonscalarMulCost]

theorem Program.nonscalarMulCost_gate (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) :
    (p.gate line).nonscalarMulCost =
      letI := Classical.propDecidable
      p.nonscalarMulCost + if (p.gate line).IsNonscalarMulGate (Fin.last g) then 1 else 0 := by
  classical
  simp only [Program.nonscalarMulCost, Fin.sum_univ_castSucc]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact if_congr (Program.isNonscalarMulGate_gate_castSucc p line k) rfl rfl

theorem Program.nonscalarMulCost_le_mulCost (p : Program (arithSignature K) n g) :
    p.nonscalarMulCost ≤ p.cost ArithOp.mulCost := by
  classical
  rw [Program.nonscalarMulCost, Program.cost_eq_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs with h
  · obtain ⟨hop, -⟩ := h
    simp [hop, ArithOp.mulCost]
  · exact Nat.zero_le _

/-- Nonscalar multiplication count is at most total multiplication count. -/
theorem Circuit.nonscalarMulCost_le_mulCost (c : Circuit (arithSignature K) n m) :
    c.nonscalarMulCost ≤ c.program.cost ArithOp.mulCost :=
  c.program.nonscalarMulCost_le_mulCost

/-- Nonscalar multiplication count is at most circuit size. -/
theorem Circuit.nonscalarMulCost_le_size (c : Circuit (arithSignature K) n m) :
    c.nonscalarMulCost ≤ c.size :=
  c.nonscalarMulCost_le_mulCost.trans <| by
    simpa using c.program.cost_le_mul (b := 1) fun op => by cases op <;> simp [ArithOp.mulCost]

end Cslib.Circuits
