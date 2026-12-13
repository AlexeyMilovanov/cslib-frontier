/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.EncLen

/-!
# Bounding the binary encoding of an arithmetic circuit

The complete serialized code of an arithmetic circuit, with its operation tags, constants, wire
numbers, outputs and framing, has length linear in the number of gates once a bound on the encoded
operations and a bound on the encoded wire references are given. Constants are charged through the
bound on the operations, so the same statement covers a fixed finite carrier, residues below a
binary modulus and integers of bounded bit length.

## Main results

* `Cslib.Circuits.Arithmetic.length_encCode_le`: the encoded code of an arithmetic circuit, in its
  gate count, a bound on its encoded operations and a bound on its encoded wire references.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM

/-- The encoded code of an arithmetic circuit with `M` outputs has length at most
`2 * (size * (2 * (2 * P + 1 + 2 * (2 * L + 1)) + 1)) + 1 + M * (2 * L + 1)` when every operation
of its gate list encodes in at most `P` bits and every wire reference in at most `L` bits. Each
gate has at most two arguments. -/
theorem length_encCode_le {F : Type} (eF : F ↪ List Bool) {N M : ℕ}
    (c : Circuit (arithSignature F) N M) {P L : ℕ}
    (hop : ∀ g ∈ c.code.1, (ArithOp.encoding eF g.1).length ≤ P)
    (hwire : ∀ w : Wire N c.size, (encNat w.toNat).length ≤ L) :
    (Circuit.encCode (ArithOp.encoding eF) c.code).length ≤
      2 * (c.size * (2 * (2 * P + 1 + 2 * (2 * L + 1)) + 1)) + 1 + M * (2 * L + 1) := by
  have hline (gate : ArithOp F × List ℕ) (hgate : gate ∈ c.code.1) :
      (Circuit.encGate (ArithOp.encoding eF) gate).length ≤ 2 * P + 1 + 2 * (2 * L + 1) := by
    have hr := hop gate hgate
    change gate ∈ c.program.code at hgate
    rw [Program.code_eq_ofFn_lines] at hgate
    obtain ⟨line, rfl⟩ := List.mem_ofFn.mp hgate
    set ln := c.program.lines line
    have hlen : (encList encNat ln.code.2).length ≤ 2 * (2 * L + 1) :=
      (Boolean.length_encList_encNat_wires_le (L := L) ln.wires
        fun j => hwire (ln.wires j)).trans
        (Nat.mul_le_mul_right _ (by cases ln.op <;> simp))
    enc_len [Circuit.encGate]
  have hg := length_encList_le_mul (Circuit.encGate (ArithOp.encoding eF))
    (Circuit.length_code_fst c).le hline
  have ho : (encList encNat c.code.2).length ≤ M * (2 * L + 1) :=
    Boolean.length_encList_encNat_wires_le c.outputs fun j => hwire (c.outputs j)
  enc_len [Circuit.encCode]

end Cslib.Circuits.Arithmetic
