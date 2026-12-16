/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.WordRAM.ExactDegree
import CslibFrontier.Computability.WordRAM.Turing.Overhead

/-!
# Width-sensitive simulation overhead for the exact basis

All exact primitives fit the same cubic estimate as sparse-memory scanning.
Initial input length, time allowance and word width remain distinct inputs to
the bound.

## Main results

* `Program.computableInO_of_executes_exact` turns a bounded execution at a chosen width
  into a multitape computation without a separate predicate on allowed widths.
-/

public section

namespace Cslib.WordRAM

open Turing.MultiTapeTM

/-- Exact word-RAM execution on a fixed program has cubic overhead per step in
the product of word width and a bound on the number of stored cells. -/
theorem Program.computableInO_of_executes_exact
    {α : Type} {encIn : α ↪ List Bool} {r : ℕ}
    (p : Program .exact r) {words : α → List ℕ} {f width steps Tw Sw Te Se Ts Ss : α → ℕ}
    (runs : ∀ a, ∃ t ≤ steps a, Executes (width a) p (.init (words a)) (f a) t)
    (hwidth : Turing.MultiTapeTM.ComputableInOWithOutput width encIn encUnary Tw Sw)
    (hfits : ∀ a, InputFits (width a) (words a))
    (hencode : Turing.MultiTapeTM.ComputableInOWithOutput words encIn
      (encList encNat) Te Se)
    (hsteps : Turing.MultiTapeTM.ComputableInOWithOutput steps encIn encNat Ts Ss) :
    Turing.MultiTapeTM.ComputableInOWithOutput f encIn encNat
      (fun a => (encIn a).length + Tw a + Te a + Ts a + (steps a + 1) *
        (((words a).length + steps a + 1) * (width a + 1)) ^ 3)
      (fun a => (encIn a).length + Sw a + Se a + Ss a +
        (((words a).length + steps a + 1) * (width a + 1)) ^ 3) := by
  have h : p.ComputesInTime (fun _ => words) (fun a _ => steps a)
      (fun a w => w = width a) f := by
    rintro a _ rfl _
    obtain ⟨t, ht, hex⟩ := runs a
    exact ⟨t, hex, ht⟩
  exact h.computableInO_of_width Basis.exact.cubicPrimitives_hasDegree hwidth
    (fun _ => rfl) hfits hencode hsteps (fun _ => le_rfl)

end Cslib.WordRAM
