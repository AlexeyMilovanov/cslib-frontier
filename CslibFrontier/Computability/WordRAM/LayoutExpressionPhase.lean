/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutExpressionBank
import CslibFrontier.Computability.WordRAM.LayoutExpressionAssignments
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Execute a native phase and retain the successor's compact registers

The assignment compiler reads the original input before overwriting the low registers
with the successor state. The called program runs in the high registers, so its memory
changes survive and the successor state is ready for the next iteration.

## Main results

* `phase_for_outputs` compiles a call with fixed overhead and retains the memory produced
  by its body. Only the input registers need initial values.
-/

public section

namespace Cslib.WordRAM.LayoutExpression.Assignments

/-- Run a fixed program on computed arguments, retaining its memory result and leaving
`succ a` in the low registers. The extra registers may have arbitrary initial values. -/
theorem phase_for_outputs {α : Type*} {n r : ℕ} {env succ : α → Fin n → ℕ}
    {args : α → Fin r → ℕ} (forms : Bank env (fun a => Fin.append (succ a) (args a)))
    (body : Code .exact r) :
    ∃ (extra overhead : ℕ) (p : Code .exact (n + extra)),
      ∀ a (x : Data (n + extra)) w (u : Data r) t,
        (∀ i, x.regs (i.castAdd extra) = env a i) → (∀ j, Fits w (Fin.append (succ a) (args a) j)) →
        ExecWithin w body ⟨args a, x.mem⟩ u t →
        ∃ y, ExecWithin w p x y (overhead + t) ∧ y.mem = u.mem ∧
          ∀ i, y.regs (i.castAdd extra) = succ a i := by
  obtain ⟨m, time, emit⟩ := for_outputs env _ forms
  let extra := max m r
  let tmp : Fin m ↪ Fin (n + extra) :=
    Fin.castLEEmb ((le_max_left m r).trans (Nat.le_add_left extra n))
  let dst : Fin (n + r) ↪ Fin (n + extra) :=
    Fin.castLEEmb (Nat.add_le_add_left (le_max_right m r) n)
  let call := (Fin.natAddEmb n : Fin r ↪ Fin (n + r)).trans dst
  obtain ⟨init, go⟩ := emit (Fin.castAdd extra) tmp dst
  refine ⟨extra, time, .seq init (body.rename call), ?_⟩
  intro a x w u t reads fits execute
  obtain ⟨z, start, mem, values, _⟩ := go a x w tmp.injective dst.injective reads fits
  have view : z.comap call = ⟨args a, x.mem⟩ :=
    Data.ext (funext fun i => (values (i.natAdd n)).trans (Fin.append_right ..)) mem
  have run : ExecWithin w (body.rename call) z (u.extend call z) t :=
    (view.symm ▸ execute).rename call.injective
  refine ⟨_, start.seq run, rfl, fun i => ?_⟩
  have off (j : Fin r) : call j ≠ i.castAdd extra :=
    fun eq => Fin.castAdd_ne_natAdd i j (dst.injective eq.symm)
  exact (Data.extend_regs_of_forall_ne u z _ off).trans
    ((values (i.castAdd r)).trans (Fin.append_left ..))

end Cslib.WordRAM.LayoutExpression.Assignments
