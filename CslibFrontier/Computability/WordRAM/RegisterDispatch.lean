/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured

/-!
# Select a program from the live public registers

A fixed tree of native comparisons identifies the zero inputs. Its execution uses at most two
ticks per public register before the selected program starts on the same machine state.
-/

@[expose] public section

namespace Cslib.WordRAM

variable {B : Basis} {n R : ℕ}

/-- Select a continuation by comparing each source register with the zero register. -/
def dispatch (zero : Fin R) : {n : ℕ} → (Fin n → Fin R) →
    ((Fin n → Bool) → Code B R) → Code B R
  | 0, _, p => p Fin.elim0
  | k + 1, src, p =>
    .branch (.eq (src 0) zero)
      (dispatch zero (n := k) (src ∘ Fin.succ) (fun m => p (Fin.cons true m)))
      (dispatch zero (n := k) (src ∘ Fin.succ) (fun m => p (Fin.cons false m)))

theorem dispatch_exec (zero : Fin R) (src : Fin n → Fin R)
    (p : (Fin n → Bool) → Code B R) (mask : Fin n → Bool)
    {w t : ℕ} {x y : Data R} (z : x.regs zero = 0)
    (matchesInput : ∀ i, mask i = true ↔ x.regs (src i) = 0)
    (go : ExecWithin w (p mask) x y t) :
    ExecWithin w (dispatch zero src p) x y (t + 2 * n) := by
  induction n with
  | zero =>
    have eq : Fin.elim0 = mask := funext (fun i => i.elim0)
    simpa only [dispatch, eq, Nat.mul_zero, Nat.add_zero] using go
  | succ k ih =>
    let tail := mask ∘ Fin.succ
    have cons : Fin.cons (mask 0) tail = mask := funext (Fin.cases rfl (fun _ => rfl))
    have rest (i) : tail i = true ↔ x.regs ((src ∘ Fin.succ) i) = 0 := matchesInput i.succ
    cases head : mask 0 with
    | true =>
      rw [head] at cons
      have test : (Cond.eq (src 0) zero).Holds x := ((matchesInput 0).mp head).trans z.symm
      have selected : ExecWithin w (p (Fin.cons true tail)) x y t := cons.symm ▸ go
      exact (ExecWithin.branch_pos test
        (ih (src ∘ Fin.succ) (fun m => p (Fin.cons true m)) tail rest selected)).mono (by omega)
    | false =>
      rw [head] at cons
      have test : ¬(Cond.eq (src 0) zero).Holds x := fun h => by
        have eq := (matchesInput 0).mpr (h.trans z)
        simp [head] at eq
      have selected : ExecWithin w (p (Fin.cons false tail)) x y t := cons.symm ▸ go
      exact (ExecWithin.branch_neg test
        (ih (src ∘ Fin.succ) (fun m => p (Fin.cons false m)) tail rest selected)).mono (by omega)

end Cslib.WordRAM
