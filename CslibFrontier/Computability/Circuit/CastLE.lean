/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Program
public import CslibFrontier.Computability.Circuit.WireNumber

/-!
# Widening wires (`Wire.castLE`) and building programs from line families (`Program.ofLines`)

Provides `Wire.castLE` to widen a wire from `a` gates to `b` gates (`a ≤ b`) along with
`Wire.toNat_castLE`, and `Program.ofLines` to build a `Program` of `g` gates directly from a
family `k : Fin g ↦ Line σ n k.val`.
-/

public section

namespace Cslib.Circuits

/-- Widen a wire from `a` gates to `b` gates (`a ≤ b`). -/
abbrev Wire.castLE {n a b : ℕ} (h : a ≤ b) : Wire n a → Wire n b
  | .input i => .input i
  | .gate j => .gate (j.castLE h)

/-- Applying `Wire.Renaming.castSucc` after `Wire.castLE h` equals `Wire.castLE` to `b + 1`. -/
theorem Wire.castLE_comp_castSucc {n a b : ℕ} (h : a ≤ b) (w : Wire n a) :
    Wire.Renaming.castSucc (Wire.castLE h w) = Wire.castLE (Nat.le_succ_of_le h) w := by
  cases w <;> rfl

/-- Widening a wire along `g ≤ g` is the identity. -/
@[simp] theorem Wire.castLE_self {n g : ℕ} (h : g ≤ g) (w : Wire n g) :
    Wire.castLE h w = w := by
  cases w <;> rfl

/-- Widening a wire is transitive in the gate-count bound. -/
@[simp] theorem Wire.castLE_trans {n a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) (w : Wire n a) :
    Wire.castLE h₂ (Wire.castLE h₁ w) = Wire.castLE (h₁.trans h₂) w := by
  cases w <;> rfl

/-- Post-composing `Wire.castLE` with `Wire.castSucc` equals `Wire.castLE` at `b + 1`. -/
@[simp] theorem Wire.castSucc_castLE {n a b : ℕ} (h : a ≤ b) (w : Wire n a) :
    (Wire.castLE h w).castSucc = Wire.castLE (Nat.le_succ_of_le h) w := by
  cases w <;> rfl

/-- Pre-composing `Wire.castLE` with `Wire.castSucc` drops the extra gate bound. -/
@[simp] theorem Wire.castLE_castSucc {n a b : ℕ} (h : a + 1 ≤ b) (w : Wire n a) :
    Wire.castLE h w.castSucc = Wire.castLE (Nat.le_of_succ_le h) w := by
  cases w <;> rfl

/-- Widening a wire with `Wire.castLE` preserves its wire number `toNat`. -/
@[simp] theorem Wire.toNat_castLE {n a b : ℕ} (h : a ≤ b) (w : Wire n a) :
    (Wire.castLE h w).toNat = w.toNat := by
  cases w <;> rfl

/-- `Wire.Renaming.castSucc` is the `g ≤ g + 1` special case of `Wire.castLE`. -/
private theorem Wire.castSucc_eq_castLE {n g : ℕ} (w : Wire n g) :
    Wire.Renaming.castSucc w = Wire.castLE (Nat.le_succ g) w := by
  cases w <;> rfl

/-- Construct a `Program` of `g` gates directly from a family of lines indexed by `k : Fin g`. -/
def Program.ofLines {σ : Signature} {n : ℕ} :
    {g : ℕ} → ((k : Fin g) → Line σ n k.val) → Program σ n g
  | 0, _ => .empty
  | _ + 1, f => (Program.ofLines fun k => f k.castSucc).gate (f (Fin.last _))

/-- The `k`-th widened line of `Program.ofLines f` is `f k` widened via `Wire.castLE`. -/
theorem Program.lines_ofLines {σ : Signature} {n g : ℕ}
    (f : (k : Fin g) → Line σ n k.val) (k : Fin g) :
    (Program.ofLines f).lines k = (f k).mapWires (Wire.castLE k.isLt.le) := by
  induction g with
  | zero => exact k.elim0
  | succ g ih =>
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Program.ofLines, Program.lines_gate_last]
      exact Line.ext rfl (funext fun _ => Wire.castSucc_eq_castLE _)
    · rw [Program.ofLines, Program.lines_gate_castSucc, ih (fun j => f j.castSucc) k]
      exact Line.ext rfl (funext fun _ => Wire.castLE_comp_castSucc k.isLt.le _)

end Cslib.Circuits
