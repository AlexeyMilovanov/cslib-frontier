/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutExpression

/-!
# Output-bounded layout expressions

Specializing to the zero pattern of the public arguments removes dead products and shifts.
Each remaining intermediate fits whenever the final word fits.
`vanishes_iff` verifies the zero test. The compiler can use `specialize_spec` to replace
a bound on every intermediate by the output bound for the specialized expression.
-/

@[expose] public section

namespace Cslib.WordRAM.LayoutExpression.Expr

variable {n : ℕ}

/-- Predict a zero result using only input zero tests. -/
def vanishes (mask : Fin n → Bool) : Expr n → Bool
  | .lit v => v == 0
  | .arg i => mask i
  | .app .add l r => vanishes mask l && vanishes mask r
  | .app .mul l r => vanishes mask l || vanishes mask r
  | .app .shift l _ => vanishes mask l

theorem vanishes_iff {mask : Fin n → Bool} {env : Fin n → ℕ}
    (matchesInput : ∀ i, mask i = true ↔ env i = 0) (e : Expr n) :
    e.vanishes mask = true ↔ e.eval env = 0 := by
  induction e with
  | lit v => simp [vanishes, eval]
  | arg i => exact matchesInput i
  | app g l r il ir =>
    cases g <;> simp [vanishes, eval, Gate.op, il, ir, Nat.shiftLeft_eq, Nat.add_eq_zero_iff]

/-- Erase dead operations before choosing the register code for this input pattern. -/
def specialize (mask : Fin n → Bool) : Expr n → Expr n
  | .lit v => .lit v
  | .arg i => .arg i
  | .app g l r =>
    if (app g l r).vanishes mask then .lit 0 else .app g (specialize mask l) (specialize mask r)

private theorem children_le (g : Gate) (a b : ℕ) (pos : g.op.eval a b ≠ 0) :
    a ≤ g.op.eval a b ∧ b ≤ g.op.eval a b := by
  cases g with
  | add => exact ⟨Nat.le_add_right .., Nat.le_add_left ..⟩
  | mul =>
    change a * b ≠ 0 at pos
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp pos
    exact ⟨Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb),
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha)⟩
  | shift =>
    change a <<< b ≠ 0 at pos
    change a ≤ a <<< b ∧ b ≤ a <<< b
    rw [Nat.shiftLeft_eq] at *
    have ha := (mul_ne_zero_iff.mp pos).1
    exact ⟨Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _),
      Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha))⟩

/-- The specialized expression computes the same result and its peak is that result. -/
theorem specialize_spec {mask : Fin n → Bool} {env : Fin n → ℕ}
    (matchesInput : ∀ i, mask i = true ↔ env i = 0) (e : Expr n) :
    (e.specialize mask).eval env = e.eval env ∧ (e.specialize mask).peak env = e.eval env := by
  induction e with
  | lit _ | arg _ => exact ⟨rfl, rfl⟩
  | app g l r il ir =>
    by_cases dead : (app g l r).vanishes mask = true
    · have zero := (vanishes_iff matchesInput _).mp dead
      simp only [specialize, ite_eq_left dead, eval, peak] at *
      exact ⟨zero.symm, zero.symm⟩
    · have live := mt (vanishes_iff matchesInput _).mpr dead
      have le := children_le g (l.eval env) (r.eval env) live
      simp only [specialize, ite_eq_right dead, peak, eval, il.1, ir.1, il.2, ir.2]
      exact ⟨trivial, max_eq_right (max_le le.1 le.2)⟩

end Cslib.WordRAM.LayoutExpression.Expr
