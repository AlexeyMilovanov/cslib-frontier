/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshRawAdmission
public import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native comparison for a refresh region's two square sums

The fixed program takes the old and proposed square scores together with four public
coefficients. It accepts equality at the original rational threshold.

## Main definitions

* `code` compares the scaled scores and places the answer in `verdict`.

## Main results

* `exec` proves the comparison correct in at most eight steps and preserves memory.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeEnergy

open WordRAM RotationMap

private abbrev old : Fin 9 := 0
private abbrev proposed : Fin 9 := 1
private abbrev mass : Fin 9 := 2
private abbrev negative : Fin 9 := 3
private abbrev positive : Fin 9 := 4
private abbrev allowance : Fin 9 := 5
private abbrev lhs : Fin 9 := 6
private abbrev rhs : Fin 9 := 7
/-- Result bit of the cross-multiplied comparison. -/
abbrev verdict : Fin 9 := 8

/-- A fixed comparison after the two square sums have been accumulated. -/
def code : Code .exact 9 := ram_exact[
  lhs ← mass * proposed; rhs ← negative * old; lhs ← lhs + rhs;
  rhs ← positive * old; rhs ← rhs + allowance;
  if rhs < lhs then [verdict ← #0] else [verdict ← #1]]

theorem exec {D : Type} [Fintype D] {n degree w : ℕ} (hn : 0 < n) (hd : 0 < degree)
    (rate : ℚ) (C : ℕ) (src : RefreshTie (Fin n) → ℕ) (dst : Fin n × D → ℕ) (x : Data 9)
    (o : x.regs 0 = squareScore src) (p : x.regs 1 = squareScore dst)
    (m : x.regs 2 = degree * rate.den) (neg : x.regs 3 = n * (-rate.num).toNat)
    (pos : x.regs 4 = n * rate.num.toNat) (c : x.regs 5 = n * rate.den * C)
    (one : Fits w 1)
    (left : Fits w (degree * rate.den * squareScore dst + n * (-rate.num).toNat * squareScore src))
    (right : Fits w (n * rate.num.toNat * squareScore src + n * rate.den * C)) :
    ∃ y, ExecWithin w code x y 8 ∧ y.mem = x.mem ∧
      y.regs verdict = (admitsRefresh degree rate C src dst).toNat := by
  let l := degree * rate.den * squareScore dst + n * (-rate.num).toNat * squareScore src
  let r := n * rate.num.toNat * squareScore src + n * rate.den * C
  have lm := left.of_le (Nat.le_add_right ..)
  have ln := left.of_le (Nat.le_add_left ..)
  have rp := right.of_le (Nat.le_add_right ..)
  have value : admitsRefresh degree rate C src dst = decide (l ≤ r) :=
    (refreshEnergyCheck_eq hn hd rate C src dst).symm
  rw [value]
  wram_exec [code, o, p, m, neg, pos, c, lm, ln, rp, left, right, one, l, r]
  · exact ⟨rfl, by simp [show ¬l ≤ r from Nat.not_le_of_gt hc]⟩
  · exact ⟨rfl, by simp [show l ≤ r from Nat.le_of_not_gt hc]⟩

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeEnergy
