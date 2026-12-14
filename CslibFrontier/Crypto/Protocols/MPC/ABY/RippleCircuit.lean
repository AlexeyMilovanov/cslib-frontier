/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Simulation
public import CslibFrontier.Computability.Circuit.Boolean.NonlinearCost.Basic
public import CslibFrontier.Computability.Circuit.Boolean.RippleCarry
public import CslibFrontier.Crypto.Protocols.MPC.ABY.Basic
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Tactic.FinIndex

/-!
# ABY decode-and-add circuit

The garbled `Y2A` circuit decodes the first summand by XORing the permutation and active
colour bits, then uses the shared Kolesnikov–Schneider ripple-carry adder
[KolesnikovSchneider2008]. The result has `6 * k + 1` gates, of which exactly `k` are nonlinear.

It outputs `rippleAdd (p₀ + c₁) r` for the additive-share sign convention `(-r, x + r)`
used in ABY [DemmlerSchneiderZohner2015, §IV-F].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

private def y2aDecodeProg (k : ℕ) :
    (m : ℕ) → m ≤ k → Program (fullSignature 2 Bool) ((k + k) + k) m :=
  Nat.rec (motive := fun m => m ≤ k → Program (fullSignature 2 Bool) ((k + k) + k) m)
    (fun _ => Program.empty)
    (fun m ih hm =>
      (ih (Nat.le_of_succ_le hm)).gate
        ⟨.fn fun v => xor (v 0) (v 1),
          ![.input (Fin.castAdd k (Fin.castAdd k ⟨m, hm⟩)),
            .input (Fin.natAdd (k + k) ⟨m, hm⟩)]⟩)

private theorem y2aDecodeProg_succ (k m : ℕ) (hm : m + 1 ≤ k) :
    y2aDecodeProg k (m + 1) hm =
      (y2aDecodeProg k m (Nat.le_of_succ_le hm)).gate
        ⟨.fn fun v => xor (v 0) (v 1),
          ![.input (Fin.castAdd k (Fin.castAdd k ⟨m, hm⟩)),
            .input (Fin.natAdd (k + k) ⟨m, hm⟩)]⟩ := rfl

private def y2aDecodeCircuit (k : ℕ) : Circuit (fullSignature 2 Bool) ((k + k) + k) (k + k) where
  size := k
  program := y2aDecodeProg k k le_rfl
  outputs := Fin.append (fun j => .gate j) (fun j => .input (Fin.castAdd k (Fin.natAdd k j)))

/-- Explicit `k`-bit decode-and-add circuit for garbled `Y2A` over `fullSignature 2 Bool`, formed
as `(rippleAddCircuit k).comp (y2aDecodeCircuit k)` via `Circuit.comp`: takes
`Fin.append (Fin.append p₀ r) c₁` where `P₀` supplies `(p₀, r)` and `P₁` supplies active colour
bits `c₁`, decodes `x = p₀ + c₁` in `k` XOR gates, and runs `rippleAddCircuit k` on `(x, r)`
(`6 * k + 1` gates total, exact nonlinear cost `k`). -/
def y2aAdderCircuit (k : ℕ) : Circuit (fullSignature 2 Bool) ((k + k) + k) k :=
  (rippleAddCircuit k).comp (y2aDecodeCircuit k)

/-- `y2aAdderCircuit k` has `6 * k + 1` gates (`k` XOR decode gates followed by
`rippleAddCircuit k`). -/
theorem size_y2aAdderCircuit (k : ℕ) : (y2aAdderCircuit k).size = 6 * k + 1 := by
  rw [y2aAdderCircuit, Circuit.size_comp, size_rippleAddCircuit]
  change k + (5 * k + 1) = 6 * k + 1
  omega

private theorem trace_y2aDecodeProg {k : ℕ} (p₀ r c₁ : BitString k) :
    ∀ (m : ℕ) (hm : m ≤ k) (j : Fin m),
      (y2aDecodeProg k m hm).trace (fullInterpretation (k := 2))
          (Fin.append (Fin.append p₀ r) c₁) (.gate j) =
        p₀ ⟨j.val, j.isLt.trans_le hm⟩ + c₁ ⟨j.val, j.isLt.trans_le hm⟩
  | 0, _, j => j.elim0
  | m + 1, hm, j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [y2aDecodeProg_succ, Program.trace_gate_last]
      simp only [fullInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Program.trace_input, Fin.append_left, Fin.append_right]
      rfl
    · rw [y2aDecodeProg_succ, show Wire.gate j.castSucc = (Wire.gate j).castSucc from rfl,
        Program.trace_gate_castSucc]
      exact trace_y2aDecodeProg p₀ r c₁ m (Nat.le_of_succ_le hm) j

private theorem nonlinearCost_y2aDecodeProg (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (y2aDecodeProg k m hm).cost (Boolean.nonlinearCost (fullInterpretation (k := 2))) = 0
  | 0, _ => rfl
  | m + 1, hm => by
    rw [y2aDecodeProg_succ, Program.cost_gate,
      nonlinearCost_y2aDecodeProg k m (Nat.le_of_succ_le hm), nonlinearCost_fullBinaryXor]

/-- Functional correctness of `y2aAdderCircuit k`: on `P₀`'s `(p₀, r)` and `P₁`'s colour bits `c₁`,
it outputs `BitString.rippleAdd (p₀ + c₁) r`. -/
theorem eval_y2aAdderCircuit {k : ℕ} (p₀ r c₁ : BitString k) :
    (y2aAdderCircuit k).eval (fullInterpretation (k := 2)) (Fin.append (Fin.append p₀ r) c₁) =
      rippleAdd (p₀ + c₁) r := by
  rw [y2aAdderCircuit, Circuit.eval_comp]
  have hdec :
      (y2aDecodeCircuit k).eval (fullInterpretation (k := 2)) (Fin.append (Fin.append p₀ r) c₁) =
        Fin.append (p₀ + c₁) r := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [y2aDecodeCircuit, Circuit.eval, Function.comp_apply, Fin.append_left]
      exact trace_y2aDecodeProg p₀ r c₁ k le_rfl j
    · simp only [y2aDecodeCircuit, Circuit.eval, Function.comp_apply, Fin.append_right,
        Program.trace_input, Fin.append_left]
  rw [hdec, eval_rippleAddCircuit]

/-- `y2aAdderCircuit k` has exact nonlinear (non-affine) gate cost `k`: the `k` XOR decoding gates
are affine (`0` nonlinear cost) and `rippleAddCircuit k` contributes `k`. -/
theorem nonlinearCost_y2aAdderCircuit (k : ℕ) :
    (y2aAdderCircuit k).program.cost (Boolean.nonlinearCost (fullInterpretation (k := 2))) = k := by
  rw [y2aAdderCircuit, Circuit.cost_program_comp, nonlinearCost_rippleAddCircuit]
  exact (congrArg (· + k) (nonlinearCost_y2aDecodeProg k k le_rfl)).trans (zero_add k)

/-! ### Non-Vacuity & Boundary Witnesses (`k = 0`, `k = 1`, `k = 4`) -/

private example :
    (rippleAddCircuit 0).size = 1 ∧
    (rippleAddCircuit 0).program.cost (Boolean.nonlinearCost (fullInterpretation (k := 2))) = 0 ∧
    (y2aAdderCircuit 0).size = 1 ∧
    (y2aAdderCircuit 0).program.cost (Boolean.nonlinearCost (fullInterpretation (k := 2))) = 0 ∧
    (rippleAddCircuit 1).eval (fullInterpretation (k := 2)) (Fin.append ![true] ![true]) =
      ![false] ∧
    (rippleAddCircuit 4).size = 21 ∧
    (rippleAddCircuit 4).program.cost (Boolean.nonlinearCost (fullInterpretation (k := 2))) = 4 ∧
    (rippleAddCircuit 4).eval (fullInterpretation (k := 2))
        (Fin.append ((BitString.equivZModPow2 4).symm (11 : ZMod 16))
          ((BitString.equivZModPow2 4).symm (7 : ZMod 16))) =
      (BitString.equivZModPow2 4).symm (2 : ZMod 16) ∧
    (y2aAdderCircuit 4).size = 25 ∧
    (y2aAdderCircuit 4).program.cost (Boolean.nonlinearCost (fullInterpretation (k := 2))) = 4 ∧
    (y2aAdderCircuit 4).eval (fullInterpretation (k := 2))
        (Fin.append
          (Fin.append ![true, false, true, false]
            ((BitString.equivZModPow2 4).symm (7 : ZMod 16)))
          ![false, true, true, true]) =
      (BitString.equivZModPow2 4).symm (2 : ZMod 16) :=
  ⟨size_rippleAddCircuit 0, nonlinearCost_rippleAddCircuit 0, size_y2aAdderCircuit 0,
    nonlinearCost_y2aAdderCircuit 0, by
      rw [eval_rippleAddCircuit]
      decide,
    size_rippleAddCircuit 4, nonlinearCost_rippleAddCircuit 4,
    by
      rw [eval_rippleAddCircuit, rippleAdd_equivZModPow2_symm]
      decide,
    size_y2aAdderCircuit 4, nonlinearCost_y2aAdderCircuit 4,
    by
      rw [eval_y2aAdderCircuit]
      decide⟩

end Cslib.Crypto.Protocols.MPC.ABY
