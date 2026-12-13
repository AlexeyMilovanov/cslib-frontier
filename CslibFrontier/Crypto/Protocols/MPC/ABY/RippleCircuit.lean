/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Simulation
public import CslibFrontier.Computability.Circuit.Boolean.NonlinearCost.Basic
public import CslibFrontier.Computability.Circuit.Topology
public import CslibFrontier.Crypto.Protocols.MPC.ABY.Basic
import CslibFrontier.Computability.Circuit.CompositionLines
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Tactic.FinIndex

/-!
# Explicit Kolesnikov–Schneider `k`-Bit Ripple-Carry Adder and `Y2A` Circuits

Constructs explicit straight-line Boolean circuits over `Cslib.Circuits.fullSignature 2 Bool`
(`fullInterpretation`) for the ABY garbled-circuit share conversions of Demmler, Schneider, and
Zohner [DemmlerSchneiderZohner2015] (NDSS 2015, Sections IV-C, IV-D, IV-F, pp. 7–8; addresses
#13261), reusing `Cslib.Circuits.Program.append`, `Cslib.Circuits.Circuit.comp`,
`Cslib.Circuits.Program.cost`, and `Cslib.Circuits.Boolean.nonlinearCost`:

1. **Ripple-carry adder (`rippleAddCircuit k`)**: `5 * k + 1` gates (`size_rippleAddCircuit`),
   built from an initial `false` carry gate plus `k` uniform 5-gate Kolesnikov–Schneider
   full-adder stages appended via `Program.append`. Evaluates to `ABY.rippleAdd a b` on
   `Fin.append a b` (`eval_rippleAddCircuit`), computes addition in `ZMod (2 ^ k)` under
   `Cslib.BitString.equivZModPow2` (`equivZModPow2_eval_rippleAddCircuit`), has exact nonlinear
   (non-affine) gate cost `k` (`nonlinearCost_rippleAddCircuit`), and has pairwise distinct,
   terminal output wires for non-decoding Yao privacy (`injective_outputs_rippleAddCircuit`,
   `terminal_outputs_rippleAddCircuit`).
2. **Garbled `Y2A` decode-and-add circuit (`y2aAdderCircuit k`)**: `Circuit.comp` of
   `rippleAddCircuit k` after a `k`-gate XOR decoding layer recovering `p₀ + c₁` from `P₀`'s
   permutation bits `p₀` and `P₁`'s active colour bits `c₁` and forwarding `P₀`'s mask bits `r`
   (`6 * k + 1` gates total via `size_y2aAdderCircuit`, exact nonlinear gate cost `k` via
   `nonlinearCost_y2aAdderCircuit`, functional correctness `eval_y2aAdderCircuit`).

## Scope

* Pure deterministic Boolean circuit construction over `Cslib.Circuits.fullSignature 2 Bool`
  (`fullInterpretation`), matching the `Circuit` signature used by `Cslib.Crypto.Garbling` and
  `Cslib.Crypto.Protocols.MPC.Yao`. Both `rippleAddCircuit` and `y2aAdderCircuit` are opaque
  public definitions backed by explicit `size_*`, `eval_*`, `nonlinearCost_*`, and (for
  `rippleAddCircuit`) output-wire invariant lemmas.
* **Exact nonlinear gate cost (`Boolean.nonlinearCost`)**: `nonlinearCost_rippleAddCircuit` and
  `nonlinearCost_y2aAdderCircuit` measure `Program.cost (Boolean.nonlinearCost
  (fullInterpretation (k := 2)))`, certifying that exactly `k` gates in each circuit are non-affine
  (binary AND) and every remaining gate is affine over `𝔽₂` (binary XOR or constant `false`).
* **Uniform stages vs. `k - 1` modular-adder AND count**: `rippleAddCircuit k` uses `k` uniform
  5-gate stages fed from an initial `false` carry gate and omits the MSB carry-out wire from
  `outputs`, while still computing the full 5-gate MSB stage (including its unused carry-out AND
  gate). This yields nonlinear cost `k` for all `k : ℕ` (including `k = 0`), rather than `k - 1`
  for `k ≥ 1`, which in `k`-bit addition modulo `2 ^ k` comes from omitting the unused carry-out
  computation in the final MSB stage `k - 1` (computing `sum_{k-1} = a_{k-1} ⊕ b_{k-1} ⊕ c_{k-1}`
  with 2 XOR gates and `0` AND gates). Separately, replacing stage `0` with an LSB half-adder
  (`sum₀ = a₀ ⊕ b₀`, `carry₁ = a₀ ∧ b₀`) still uses `1` binary AND gate and saves only the initial
  `false` constant gate and 3 XOR gates. Compare [KolesnikovSchneider2008] §4 ("Integer Adder and
  Multiplier", pp. 10–11, Fig. 3), which chains `n` Free-XOR full-adder blocks from `c₀ = 0` using
  one non-XOR gate per carry-out.
* **Sign convention & XOR decoding vs. [DemmlerSchneiderZohner2015] §IV-F**: `y2aAdderCircuit k`
  computes `rippleAdd (p₀ + c₁) r` (matching the additive-share sign convention `(-r, x + r)` of
  `CslibFrontier.Crypto.Protocols.MPC.ABY.GarbledAdder`'s `y2aIdealAdderFunctionality`, where
  `(-r) + (x + r) = x` in `ZMod (2 ^ k)`) and includes `k` explicit XOR decoding gates on `(p₀, c₁)`
  so the circuit accepts plain Boolean inputs in `MPC.Yao` rather than reusing `YShare` wire keys
  directly.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.rippleAddCircuit`: explicit `k`-bit ripple-carry adder circuit
  (`5 * k + 1` gates, nonlinear cost `k`).
* `Cslib.Crypto.Protocols.MPC.ABY.y2aAdderCircuit`: explicit `k`-bit decode-and-add circuit for
  garbled `Y2A` (`6 * k + 1` gates, nonlinear cost `k`).

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.size_rippleAddCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.eval_rippleAddCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.equivZModPow2_eval_rippleAddCircuit`: size and functional
  correctness of `rippleAddCircuit`.
* `Cslib.Crypto.Protocols.MPC.ABY.injective_outputs_rippleAddCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.terminal_outputs_rippleAddCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.nonlinearCost_rippleAddCircuit`: output-wire invariants and exact
  nonlinear (non-affine) gate cost of `rippleAddCircuit`.
* `Cslib.Crypto.Protocols.MPC.ABY.size_y2aAdderCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.eval_y2aAdderCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.nonlinearCost_y2aAdderCircuit`: size, correctness, and exact
  nonlinear gate cost of `y2aAdderCircuit`.

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections IV-C, IV-D,
  and IV-F (pp. 7–8).
* [V. Kolesnikov and T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008], ICALP 2008, Section 4 ("Integer Adder and Multiplier",
  pp. 10–11, Fig. 3 of the author's copy; LNCS 5126, pp. 486–498).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.Circuits

private theorem nonlinearCost_con_false :
    Boolean.nonlinearCost (fullInterpretation (k := 2)) (.con false) = 0 :=
  (Boolean.nonlinearCost_eq_zero_iff _ _).mpr (BitString.isAffine_const rfl)

private theorem nonlinearCost_xor :
    Boolean.nonlinearCost (fullInterpretation (k := 2)) (.fn fun v => xor (v 0) (v 1)) = 0 :=
  (Boolean.nonlinearCost_eq_zero_iff _ _).mpr (BitString.isAffine_of_fin2_xor rfl)

private theorem nonlinearCost_and :
    Boolean.nonlinearCost (fullInterpretation (k := 2)) (.fn fun v => v 0 && v 1) = 1 := by
  simp only [Boolean.nonlinearCost, ite_eq_right_iff]
  intro h
  exact absurd (h ![true, false] ![false, true] ![false, false]) (by decide)

private def fullAdderStageProg : Program (fullSignature 2 Bool) 3 5 :=
  let xorOp : (fullSignature 2 Bool).Op := .fn fun v => xor (v 0) (v 1)
  let andOp : (fullSignature 2 Bool).Op := .fn fun v => v 0 && v 1
  ((((Program.empty.gate ⟨xorOp, ![.input 0, .input 2]⟩).gate
      ⟨xorOp, ![.input 1, .input 2]⟩).gate
      ⟨xorOp, ![.gate 0, .input 1]⟩).gate
      ⟨andOp, ![.gate 0, .gate 1]⟩).gate
      ⟨xorOp, ![.input 2, .gate 3]⟩

private theorem trace_fullAdderStageProg_sum (x : Fin 3 → Bool) :
    fullAdderStageProg.trace (fullInterpretation (k := 2)) x (.gate 2) =
      fullAdderSum (x 0) (x 1) (x 2) := by
  have h : ∀ a b c : Bool,
      fullAdderStageProg.trace (fullInterpretation (k := 2)) ![a, b, c] (.gate 2) =
        fullAdderSum a b c := by decide
  have hx : x = ![x 0, x 1, x 2] := funext fun i => by fin_cases i <;> rfl
  conv_lhs => rw [hx]
  exact h (x 0) (x 1) (x 2)

private theorem trace_fullAdderStageProg_carry (x : Fin 3 → Bool) :
    fullAdderStageProg.trace (fullInterpretation (k := 2)) x (.gate 4) =
      fullAdderCarry (x 0) (x 1) (x 2) := by
  have h : ∀ a b c : Bool,
      fullAdderStageProg.trace (fullInterpretation (k := 2)) ![a, b, c] (.gate 4) =
        fullAdderCarry a b c := by decide
  have hx : x = ![x 0, x 1, x 2] := funext fun i => by fin_cases i <;> rfl
  conv_lhs => rw [hx]
  exact h (x 0) (x 1) (x 2)

private theorem fullAdderStageProg_lines_ne_sum (g : Fin 5)
    (s : Fin ((fullSignature 2 Bool).Arity (fullAdderStageProg.lines g).op)) :
    (fullAdderStageProg.lines g).wires s ≠ .gate 2 := by
  fin_cases g <;> fin_cases s <;> decide

private theorem nonlinearCost_fullAdderStageProg :
    fullAdderStageProg.cost (Boolean.nonlinearCost (fullInterpretation (k := 2))) = 1 := by
  simp only [fullAdderStageProg, Program.cost_gate, Program.cost_empty, nonlinearCost_xor,
    nonlinearCost_and]

private def rippleStagesProg (k : ℕ) :
    (m : ℕ) → m ≤ k → Program (fullSignature 2 Bool) (k + k) (5 * m + 1) :=
  Nat.rec (motive := fun m => m ≤ k → Program (fullSignature 2 Bool) (k + k) (5 * m + 1))
    (fun _ => Program.empty.gate ⟨.con false, Fin.elim0⟩)
    (fun m ih hm =>
      (ih (Nat.le_of_succ_le hm)).append
        ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩),
          .gate (Fin.last (5 * m))]
        fullAdderStageProg)

private theorem rippleStagesProg_succ (k m : ℕ) (hm : m + 1 ≤ k) :
    rippleStagesProg k (m + 1) hm =
      (rippleStagesProg k m (Nat.le_of_succ_le hm)).append
        ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩),
          .gate (Fin.last (5 * m))]
        fullAdderStageProg := rfl

/-- Explicit `k`-bit Kolesnikov–Schneider ripple-carry adder circuit over `fullSignature 2 Bool`:
takes `Fin.append a b` (`a, b : BitString k`), uses `5 * k + 1` gates (exact nonlinear cost `k`),
and outputs the `k` sum bits on dedicated terminal gates `5 * j + 3`. -/
def rippleAddCircuit (k : ℕ) : Circuit (fullSignature 2 Bool) (k + k) k where
  size := 5 * k + 1
  program := rippleStagesProg k k le_rfl
  outputs j := .gate ⟨5 * j.val + 3, by omega⟩

/-- `rippleAddCircuit k` has `5 * k + 1` gates (`1` initial `false` carry gate plus `k` 5-gate
full-adder stages). -/
theorem size_rippleAddCircuit (k : ℕ) : (rippleAddCircuit k).size = 5 * k + 1 := by rfl

private theorem trace_rippleStagesProg_carry {k : ℕ} (a b : BitString k) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (rippleStagesProg k m hm).trace (fullInterpretation (k := 2)) (Fin.append a b)
          (.gate (Fin.last (5 * m))) =
        rippleCarry a b m
  | 0, _ => rfl
  | m + 1, hm => by
    have hlast : (Wire.gate (Fin.last (5 * (m + 1))) : Wire (k + k) (5 * (m + 1) + 1)) =
        Program.appendedWire (g₂ := 5)
          ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩),
            .gate (Fin.last (5 * m))]
          (.gate 4) := rfl
    rw [rippleStagesProg_succ, hlast, Program.trace_append_appendedWire,
      trace_fullAdderStageProg_carry]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Program.trace_input, Fin.append_left, Fin.append_right,
      trace_rippleStagesProg_carry a b m (Nat.le_of_succ_le hm), rippleCarry,
      dite_eq_left (Nat.lt_of_succ_le hm)]

private theorem trace_rippleStagesProg_sum {k : ℕ} (a b : BitString k) :
    ∀ (m : ℕ) (hm : m ≤ k) (j : Fin k) (hj : j.val < m),
      (rippleStagesProg k m hm).trace (fullInterpretation (k := 2)) (Fin.append a b)
          (.gate ⟨5 * j.val + 3, by omega⟩) =
        rippleAdd a b j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, hm, j, hj => by
    by_cases hjm : j.val = m
    · have hsum : (Wire.gate ⟨5 * j.val + 3, by omega⟩ : Wire (k + k) (5 * (m + 1) + 1)) =
          Program.appendedWire (g₂ := 5)
            ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩),
              .gate (Fin.last (5 * m))]
            (.gate 2) := by
        congr 1
        ext
        simp only [Fin.val_natAdd, Fin.val_two]
        omega
      rw [rippleStagesProg_succ, hsum, Program.trace_append_appendedWire,
        trace_fullAdderStageProg_sum]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Program.trace_input, Fin.append_left, Fin.append_right,
        trace_rippleStagesProg_carry a b m (Nat.le_of_succ_le hm), ← hjm, Fin.eta, rippleAdd]
    · have hlt : j.val < m := by omega
      have hcast : (Wire.gate ⟨5 * j.val + 3, by omega⟩ : Wire (k + k) (5 * (m + 1) + 1)) =
          (Wire.gate ⟨5 * j.val + 3, by omega⟩ : Wire (k + k) (5 * m + 1)).castAdd 5 := rfl
      rw [rippleStagesProg_succ, hcast, Program.trace_append_castAdd]
      exact trace_rippleStagesProg_sum a b m (Nat.le_of_succ_le hm) j hlt

/-- Functional correctness of `rippleAddCircuit k`: evaluating it on `Fin.append a b` computes
`ABY.rippleAdd a b`. -/
theorem eval_rippleAddCircuit {k : ℕ} (a b : BitString k) :
    (rippleAddCircuit k).eval (fullInterpretation (k := 2)) (Fin.append a b) = rippleAdd a b := by
  funext j
  exact trace_rippleStagesProg_sum a b k le_rfl j j.isLt

/-- Modular arithmetic correctness of `rippleAddCircuit k` over `ZMod (2 ^ k)`. -/
theorem equivZModPow2_eval_rippleAddCircuit {k : ℕ} (a b : ZMod (2 ^ k)) :
    BitString.equivZModPow2 k
        ((rippleAddCircuit k).eval (fullInterpretation (k := 2))
          (Fin.append ((BitString.equivZModPow2 k).symm a)
            ((BitString.equivZModPow2 k).symm b))) =
      a + b := by
  rw [eval_rippleAddCircuit, equivZModPow2_rippleAdd, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The `k` output wires of `rippleAddCircuit k` are pairwise distinct. -/
theorem injective_outputs_rippleAddCircuit (k : ℕ) :
    Function.Injective (rippleAddCircuit k).outputs := by
  intro i j hij
  simp only [rippleAddCircuit, Wire.gate.injEq, Fin.mk.injEq] at hij
  exact Fin.ext (by omega)

private theorem lines_wires_ne_sum_rippleStagesProg {k : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ k) (j : Fin k) (hj : j.val < m) (g : Fin (5 * m + 1))
      (s : Fin ((fullSignature 2 Bool).Arity ((rippleStagesProg k m hm).lines g).op)),
      ((rippleStagesProg k m hm).lines g).wires s ≠ .gate ⟨5 * j.val + 3, by omega⟩
  | 0, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | m + 1, hm, j, hj, g, s => by
    revert s
    refine Fin.addCases (m := 5 * m + 1) (n := 5) (fun g₁ => ?_) (fun g₂ => ?_) g
    · rw [rippleStagesProg_succ, Program.lines_append_castAdd]
      intro s h
      simp only [Line.mapWires] at s h
      dsimp only [Function.comp_apply] at h
      cases hw : ((rippleStagesProg k m (Nat.le_of_succ_le hm)).lines g₁).wires s with
      | input _ =>
        rw [hw] at h
        cases h
      | gate w =>
        rw [hw] at h
        change Wire.gate (Fin.castAdd 5 w) = _ at h
        simp only [Wire.gate.injEq, Fin.ext_iff, Fin.val_castAdd] at h
        have hlt : j.val < m := by
          have := w.isLt
          omega
        refine lines_wires_ne_sum_rippleStagesProg m (Nat.le_of_succ_le hm) j hlt g₁ s ?_
        rw [hw]
        exact congrArg Wire.gate (Fin.ext h)
    · rw [rippleStagesProg_succ, Program.lines_append_natAdd]
      intro s h
      simp only [Line.mapWires] at s h
      dsimp only [Function.comp_apply] at h
      cases hw : (fullAdderStageProg.lines g₂).wires s with
      | input idx =>
        rw [hw] at h
        simp only [Program.appendedWire_input] at h
        fin_cases idx
        · cases h
        · cases h
        · change Wire.gate (Fin.castAdd 5 (Fin.last (5 * m))) = _ at h
          have hfin := Wire.gate.inj h
          fin_index
      | gate w =>
        rw [hw] at h
        simp only [Program.appendedWire_gate, Wire.gate.injEq, Fin.ext_iff, Fin.val_natAdd] at h
        have hw2 : w = 2 := Fin.ext (by omega)
        exact fullAdderStageProg_lines_ne_sum g₂ s (hw.trans (congrArg Wire.gate hw2))

/-- Every output wire of `rippleAddCircuit k` is terminal (never read as an input to any gate). -/
theorem terminal_outputs_rippleAddCircuit (k : ℕ) (g : Fin (rippleAddCircuit k).size)
    (s : Fin ((rippleAddCircuit k).topology.arity g)) (o : Fin k) :
    (rippleAddCircuit k).topology.wires g s ≠ (rippleAddCircuit k).outputs o :=
  lines_wires_ne_sum_rippleStagesProg k le_rfl o o.isLt g s

private theorem nonlinearCost_rippleStagesProg (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (rippleStagesProg k m hm).cost (Boolean.nonlinearCost (fullInterpretation (k := 2))) = m
  | 0, _ => by
    change (Program.empty (σ := fullSignature 2 Bool) (inputCount := k + k) |>.gate
        ⟨.con false, Fin.elim0⟩).cost
      (Boolean.nonlinearCost (fullInterpretation (k := 2))) = 0
    rw [Program.cost_gate, Program.cost_empty, nonlinearCost_con_false]
  | m + 1, hm => by
    rw [rippleStagesProg_succ, Program.cost_append,
      nonlinearCost_rippleStagesProg k m (Nat.le_of_succ_le hm), nonlinearCost_fullAdderStageProg]

/-- `rippleAddCircuit k` has exact nonlinear (non-affine) gate cost `k`: `k` binary AND gates and
`4 * k + 1` affine gates (binary XOR and constant `false`). -/
theorem nonlinearCost_rippleAddCircuit (k : ℕ) :
    (rippleAddCircuit k).program.cost (Boolean.nonlinearCost (fullInterpretation (k := 2))) = k :=
  nonlinearCost_rippleStagesProg k k le_rfl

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
      nonlinearCost_y2aDecodeProg k m (Nat.le_of_succ_le hm), nonlinearCost_xor]

/-- Functional correctness of `y2aAdderCircuit k`: on `P₀`'s `(p₀, r)` and `P₁`'s colour bits `c₁`,
it outputs `ABY.rippleAdd (p₀ + c₁) r`. -/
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
    nonlinearCost_y2aAdderCircuit 0, by decide, size_rippleAddCircuit 4,
    nonlinearCost_rippleAddCircuit 4, by decide, size_y2aAdderCircuit 4,
    nonlinearCost_y2aAdderCircuit 4, by decide⟩

end Cslib.Crypto.Protocols.MPC.ABY
