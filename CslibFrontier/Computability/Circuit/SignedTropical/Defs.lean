/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Program
public import Cslib.Computability.Circuit.Signature
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin

/-!
# Signed-input extended scalar tropical circuits: definitions and complexity counts

Core definitions for **signed-input extended scalar tropical circuits** over
`(min, max, +, ·_{≥ 0}, ±x, ℝ)` in the `Cslib.Circuits` straight-line program framework:

* operations `Op`, signature `signature`, finite real semantics `interpretation`, and evaluation
  functions `evalWire` / `evalCircuit`;
* exact seven-parameter complexity measures `(s_+, s_max, W_max, s_min, W_min, q_min, q_max)` at
  operation, program, and circuit granularity, together with the `Prop`-valued comparison
  structures `StatsLe`, `StatsEq`, and `StatsSwapped`;
* structural predicates `AllOps`, `IsBiasFree`, `IsNoZeroScale`, `IsMonotoneSingleVar`,
  `Op.IsBinaryMin`, and `Op.IsBinaryMax`, along with binary fan-in bounds and gate-filter counts.

## Main definitions

* `Cslib.Circuits.SignedTropical.Op`, `Cslib.Circuits.SignedTropical.signature`,
  `Cslib.Circuits.SignedTropical.interpretation`, `Cslib.Circuits.SignedTropical.evalWire`,
  `Cslib.Circuits.SignedTropical.evalCircuit`
* `Cslib.Circuits.SignedTropical.circuitAddGates`, `Cslib.Circuits.SignedTropical.circuitMaxGates`,
  `Cslib.Circuits.SignedTropical.circuitMaxWires`, `Cslib.Circuits.SignedTropical.circuitMinGates`,
  `Cslib.Circuits.SignedTropical.circuitMinWires`,
  `Cslib.Circuits.SignedTropical.circuitMinFanInProd`,
  `Cslib.Circuits.SignedTropical.circuitMaxFanInProd`
* `Cslib.Circuits.SignedTropical.StatsLe`, `Cslib.Circuits.SignedTropical.StatsEq`,
  `Cslib.Circuits.SignedTropical.StatsSwapped`
* `Cslib.Circuits.SignedTropical.AllOps`, `Cslib.Circuits.SignedTropical.IsBiasFree`,
  `Cslib.Circuits.SignedTropical.IsNoZeroScale`,
  `Cslib.Circuits.SignedTropical.IsMonotoneSingleVar`

## Main results

* `Cslib.Circuits.SignedTropical.minFanInProd_le_two_pow`,
  `Cslib.Circuits.SignedTropical.maxFanInProd_le_two_pow`
* `Cslib.Circuits.SignedTropical.sum_addCount_eq_addGates`,
  `Cslib.Circuits.SignedTropical.sum_maxCount_eq_maxGates`,
  `Cslib.Circuits.SignedTropical.sum_minCount_eq_minGates`

## Implementation notes

* The seven-parameter comparison predicates (`StatsLe`, `StatsEq`, `StatsSwapped`) are
  `Prop`-valued structures with named fields rather than nested conjunctions so callers avoid
  positional projection chains.
* Per-operation, program-level, and circuit-level complexity counts carry `@[expose, simp]` so
  structural inductions normalize directly without repeating long `simp only` lists.
* `evalWire_castSucc` lifts `Program.trace_gate_castSucc` to `evalWire`, allowing circuit
  constructions to reuse `Wire.castSucc` directly.

## References

* [C. Hertrich and M. Stargalla, *Tropical Circuits with Scalar Multiplication
  Gates*][HertrichStargalla2026]
* [S. Jukna and H. Seiwert, *Sorting Can Exponentially Speed Up Pure Dynamic
  Programming*][JuknaSeiwert2020]
-/

public section

namespace Cslib.Circuits.SignedTropical

open Finset

/-! ### Operations, signature, and finite real semantics -/

/-- Operations of the signed-input extended scalar tropical circuit basis on `ℝ^N`. -/
inductive Op (N : ℕ) where
  /-- Arbitrary signed affine leaf `⟨coeffs, x⟩ + bias` (negative coordinates allowed). -/
  | affine (coeffs : Fin N → ℝ) (bias : ℝ)
  /-- Nonnegative scalar multiplication gate `coeff · g₁` (`0 ≤ coeff`). -/
  | scale (coeff : ℝ) (hcoeff : 0 ≤ coeff)
  /-- Binary addition gate `g₁ + g₂` (including self-addition `g₁ = g₂`). -/
  | add
  /-- Unbounded finite nonempty fan-in `max` gate of arity `fanInPred + 1 ≥ 1`. -/
  | max (fanInPred : ℕ)
  /-- Unbounded finite nonempty fan-in `min` gate of arity `fanInPred + 1 ≥ 1`. -/
  | min (fanInPred : ℕ)

/-- Signature of signed-input extended scalar tropical circuits on `ℝ^N`. -/
abbrev signature (N : ℕ) : Signature where
  Op := Op N
  Arity
    | .affine _ _ => 0
    | .scale _ _ => 1
    | .add => 2
    | .max r => r + 1
    | .min r => r + 1

section Semantics

variable {N g : ℕ}

/-- Finite real interpretation of `signature N` at input vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def interpretation (x : Fin N → ℝ) :
    Interpretation (signature N) ℝ
  | .affine a b, _ => (∑ i : Fin N, a i * x i) + b
  | .scale c _, args => c * args 0
  | .add, args => args 0 + args 1
  | .max _, args => Finset.univ.sup' Finset.univ_nonempty args
  | .min _, args => Finset.univ.inf' Finset.univ_nonempty args

/-- Evaluate a wire in a program at input vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def evalWire (P : Program (signature N) N g)
    (x : Fin N → ℝ) (w : Wire N g) : ℝ :=
  P.trace (interpretation x) x w

/-- Evaluate a single-output signed-input extended scalar tropical circuit at `x : Fin N → ℝ`. -/
@[expose] noncomputable def evalCircuit (C : Circuit (signature N) N 1)
    (x : Fin N → ℝ) : ℝ :=
  C.eval (interpretation x) x 0

theorem evalCircuit_eq_evalWire (C : Circuit (signature N) N 1) (x : Fin N → ℝ) :
    evalCircuit C x = evalWire C.program x (C.outputs 0) :=
  rfl

@[simp]
theorem evalWire_input (P : Program (signature N) N g) (x : Fin N → ℝ) (i : Fin N) :
    evalWire P x (.input i) = x i :=
  rfl

@[simp]
theorem evalWire_gate_castSucc (p : Program (signature N) N g)
    (line : Line (signature N) N g) (x : Fin N → ℝ) (j : Fin g) :
    evalWire (p.gate line) x (.gate j.castSucc) = evalWire p x (.gate j) := by
  simp only [evalWire, Program.trace, Wire.elim_gate, Program.eval_gate_castSucc]

@[simp]
theorem evalWire_castSucc (p : Program (signature N) N g)
    (line : Line (signature N) N g) (x : Fin N → ℝ) (w : Wire N g) :
    evalWire (p.gate line) x w.castSucc = evalWire p x w :=
  Program.trace_gate_castSucc p line (interpretation x) x w

theorem evalWire_gate_last (p : Program (signature N) N g)
    (line : Line (signature N) N g) (x : Fin N → ℝ) :
    evalWire (p.gate line) x (.gate (Fin.last g)) =
      interpretation x line.op (fun i => evalWire p x (line.wires i)) := by
  simp only [evalWire, Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval]
  rfl

/-- Negating a finite nonempty real supremum gives the infimum of the negated values. -/
protected theorem neg_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    -(s.sup' hs f) = s.inf' hs (fun i => -f i) := by
  apply le_antisymm
  · exact Finset.le_inf' hs _ fun i hi => neg_le_neg (Finset.le_sup' f hi)
  · rw [le_neg]
    exact Finset.sup'_le hs _ fun i hi => le_neg.mp (Finset.inf'_le (fun j => -f j) hi)

/-- Negating a finite nonempty real infimum gives the supremum of the negated values. -/
protected theorem neg_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    -(s.inf' hs f) = s.sup' hs (fun i => -f i) := by
  apply le_antisymm
  · rw [neg_le]
    exact Finset.le_inf' hs _ fun i hi => neg_le.mp (Finset.le_sup' (fun j => -f j) hi)
  · exact Finset.sup'_le hs _ fun i hi => neg_le_neg (Finset.inf'_le f hi)

end Semantics

/-! ### Exact complexity parameters and structural predicates -/

section Complexity

variable {N g o : ℕ}

/-- Per-operation contribution to `s_+`. -/
@[expose, simp] def Op.addCount : Op N → ℕ
  | .add => 1
  | _ => 0

/-- Per-operation contribution to `s_max`. -/
@[expose, simp] def Op.maxCount : Op N → ℕ
  | .max _ => 1
  | _ => 0

/-- Per-operation contribution to `W_max` (total `max`-gate fan-in). -/
@[expose, simp] def Op.maxWireCount : Op N → ℕ
  | .max r => r + 1
  | _ => 0

/-- Per-operation contribution to `s_min`. -/
@[expose, simp] def Op.minCount : Op N → ℕ
  | .min _ => 1
  | _ => 0

/-- Per-operation contribution to `W_min` (total `min`-gate fan-in). -/
@[expose, simp] def Op.minWireCount : Op N → ℕ
  | .min r => r + 1
  | _ => 0

/-- Per-operation factor in `q_min = ∏_{u ∈ G_min} fanin(u)`. -/
@[expose, simp] def Op.minFanInFactor : Op N → ℕ
  | .min r => r + 1
  | _ => 1

/-- Per-operation factor in `q_max = ∏_{u ∈ G_max} fanin(u)`. -/
@[expose, simp] def Op.maxFanInFactor : Op N → ℕ
  | .max r => r + 1
  | _ => 1

/-- Number of binary addition gates `s_+` in a program. -/
@[expose, simp] def addGates : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 0
  | _, .gate p l => addGates p + l.op.addCount

/-- Number of `max` gates `s_max` in a program. -/
@[expose, simp] def maxGates : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 0
  | _, .gate p l => maxGates p + l.op.maxCount

/-- Total fan-in `W_max` of `max` gates in a program. -/
@[expose, simp] def maxWires : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 0
  | _, .gate p l => maxWires p + l.op.maxWireCount

/-- Number of `min` gates `s_min` in a program. -/
@[expose, simp] def minGates : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 0
  | _, .gate p l => minGates p + l.op.minCount

/-- Total fan-in `W_min` of `min` gates in a program. -/
@[expose, simp] def minWires : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 0
  | _, .gate p l => minWires p + l.op.minWireCount

/-- Product of `min`-gate fan-ins `q_min` (empty product `= 1`). -/
@[expose, simp] def minFanInProd : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 1
  | _, .gate p l => minFanInProd p * l.op.minFanInFactor

/-- Product of `max`-gate fan-ins `q_max` (empty product `= 1`). -/
@[expose, simp] def maxFanInProd : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 1
  | _, .gate p l => maxFanInProd p * l.op.maxFanInFactor

theorem minFanInProd_pos (P : Program (signature N) N g) : 0 < minFanInProd P := by
  induction P with
  | empty => exact Nat.one_pos
  | gate p l ih =>
    refine Nat.mul_pos ih ?_
    cases l.op <;> simp

theorem maxFanInProd_pos (P : Program (signature N) N g) : 0 < maxFanInProd P := by
  induction P with
  | empty => exact Nat.one_pos
  | gate p l ih =>
    refine Nat.mul_pos ih ?_
    cases l.op <;> simp

/-- Binary addition gate count `s_+(C)`. -/
@[expose, simp] def circuitAddGates (C : Circuit (signature N) N o) : ℕ := addGates C.program

/-- `max`-gate count `s_max(C)`. -/
@[expose, simp] def circuitMaxGates (C : Circuit (signature N) N o) : ℕ := maxGates C.program

/-- Total `max`-gate fan-in `W_max(C)`. -/
@[expose, simp] def circuitMaxWires (C : Circuit (signature N) N o) : ℕ := maxWires C.program

/-- `min`-gate count `s_min(C)`. -/
@[expose, simp] def circuitMinGates (C : Circuit (signature N) N o) : ℕ := minGates C.program

/-- Total `min`-gate fan-in `W_min(C)`. -/
@[expose, simp] def circuitMinWires (C : Circuit (signature N) N o) : ℕ := minWires C.program

/-- Product of `min`-gate fan-ins `q_min(C)`. -/
@[expose, simp] def circuitMinFanInProd (C : Circuit (signature N) N o) : ℕ :=
  minFanInProd C.program

/-- Product of `max`-gate fan-ins `q_max(C)`. -/
@[expose, simp] def circuitMaxFanInProd (C : Circuit (signature N) N o) : ℕ :=
  maxFanInProd C.program

theorem circuitMinFanInProd_pos (C : Circuit (signature N) N o) :
    0 < circuitMinFanInProd C :=
  minFanInProd_pos C.program

theorem circuitMaxFanInProd_pos (C : Circuit (signature N) N o) :
    0 < circuitMaxFanInProd C :=
  maxFanInProd_pos C.program

/-- Componentwise `≤` comparison of all seven complexity parameters between two circuits
(possibly over different input dimensions). -/
structure StatsLe {N₁ N₂ o₁ o₂ : ℕ}
    (C₁ : Circuit (signature N₁) N₁ o₁) (C₂ : Circuit (signature N₂) N₂ o₂) : Prop where
  /-- Binary addition gate count does not increase. -/
  addGates_le : circuitAddGates C₁ ≤ circuitAddGates C₂
  /-- `max`-gate count does not increase. -/
  maxGates_le : circuitMaxGates C₁ ≤ circuitMaxGates C₂
  /-- Total `max`-gate fan-in does not increase. -/
  maxWires_le : circuitMaxWires C₁ ≤ circuitMaxWires C₂
  /-- `min`-gate count does not increase. -/
  minGates_le : circuitMinGates C₁ ≤ circuitMinGates C₂
  /-- Total `min`-gate fan-in does not increase. -/
  minWires_le : circuitMinWires C₁ ≤ circuitMinWires C₂
  /-- Product of `min`-gate fan-ins does not increase. -/
  minFanInProd_le : circuitMinFanInProd C₁ ≤ circuitMinFanInProd C₂
  /-- Product of `max`-gate fan-ins does not increase. -/
  maxFanInProd_le : circuitMaxFanInProd C₁ ≤ circuitMaxFanInProd C₂

theorem StatsLe.refl (C : Circuit (signature N) N o) : StatsLe C C where
  addGates_le := le_rfl
  maxGates_le := le_rfl
  maxWires_le := le_rfl
  minGates_le := le_rfl
  minWires_le := le_rfl
  minFanInProd_le := le_rfl
  maxFanInProd_le := le_rfl

theorem StatsLe.trans {N₁ N₂ N₃ o₁ o₂ o₃ : ℕ}
    {C₁ : Circuit (signature N₁) N₁ o₁} {C₂ : Circuit (signature N₂) N₂ o₂}
    {C₃ : Circuit (signature N₃) N₃ o₃}
    (h₁ : StatsLe C₁ C₂) (h₂ : StatsLe C₂ C₃) : StatsLe C₁ C₃ where
  addGates_le := h₁.addGates_le.trans h₂.addGates_le
  maxGates_le := h₁.maxGates_le.trans h₂.maxGates_le
  maxWires_le := h₁.maxWires_le.trans h₂.maxWires_le
  minGates_le := h₁.minGates_le.trans h₂.minGates_le
  minWires_le := h₁.minWires_le.trans h₂.minWires_le
  minFanInProd_le := h₁.minFanInProd_le.trans h₂.minFanInProd_le
  maxFanInProd_le := h₁.maxFanInProd_le.trans h₂.maxFanInProd_le

/-- Componentwise equality of all seven complexity parameters between two circuits
(possibly over different input dimensions). -/
structure StatsEq {N₁ N₂ o₁ o₂ : ℕ}
    (C₁ : Circuit (signature N₁) N₁ o₁) (C₂ : Circuit (signature N₂) N₂ o₂) : Prop where
  /-- Binary addition gate counts agree. -/
  addGates_eq : circuitAddGates C₁ = circuitAddGates C₂
  /-- `max`-gate counts agree. -/
  maxGates_eq : circuitMaxGates C₁ = circuitMaxGates C₂
  /-- Total `max`-gate fan-ins agree. -/
  maxWires_eq : circuitMaxWires C₁ = circuitMaxWires C₂
  /-- `min`-gate counts agree. -/
  minGates_eq : circuitMinGates C₁ = circuitMinGates C₂
  /-- Total `min`-gate fan-ins agree. -/
  minWires_eq : circuitMinWires C₁ = circuitMinWires C₂
  /-- Products of `min`-gate fan-ins agree. -/
  minFanInProd_eq : circuitMinFanInProd C₁ = circuitMinFanInProd C₂
  /-- Products of `max`-gate fan-ins agree. -/
  maxFanInProd_eq : circuitMaxFanInProd C₁ = circuitMaxFanInProd C₂

theorem StatsEq.toStatsLe {N₁ N₂ o₁ o₂ : ℕ}
    {C₁ : Circuit (signature N₁) N₁ o₁} {C₂ : Circuit (signature N₂) N₂ o₂}
    (h : StatsEq C₁ C₂) : StatsLe C₁ C₂ where
  addGates_le := h.addGates_eq.le
  maxGates_le := h.maxGates_eq.le
  maxWires_le := h.maxWires_eq.le
  minGates_le := h.minGates_eq.le
  minWires_le := h.minWires_eq.le
  minFanInProd_le := h.minFanInProd_eq.le
  maxFanInProd_le := h.maxFanInProd_eq.le

/-- Complexity duality under negation: `s_+` is preserved while
`(s_max, W_max, q_max)` and `(s_min, W_min, q_min)` swap. -/
structure StatsSwapped {N₁ N₂ o₁ o₂ : ℕ}
    (C₁ : Circuit (signature N₁) N₁ o₁) (C₂ : Circuit (signature N₂) N₂ o₂) : Prop where
  /-- Binary addition gate count is preserved. -/
  addGates_eq : circuitAddGates C₁ = circuitAddGates C₂
  /-- `max`-gate count equals the dual `min`-gate count. -/
  maxGates_eq : circuitMaxGates C₁ = circuitMinGates C₂
  /-- Total `max`-gate fan-in equals the dual total `min`-gate fan-in. -/
  maxWires_eq : circuitMaxWires C₁ = circuitMinWires C₂
  /-- `min`-gate count equals the dual `max`-gate count. -/
  minGates_eq : circuitMinGates C₁ = circuitMaxGates C₂
  /-- Total `min`-gate fan-in equals the dual total `max`-gate fan-in. -/
  minWires_eq : circuitMinWires C₁ = circuitMaxWires C₂
  /-- Product of `min`-gate fan-ins equals the dual product of `max`-gate fan-ins. -/
  minFanInProd_eq : circuitMinFanInProd C₁ = circuitMaxFanInProd C₂
  /-- Product of `max`-gate fan-ins equals the dual product of `min`-gate fan-ins. -/
  maxFanInProd_eq : circuitMaxFanInProd C₁ = circuitMinFanInProd C₂

/-- Lift an operation predicate to every line of a program. -/
@[expose] def AllOps (Q : Op N → Prop) : ∀ {g : ℕ}, Program (signature N) N g → Prop
  | _, .empty => True
  | _, .gate p l => AllOps Q p ∧ Q l.op

/-- An operation is bias-free if every affine leaf has bias `0`. -/
@[expose] def Op.IsBiasFree : Op N → Prop
  | .affine _ b => b = 0
  | _ => True

/-- An operation has no zero-scaling gate (`0 · g`). -/
@[expose] def Op.IsNoZeroScale : Op N → Prop
  | .scale c _ => 0 < c
  | _ => True

/-- An operation is monotone single-variable if every affine leaf has linear part `0` or a
single positive unit coordinate `e_i` (allowing arbitrary constant biases before homogenization). -/
@[expose] def Op.IsMonotoneSingleVar : Op N → Prop
  | .affine a _ => a = 0 ∨ ∃ i : Fin N, a = fun j => if j = i then 1 else 0
  | _ => True

/-- An operation has `min`-gate fan-in at most `2`. -/
@[expose] def Op.IsBinaryMin : Op N → Prop
  | .min r => r + 1 ≤ 2
  | _ => True

/-- An operation has `max`-gate fan-in at most `2`. -/
@[expose] def Op.IsBinaryMax : Op N → Prop
  | .max r => r + 1 ≤ 2
  | _ => True

/-- A program is bias-free. -/
@[expose] def IsBiasFree (P : Program (signature N) N g) : Prop :=
  AllOps Op.IsBiasFree P

/-- A program contains no `0 · g` scaling gates. -/
@[expose] def IsNoZeroScale (P : Program (signature N) N g) : Prop :=
  AllOps Op.IsNoZeroScale P

/-- A program is monotone single-variable (affine leaves are constants or `+x_i + b`). -/
@[expose] def IsMonotoneSingleVar (P : Program (signature N) N g) : Prop :=
  AllOps Op.IsMonotoneSingleVar P

/-- Every `min`-gate in `P` has fan-in at most `2`, hence `q_min(P) ≤ 2 ^ s_min(P)`. -/
theorem minFanInProd_le_two_pow (P : Program (signature N) N g)
    (hbin : AllOps Op.IsBinaryMin P) :
    minFanInProd P ≤ 2 ^ minGates P := by
  induction P with
  | empty => exact le_rfl
  | gate p l ih =>
    obtain ⟨hp, hl⟩ := hbin
    have ihp := ih hp
    cases h : l.op with
    | min r =>
      rw [h] at hl
      simp only [minFanInProd, minGates, h, Op.minFanInFactor, Op.minCount, pow_add, pow_one]
      exact Nat.mul_le_mul ihp hl
    | affine _ _ | scale _ _ | add | max _ =>
      simpa [h] using ihp

/-- Every `max`-gate in `P` has fan-in at most `2`, hence `q_max(P) ≤ 2 ^ s_max(P)`. -/
theorem maxFanInProd_le_two_pow (P : Program (signature N) N g)
    (hbin : AllOps Op.IsBinaryMax P) :
    maxFanInProd P ≤ 2 ^ maxGates P := by
  induction P with
  | empty => exact le_rfl
  | gate p l ih =>
    obtain ⟨hp, hl⟩ := hbin
    have ihp := ih hp
    cases h : l.op with
    | max r =>
      rw [h] at hl
      simp only [maxFanInProd, maxGates, h, Op.maxFanInFactor, Op.maxCount, pow_add, pow_one]
      exact Nat.mul_le_mul ihp hl
    | affine _ _ | scale _ _ | add | min _ =>
      simpa [h] using ihp

private theorem sum_opCount_eq (f : Op N → ℕ)
    (F : ∀ {g : ℕ}, Program (signature N) N g → ℕ)
    (hF_empty : F .empty = 0)
    (hF_gate : ∀ {g : ℕ} (p : Program (signature N) N g) (l : Line (signature N) N g),
      F (p.gate l) = F p + f l.op)
    (hf01 : ∀ op, f op = 0 ∨ f op = 1) (P : Program (signature N) N g) :
    (Finset.univ.filter fun j : Fin g => f (P.lines j).op = 1).card = F P := by
  induction P with
  | empty =>
    rw [hF_empty, Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem fun j _ => j.elim0
  | gate p l ih =>
    rw [hF_gate, ← ih, Finset.card_filter, Fin.sum_univ_castSucc]
    have hsum : ∑ j : Fin _, (if f ((p.gate l).lines j.castSucc).op = 1 then 1 else 0) =
        ∑ j : Fin _, (if f (p.lines j).op = 1 then 1 else 0) :=
      Finset.sum_congr rfl fun j _ => by
        simp only [Program.lines, Fin.lastCases_castSucc]
        rfl
    rw [hsum, ← Finset.card_filter]
    have hlast : ((p.gate l).lines (Fin.last _)).op = l.op :=
      congrArg Line.op (Program.lines_gate_last p l)
    rw [hlast]
    rcases hf01 l.op with h | h
    · simp [h]
    · simp [h]

theorem sum_addCount_eq_addGates (P : Program (signature N) N g) :
    (Finset.univ.filter fun j : Fin g => (P.lines j).op.addCount = 1).card = addGates P :=
  sum_opCount_eq Op.addCount addGates rfl (fun _ _ => rfl)
    (fun op => by cases op <;> simp) P

theorem sum_maxCount_eq_maxGates (P : Program (signature N) N g) :
    (Finset.univ.filter fun j : Fin g => (P.lines j).op.maxCount = 1).card = maxGates P :=
  sum_opCount_eq Op.maxCount maxGates rfl (fun _ _ => rfl)
    (fun op => by cases op <;> simp) P

theorem sum_minCount_eq_minGates (P : Program (signature N) N g) :
    (Finset.univ.filter fun j : Fin g => (P.lines j).op.minCount = 1).card = minGates P :=
  sum_opCount_eq Op.minCount minGates rfl (fun _ _ => rfl)
    (fun op => by cases op <;> simp) P

end Complexity

end Cslib.Circuits.SignedTropical
