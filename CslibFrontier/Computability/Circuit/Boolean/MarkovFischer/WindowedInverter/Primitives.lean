/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import CslibFrontier.Computability.Circuit.Replication
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.ReplicationDepth
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.Nat.HalvingRecurrence

/-!
# Primitive gates, balanced OR trees, and Kogge–Stone prefix-OR gadgets

This module provides the low-level De Morgan circuit building blocks shared across the stages of
the windowed truncated Markov–Fischer inverter:

* Single-gate primitives (`constGate`, `notGate`, `andGate`, `maxMin`) and the shared
  constant-pair prepender (`constPair`).
* A balanced nonempty `OR` tree (`orTree`) of size `m` and depth `≤ ⌈log₂(m + 1)⌉`.
* A `0`-`NOT` Kogge–Stone parallel prefix-OR circuit (`prefixOrKS`) of binary cost
  `≤ m * ⌈log₂ m⌉` and depth `≤ ⌈log₂ m⌉`.

## Main definitions

* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.constGate`,
  `notGate`, `andGate`, `maxMin`, `constPair`: primitive gate gadgets.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.orTree`: balanced `(m + 1)`-input `OR`
  tree.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.prefixOrKS`: Kogge–Stone prefix-OR
  circuit on `m` wires.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.OrTreeSpec`,
  `PrefixOrKSSpec`: structured specifications for `orTree` and `prefixOrKS`.

## Main results

* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.orTree_spec`: exact size, binary cost,
  zero `NOT` cost, logarithmic depth, and existential `OR` evaluation of `orTree`.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.prefixOrKS_spec`: exact size/binary-cost
  parity, `m * ⌈log₂ m⌉` binary cost, zero `NOT` cost, `⌈log₂ m⌉` depth, and prefix-OR semantics.

## Implementation notes

All primitive gadgets live in the `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter`
namespace so downstream clients opening `Cslib.Circuits.Boolean.MarkovFischer` do not pull short
gate names into scope. Primitive `eval`, `cost`, `size`, and `depth` equations are registered as
`@[simp]` lemmas so higher-stage cost and evaluation proofs simplify without large `simp only`
lists.
-/

public section

namespace Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter

open Cslib.BitString Finset

/-! ### Primitive gates and cost/depth helpers -/

/-- Single constant-`b` gate circuit (`0` inputs, `1` output). -/
def constGate (b : Bool) : Circuit signature 0 1 :=
  ⟨Program.empty.gate ⟨.const b, Fin.elim0⟩, fun _ => .gate 0⟩

/-- Single `NOT` gate circuit (`1` input, `1` output). -/
def notGate : Circuit signature 1 1 :=
  ⟨Program.empty.gate ⟨.not, ![.input 0]⟩, fun _ => .gate 0⟩

/-- Single `AND` gate circuit (`2` inputs, `1` output). -/
def andGate : Circuit signature 2 1 :=
  ⟨Program.empty.gate ⟨.and, ![.input 0, .input 1]⟩, fun _ => .gate 0⟩

/-- Single `OR` gate circuit (`2` inputs, `1` output). -/
private def orGate : Circuit signature 2 1 :=
  ⟨Program.empty.gate ⟨.or, ![.input 0, .input 1]⟩, fun _ => .gate 0⟩

/-- Monotone descending `2`-wire comparator `(x 0 ∨ x 1, x 0 ∧ x 1)` with `0` `NOT` gates. -/
def maxMin : Circuit signature 2 2 :=
  let p1 : Program signature 2 1 := Program.empty.gate ⟨.or, ![.input 0, .input 1]⟩
  let p2 : Program signature 2 2 := p1.gate ⟨.and, ![.input 0, .input 1]⟩
  ⟨p2, ![.gate 0, .gate 1]⟩

@[simp]
theorem eval_constGate (b : Bool) (x : BitString 0) :
    (constGate b).eval interpretation x 0 = b := by rfl

@[simp]
theorem eval_notGate (x : BitString 1) :
    notGate.eval interpretation x 0 = !(x 0) := by rfl

@[simp]
theorem eval_andGate (x : BitString 2) :
    andGate.eval interpretation x 0 = (x 0 && x 1) := by rfl

@[simp]
private theorem eval_orGate (x : BitString 2) :
    orGate.eval interpretation x 0 = (x 0 || x 1) := by rfl

@[simp]
theorem eval_maxMin_zero (x : BitString 2) :
    maxMin.eval interpretation x 0 = (x 0 || x 1) := by rfl

@[simp]
theorem eval_maxMin_one (x : BitString 2) :
    maxMin.eval interpretation x 1 = (x 0 && x 1) := by rfl

section PrimitiveCosts

variable (cost : Op → ℕ)

@[simp]
theorem cost_constGate (b : Bool) :
    (constGate b).program.cost cost = cost (.const b) := by
  simp [constGate]

@[simp]
theorem cost_notGate : notGate.program.cost cost = cost .not := by
  simp [notGate]

@[simp]
theorem cost_andGate : andGate.program.cost cost = cost .and := by
  simp [andGate]

@[simp]
private theorem cost_orGate : orGate.program.cost cost = cost .or := by
  simp [orGate]

@[simp]
theorem cost_maxMin : maxMin.program.cost cost = cost .or + cost .and := by
  simp [maxMin]

end PrimitiveCosts

@[simp] theorem size_constGate (b : Bool) : (constGate b).size = 1 := by rfl
@[simp] theorem size_notGate : notGate.size = 1 := by rfl
@[simp] theorem size_andGate : andGate.size = 1 := by rfl
@[simp] private theorem size_orGate : orGate.size = 1 := by rfl
@[simp] theorem size_maxMin : maxMin.size = 2 := by rfl

@[simp] theorem depth_constGate (b : Bool) : (constGate b).depth = 1 := by rfl
@[simp] theorem depth_notGate : notGate.depth = 1 := by rfl
@[simp] theorem depth_andGate : andGate.depth = 1 := by rfl
@[simp] private theorem depth_orGate : orGate.depth = 1 := by rfl
@[simp] theorem depth_maxMin : maxMin.depth = 1 := by rfl

section CombinatorHelpers

variable {n m : ℕ}

/-- Cost of a replicated circuit sandwiched between two pure wirings. -/
theorem cost_wiring_replicate_wiring {r a b : ℕ}
    (sOut : Fin b → Fin (r * m)) (c : Circuit signature n m) (sIn : Fin (r * n) → Fin a)
    (f : Op → ℕ) :
    ((Circuit.wiring signature sOut).comp
      ((c.replicate r).comp (Circuit.wiring signature sIn))).program.cost f =
      r * c.program.cost f := by
  simp [circuit_simps, Circuit.cost_program_replicate]

/-- Depth bound of a replicated circuit sandwiched between two pure wirings. -/
theorem depth_wiring_replicate_wiring_le {r a b : ℕ}
    (sOut : Fin b → Fin (r * m)) (c : Circuit signature n m) (sIn : Fin (r * n) → Fin a) :
    ((Circuit.wiring signature sOut).comp
      ((c.replicate r).comp (Circuit.wiring signature sIn))).depth ≤ c.depth := by
  circuit_bound

end CombinatorHelpers

/-- Appends one shared `false` gate and one shared `true` gate to `n` pass-through wires. -/
def constPair (n : ℕ) : Circuit signature n (n + 2) :=
  (Circuit.id signature n).append
    (((constGate false).comp (Circuit.wiring signature Fin.elim0)).append
      ((constGate true).comp (Circuit.wiring signature Fin.elim0)))

@[simp]
theorem size_constPair (n : ℕ) : (constPair n).size = 2 := by
  simp [constPair]

@[simp]
theorem cost_constPair (n : ℕ) (cost : Op → ℕ) :
    (constPair n).program.cost cost = cost (.const false) + cost (.const true) := by
  simp [constPair, Circuit.id, circuit_simps]

theorem depth_constPair_le (n : ℕ) : (constPair n).depth ≤ 1 := by
  circuit_bound [constPair, Circuit.id, depth_constGate]

theorem eval_constPair_left (n : ℕ) (x : BitString n) (i : Fin n) :
    (constPair n).eval interpretation x (Fin.castAdd 2 i) = x i := by
  simp [constPair, Circuit.id]

theorem eval_constPair_false (n : ℕ) (x : BitString n) :
    (constPair n).eval interpretation x ⟨n, by omega⟩ = false := by
  have h : (⟨n, by omega⟩ : Fin (n + 2)) = Fin.natAdd n (Fin.castAdd 1 (0 : Fin 1)) :=
    Fin.ext (by simp)
  rw [h]
  simp only [constPair, circuit_simps, eval_constGate]

theorem eval_constPair_true (n : ℕ) (x : BitString n) :
    (constPair n).eval interpretation x ⟨n + 1, by omega⟩ = true := by
  have h : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.natAdd n (Fin.natAdd 1 (0 : Fin 1)) :=
    Fin.ext (by simp)
  rw [h]
  simp only [constPair, circuit_simps, eval_constGate]

/-! ### Balanced nonempty OR tree -/

/-- Balanced fan-in-two `OR` tree over `m + 1` input wires. -/
def orTree : (m : ℕ) → Circuit signature (m + 1) 1
  | 0 => Circuit.id signature 1
  | m + 1 =>
      let left := (m + 2) / 2
      let right := m + 2 - left
      let cL := (orTree (left - 1)).comp
        (Circuit.wiring signature fun i : Fin (left - 1 + 1) => ⟨i.val, by omega⟩)
      let cR := (orTree (right - 1)).comp
        (Circuit.wiring signature fun i : Fin (right - 1 + 1) => ⟨left + i.val, by omega⟩)
      orGate.comp (cL.append cR)
termination_by m => m
decreasing_by all_goals omega

/-- Specification of the balanced `(m + 1)`-input `OR` tree `c`. -/
structure OrTreeSpec (m : ℕ) (c : Circuit signature (m + 1) 1) : Prop where
  /-- Exact gate count `m`. -/
  size_eq : c.size = m
  /-- Exact binary-gate count `m`. -/
  binaryCost_eq : c.program.cost binaryCost = m
  /-- Uses zero `NOT` gates. -/
  notCost_eq : c.program.cost notCost = 0
  /-- Logarithmic depth bound `⌈log₂(m + 1)⌉`. -/
  depth_le : c.depth ≤ Nat.clog 2 (m + 1)
  /-- Evaluates to the disjunction of all `m + 1` input wires. -/
  eval_eq : ∀ x : BitString (m + 1),
    c.eval interpretation x 0 = decide (∃ i : Fin (m + 1), x i = true)

/-- Full specification of `orTree m`: exact size and binary cost `m`, zero `NOT` gates, depth
`≤ Nat.clog 2 (m + 1)`, and existential `OR` semantics. -/
theorem orTree_spec (m : ℕ) : OrTreeSpec m (orTree m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      -- Base case: 1-wire identity circuit
      refine
        { size_eq := by simp [orTree, Circuit.id]
          binaryCost_eq := by
            rw [orTree, Circuit.id]
            exact Circuit.cost_program_wiring _ _
          notCost_eq := by
            rw [orTree, Circuit.id]
            exact Circuit.cost_program_wiring _ _
          depth_le := by simp [orTree, Circuit.id]
          eval_eq := fun x => ?_ }
      simp only [orTree, Circuit.id, Circuit.eval_wiring, Function.comp_id]
      cases hx : x 0 <;> simp [Fin.exists_fin_one, hx]
    | succ m =>
      -- Recursive case: split `m + 2` wires into balanced halves `left` and `right`
      set left := (m + 2) / 2
      set right := m + 2 - left
      have hleft_ge : 1 ≤ left := by omega
      have hright_ge : 1 ≤ right := by omega
      have hL := ih (left - 1) (by omega)
      have hR := ih (right - 1) (by omega)
      have hsL := hL.size_eq
      have hbL := hL.binaryCost_eq
      have hnL := hL.notCost_eq
      have hdL := hL.depth_le
      have hsR := hR.size_eq
      have hbR := hR.binaryCost_eq
      have hnR := hR.notCost_eq
      have hdR := hR.depth_le
      rw [orTree]
      have hlr_eq : (m + 2) / 2 = left := rfl
      have hrr_eq : m + 2 - left = right := rfl
      refine
        { size_eq := ?_
          binaryCost_eq := ?_
          notCost_eq := ?_
          depth_le := ?_
          eval_eq := ?_ }
      · simp only [circuit_simps, size_orGate]
        rw [hlr_eq, hrr_eq, hsL, hsR]
        omega
      · simp only [circuit_simps, cost_orGate, binaryCost_or]
        rw [hlr_eq, hrr_eq, hbL, hbR]
        omega
      · simp only [circuit_simps, cost_orGate, notCost_or]
        rw [hlr_eq, hrr_eq, hnL, hnR]
      · have hdL' : (orTree (left - 1)).depth ≤ Nat.clog 2 ((m + 2 + 1) / 2) :=
          hdL.trans (Nat.clog_mono_right 2 (by omega))
        have hdR' : (orTree (right - 1)).depth ≤ Nat.clog 2 ((m + 2 + 1) / 2) :=
          hdR.trans (Nat.clog_mono_right 2 (by omega))
        have hc : Nat.clog 2 ((m + 2 + 1) / 2) + 1 ≤ Nat.clog 2 (m + 2) :=
          Nat.clog_two_lt_clog_two_of_le_half (by omega) le_rfl
        circuit_bound [depth_orGate, hlr_eq, hrr_eq]
      · -- Combine left and right disjunction witnesses
        intro x
        simp only [Circuit.eval_comp, eval_orGate, Circuit.eval_append]
        have hf0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
        have hf1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
        rw [hf0, Fin.append_left, hf1, Fin.append_right,
          Circuit.eval_wiring, hL.eval_eq, Circuit.eval_wiring, hR.eval_eq]
        apply Bool.eq_iff_iff.2
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
          · exact ⟨⟨i.val, by omega⟩, hi⟩
          · exact ⟨⟨left + i.val, by omega⟩, hi⟩
        · rintro ⟨i, hi⟩
          by_cases hlt : i.val < left
          · exact Or.inl ⟨⟨i.val, by omega⟩, hi⟩
          · refine Or.inr ⟨⟨i.val - left, by omega⟩, ?_⟩
            change x ⟨(m + 2) / 2 + (i.val - left), _⟩ = true
            have heq : (⟨(m + 2) / 2 + (i.val - left), by omega⟩ : Fin (m + 2)) = i :=
              Fin.ext (by
                dsimp only
                rw [hlr_eq]
                exact Nat.add_sub_cancel' (Nat.le_of_not_lt hlt))
            rwa [heq]

/-! ### Kogge–Stone parallel prefix-OR -/

private def ksStep (m d : ℕ) : Circuit signature m m :=
  Circuit.pi fun i : Fin m =>
    if h : d ≤ i.val then
      orGate.comp (Circuit.wiring signature ![⟨i.val - d, by omega⟩, i])
    else
      Circuit.wiring signature fun _ => i

private structure KsStepSpec (m d : ℕ) (c : Circuit signature m m) : Prop where
  size_eq : c.size = c.program.cost binaryCost
  binaryCost_le : c.program.cost binaryCost ≤ m
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ 1
  eval_eq : ∀ (x : BitString m) (i : Fin m),
    c.eval interpretation x i =
      if h : d ≤ i.val then x ⟨i.val - d, by omega⟩ || x i else x i

private theorem ksStep_spec (m d : ℕ) : KsStepSpec m d (ksStep m d) := by
  refine
    { size_eq := ?_
      binaryCost_le := ?_
      notCost_eq := ?_
      depth_le := by circuit_bound [ksStep, depth_orGate]
      eval_eq := ?_ }
  · refine (Circuit.size_pi _).trans ((Finset.sum_congr rfl fun i _ => ?_).trans
      (Circuit.cost_program_pi _ _).symm)
    rw [apply_dite (fun c : Circuit signature m 1 => c.program.cost binaryCost)]
    split_ifs <;> simp [circuit_simps]
  · rw [ksStep, Circuit.cost_program_pi]
    calc (∑ i : Fin m, _)
        ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => by
            rw [apply_dite (fun c : Circuit signature m 1 => c.program.cost binaryCost)]
            split_ifs <;> simp [circuit_simps]
      _ = m := by simp
  · rw [ksStep, Circuit.cost_program_pi]
    exact Finset.sum_eq_zero fun i _ => by
      rw [apply_dite (fun c : Circuit signature m 1 => c.program.cost notCost)]
      split_ifs <;> simp [circuit_simps]
  · intro x i
    rw [ksStep, Circuit.eval_pi]
    by_cases h : d ≤ i.val
    · simp [h]
    · simp [h]

private def ksLoop (m : ℕ) : ℕ → Circuit signature m m
  | 0 => Circuit.id signature m
  | r + 1 => (ksStep m (2 ^ r)).comp (ksLoop m r)

private structure KsLoopSpec (m r : ℕ) (c : Circuit signature m m) : Prop where
  size_eq : c.size = c.program.cost binaryCost
  binaryCost_le : c.program.cost binaryCost ≤ m * r
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ r
  eval_eq : ∀ (x : BitString m) (i : Fin m),
    c.eval interpretation x i =
      decide (∃ j : Fin m, j.val ≤ i.val ∧ i.val < j.val + 2 ^ r ∧ x j = true)

private theorem ksLoop_spec (m r : ℕ) : KsLoopSpec m r (ksLoop m r) := by
  induction r with
  | zero =>
    refine
      { size_eq := by simp [ksLoop, Circuit.id]
        binaryCost_le := by simp [ksLoop, Circuit.id, circuit_simps]
        notCost_eq := by simp [ksLoop, Circuit.id, circuit_simps]
        depth_le := by simp [ksLoop, Circuit.id]
        eval_eq := fun x i => ?_ }
    simp only [ksLoop, Circuit.id, Circuit.eval_wiring, Function.comp_id, pow_zero]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨i, le_rfl, by omega, h⟩
    · rintro ⟨j, h1, h2, hj⟩
      have hji : j = i := Fin.ext (by omega)
      rwa [← hji]
  | succ r ih =>
    -- Compose round `r` (window width `2 ^ r`) with stride-`2 ^ r` OR layer
    have hstep := ksStep_spec m (2 ^ r)
    have hd := ih.depth_le
    have hdS := hstep.depth_le
    rw [ksLoop]
    refine
      { size_eq := (Circuit.size_comp _ _).trans
          ((congrArg₂ (· + ·) ih.size_eq hstep.size_eq).trans
            (Circuit.cost_program_comp _ _ _).symm)
        binaryCost_le := by
          rw [Circuit.cost_program_comp, Nat.mul_succ]
          have := ih.binaryCost_le
          have := hstep.binaryCost_le
          omega
        notCost_eq := by rw [Circuit.cost_program_comp, ih.notCost_eq, hstep.notCost_eq]
        depth_le := by circuit_bound
        eval_eq := ?_ }
    intro x i
    rw [Circuit.eval_comp, hstep.eval_eq]
    apply Bool.eq_iff_iff.2
    by_cases hle : 2 ^ r ≤ i.val
    · simp only [hle, ↓reduceDIte, ih.eval_eq, Bool.or_eq_true, decide_eq_true_eq, pow_succ]
      constructor
      · rintro (⟨j, hj1, hj2, hxj⟩ | ⟨j, hj1, hj2, hxj⟩) <;> exact ⟨j, by omega, by omega, hxj⟩
      · rintro ⟨j, hj1, hj2, hxj⟩
        by_cases hmid : j.val ≤ i.val - 2 ^ r
        · exact Or.inl ⟨j, hmid, by omega, hxj⟩
        · exact Or.inr ⟨j, hj1, by omega, hxj⟩
    · simp only [hle, ↓reduceDIte, ih.eval_eq, decide_eq_true_eq, pow_succ]
      exact ⟨fun ⟨j, h1, _, hx⟩ => ⟨j, h1, by omega, hx⟩,
        fun ⟨j, h1, _, hx⟩ => ⟨j, h1, by omega, hx⟩⟩

/-- `0`-`NOT` Kogge–Stone parallel prefix-OR circuit on `m` wires. -/
def prefixOrKS (m : ℕ) : Circuit signature m m :=
  ksLoop m (Nat.clog 2 m)

/-- Specification of an `m`-wire Kogge–Stone prefix-OR circuit `c`. -/
structure PrefixOrKSSpec (m : ℕ) (c : Circuit signature m m) : Prop where
  /-- Every gate in `c` is a binary gate. -/
  size_eq : c.size = c.program.cost binaryCost
  /-- Binary-gate upper bound `m * ⌈log₂ m⌉`. -/
  binaryCost_le : c.program.cost binaryCost ≤ m * Nat.clog 2 m
  /-- Uses zero `NOT` gates. -/
  notCost_eq : c.program.cost notCost = 0
  /-- Logarithmic depth bound `⌈log₂ m⌉`. -/
  depth_le : c.depth ≤ Nat.clog 2 m
  /-- Output wire `i` is `true` iff some input wire `j ≤ i` is `true`. -/
  eval_eq : ∀ (x : BitString m) (i : Fin m),
    c.eval interpretation x i = decide (∃ j : Fin m, j.val ≤ i.val ∧ x j = true)

/-- Full specification of `prefixOrKS m`. -/
theorem prefixOrKS_spec (m : ℕ) : PrefixOrKSSpec m (prefixOrKS m) := by
  have h := ksLoop_spec m (Nat.clog 2 m)
  refine
    { size_eq := h.size_eq
      binaryCost_le := h.binaryCost_le
      notCost_eq := h.notCost_eq
      depth_le := h.depth_le
      eval_eq := fun x i => ?_ }
  rw [prefixOrKS, h.eval_eq]
  have hpow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨j, h1, _, hx⟩ => ⟨j, h1, hx⟩, fun ⟨j, h1, hx⟩ => ⟨j, h1, by omega, hx⟩⟩

end Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter
