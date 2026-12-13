/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.FineGrained.ContractionFiniteCSP
import CslibFrontier.Computability.Complexity.FineGrained.ContractionPartitionFunction

/-! # Weighted `#CSP` by tensor contraction: checked instances

The hard-core instance of the path `0 - 1 - 2` (a vertex constraint per vertex, of weight `t` at
`true`, and an edge constraint per edge, forbidding two `true` ends): its partition function counts
the independent sets weighted by `t ^ size`, its constraint network and admissibility, the guard,
and the counters. Perfect matchings of the 4-cycle as a Holant instance with one variable per edge
and an exactly-one constraint per vertex. -/

namespace CslibFrontierTests.ContractionPartitionFunction

open Cslib.Logic.PL Cslib.Circuits.Frontier Cslib.Circuits.Frontier.ClauseNetwork
  Cslib.Complexity Cslib.Complexity.ContractionPartitionFunction Cslib.Complexity.CountingSimulation

/-- The edges of the path `0 - 1 - 2`. -/
def edges₃ : List (ℕ × ℕ) := [(0, 1), (1, 2)]

/-- The hard-core instance of the path `0 - 1 - 2`. -/
def path₃ : CSP Bool ℕ := CSP.hardCore 3 edges₃

example : path₃ = [⟨false, [0]⟩, ⟨false, [1]⟩, ⟨false, [2]⟩, ⟨true, [0, 1]⟩, ⟨true, [1, 2]⟩] := by
  decide

-- The path has five independent sets: `∅, {0}, {1}, {2}, {0, 2}`.
example : path₃.partitionFunction (CSP.hardCoreWeight 1) = 5 := by decide

example : (∑ I ∈ (Finset.range 3).powerset with
    ∀ x ∈ edges₃, ¬(x.1 ∈ I ∧ x.2 ∈ I), 1 ^ I.card) = 5 := by decide

example : path₃.partitionFunction (CSP.hardCoreWeight 1) = ∑ I ∈ (Finset.range 3).powerset with
    ∀ x ∈ edges₃, ¬(x.1 ∈ I ∧ x.2 ∈ I), 1 ^ I.card :=
  CSP.partitionFunction_hardCore 1 (by decide)

-- With fugacity two: `1 + 2 + 2 + 2 + 4`.
example : path₃.partitionFunction (CSP.hardCoreWeight 2) = 11 := by decide

-- With fugacity one every weight is `0` or `1`, so the partition function is a model count.
example : path₃.partitionFunction (CSP.hardCoreWeight 1) =
    path₃.modelCount (fun R w => decide (CSP.hardCoreWeight 1 R w = 1)) := by decide

-- The ports of the edge constraint `1 - 2` carry its scope in order.
example : (clausePorts (occurrences path₃.varCNF) 4).map
    (fun j => var (occurrences path₃.varCNF) (j / 3)) = [1, 2] := by decide

-- Seven occurrences: 21 edges, 5 + 14 vertices, degree at most `max 2 4`.
example : (cspNetwork 2 (CSP.hardCoreWeight 1) path₃).2.numEdges = 21 ∧
    (cspNetwork 2 (CSP.hardCoreWeight 1) path₃).2.vertices.length = 19 ∧
    (cspNetwork 2 (CSP.hardCoreWeight 1) path₃).2.maxDegree = 4 := by decide

-- The row table of the edge constraint `0 - 1`, at the words `ff, tf, ft, tt`.
example : (rowVertex (occurrences path₃.varCNF) 4 (cspRow 2 (CSP.hardCoreWeight 1) path₃) 3).2 =
    [1, 1, 1, 0] := by decide

-- The contraction of the network is the partition function, that is, five.
example : (cspNetwork 2 (CSP.hardCoreWeight 1) path₃).2.contraction = 5 := by
  rw [contraction_cspNetwork (by decide)]
  decide

example : ExplicitAdmissible (2 + 4) 21 (cspNetwork 2 (CSP.hardCoreWeight 1) path₃) :=
  explicitAdmissible_cspNetwork (F := path₃) (by decide)

-- The guard rejects the empty instance, an empty scope and a scope too wide.
example : guard 2 ([] : CSP Bool ℕ) = false ∧ guard 2 [⟨false, [0]⟩, ⟨true, []⟩] = false ∧
    guard 1 path₃ = false := by decide

-- The machine's value is the partition function on `path₃` and on the empty instance.
example : count 2 1 (CSP.hardCoreWeight 1) path₃ = 5 := by
  rw [count_eq (by intro R w _; unfold CSP.hardCoreWeight; split_ifs <;> omega) (by decide)]
  decide

example : count 2 1 (CSP.hardCoreWeight 1) ([] : CSP Bool ℕ) = 1 := by decide

-- The path meets the hypotheses of the independent-set counter with `Δ = 2`, and every variable
-- of its hard-core instance occurs at most three times.
theorem count_edges₃ (v : ℕ) : (edges₃.flatMap fun x => [x.1, x.2]).count v ≤ 2 := by
  simp only [edges₃, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

example (v : ℕ) : path₃.vars.count v ≤ 3 :=
  (CSP.count_vars_hardCore 3 edges₃ v).trans (Nat.add_le_add_left (count_edges₃ v) 1)

/-- Exactly one `true` among the edges at a vertex. -/
def exactlyOne (_ : Unit) (w : List Bool) : ℕ := if w.count true = 1 then 1 else 0

/-- The 4-cycle `a - b - c - d - a` as a Holant instance: the variables are its edges `ab = 0`,
`bc = 1`, `cd = 2`, `da = 3`, and every vertex has an exactly-one constraint on its two edges. -/
def cycle₄ : CSP Unit ℕ := [⟨(), [3, 0]⟩, ⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩, ⟨(), [2, 3]⟩]

-- The 4-cycle has two perfect matchings, `{ab, cd}` and `{bc, da}`.
example : cycle₄.partitionFunction exactlyOne = 2 := by decide

-- Every edge variable occurs twice, so the bounded-degree counter applies with `Δ = 2`.
example : ∀ v, cycle₄.vars.count v ≤ 2 := by
  intro v
  simp only [cycle₄, CSP.vars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

section ContractionCounting

/-- `(x₀ ∨ ¬x₁) ∧ (x₁ ∨ x₀ ∨ x₁) ∧ ¬x₂`: three clauses, six occurrences, three variables. -/
private def φ₀ : CNF ℕ := [[(0, true), (1, false)], [(1, true), (0, true), (1, true)], [(2, false)]]

example : (List.range 6).map (prev (occurrences φ₀)) = [0, 1, 1, 0, 2, 5] ∧
    clausePorts (occurrences φ₀) 1 = [6, 9, 12] ∧
    qPorts (occurrences φ₀) 1 = [3, 4, 5, 8] ∧
    (clauseNetwork 3 φ₀).2.numEdges = 18 ∧ (clauseNetwork 3 φ₀).1 = 9 ∧
    (clauseNetwork 3 φ₀).2.vertices.length = 15 ∧
    (clauseNetwork 3 φ₀).2.maxDegree = 4 ∧
    ContractionCounting.guard 3 [] = false ∧
    ContractionCounting.guard 3 [[(0, true)], []] = false ∧
    ContractionCounting.guard 1 [[(0, true), (1, true)]] = false ∧
    φ₀.length ≤ 1 * φ₀.numVars := by
  decide

example : ContractionCounting.count 3 ([] : CNF ℕ) = 1 ∧
    ContractionCounting.count 3 ([[(0, true)], []] : CNF ℕ) = 0 := by
  refine ⟨ContractionCounting.count_eq (by simp), ?_⟩
  rw [ContractionCounting.count_eq (by decide), ← CNF.modelCountOn_vars,
    CNF.modelCountOn_eq_zero_of_nil_mem (by simp)]

end ContractionCounting

section ContractionFiniteCSP

open Cslib.Complexity.ContractionFiniteCSP

/-- A non-`0/1` weighting over `Fin 3`: unary vertex weight `c + 1` and binary edge weight `2` on
distinct colours, `1` on equal colours. -/
private def fin3Wt : Bool → List (Fin 3) → ℕ
  | false, [c] => c.val + 1
  | true, [c₁, c₂] => if c₁ ≠ c₂ then 2 else 1
  | _, _ => 0

/-- A two-variable weighted `Fin 3` CSP instance. -/
private def fin3Edge : CSP Bool ℕ := [⟨false, [0]⟩, ⟨true, [0, 1]⟩]

-- Invalid 2-bit code `[true, true]` (3 ≥ 3), bad bit lengths, and `q = 0` all receive weight `0`,
-- while valid codes decode cleanly (`[false, true]` = 2 ↦ weight 3).
example : CSP.weightBoolean 3 fin3Wt false [true, true] = 0 ∧
    CSP.weightBoolean 3 fin3Wt false [false, true] = 3 ∧
    CSP.weightBoolean 3 fin3Wt true [false, false, true, true] = 0 ∧
    CSP.weightBoolean 3 fin3Wt false [true] = 0 ∧
    CSP.weightBoolean 0 (fun (_ : Bool) _ => 1) false [] = 0 := by
  decide

-- Binary-code expansion scales variables and occurrences by `bitWidth 3 = 2` and preserves the
-- weighted partition function `6 * 5 = 30`.
example : fin3Edge.expandBits 3 = [⟨false, [0, 1]⟩, ⟨true, [0, 1, 2, 3]⟩] ∧
    (fin3Edge.expandBits 3).numVars = 4 ∧
    (fin3Edge.expandBits 3).vars.length = 6 ∧
    fin3Edge.partitionFunction fin3Wt = 30 ∧
    (fin3Edge.expandBits 3).partitionFunction (CSP.weightBoolean 3 fin3Wt) = 30 := by
  decide

-- Tensor contraction and the native Boolean counter recover `30` on `fin3Edge.expandBits 3`.
example : (cspNetwork 4 (CSP.weightBoolean 3 fin3Wt)
    (fin3Edge.expandBits 3)).2.contraction = 30 := by
  rw [contraction_cspNetwork (by decide)]
  decide

example : ContractionPartitionFunction.count 4 3 (CSP.weightBoolean 3 fin3Wt)
    (fin3Edge.expandBits 3) = 30 := by
  rw [count_eq (fun R bs hbs => CSP.weightBoolean_le (k := 2) (fun R w _ => by
      cases R with
      | false =>
        rcases w with _ | ⟨c, _ | _⟩ <;> simp [fin3Wt]
      | true =>
        rcases w with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩ <;> simp [fin3Wt]
        split_ifs <;> omega) R bs (hbs.trans (by decide))) (by decide)]
  decide

/-- The triangle `K₃`. -/
private def triangleG : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩

/-- The 4-cycle `C₄`. -/
private def cycle4G : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩

/-- An edge with duplicate vertices, a self-loop, a reversed duplicate edge, and an undeclared
endpoint. -/
private def noisyEdgeG : Graph := ⟨[0, 0, 1], [(0, 0), (0, 1), (1, 0), (1, 99)]⟩

/-- Two isolated vertices. -/
private def isolatedG : Graph := ⟨[0, 1], []⟩

/-- The empty graph. -/
private def emptyG : Graph := ⟨[], []⟩

-- Exact proper `q`-colouring counts, including uncolourable (`K₃` with `q = 2`, edge with `q = 1`),
-- isolated-vertex, duplicate/loop-normalised, and empty-graph boundaries.
example : (coloringInstance triangleG).partitionFunction (coloringWeight 3) = 6 ∧
    (coloringInstance triangleG).partitionFunction (coloringWeight 2) = 0 ∧
    ((coloringInstance triangleG).expandBits 3).partitionFunction
      (CSP.weightBoolean 3 (coloringWeight 3)) = 6 ∧
    ((coloringInstance triangleG).expandBits 2).partitionFunction
      (CSP.weightBoolean 2 (coloringWeight 2)) = 0 ∧
    (coloringInstance cycle4G).partitionFunction (coloringWeight 3) = 18 ∧
    (coloringInstance cycle4G).partitionFunction (coloringWeight 2) = 2 ∧
    (coloringInstance noisyEdgeG).numVars = 2 ∧
    (coloringInstance noisyEdgeG).partitionFunction (coloringWeight 3) = 6 ∧
    (coloringInstance noisyEdgeG).partitionFunction (coloringWeight 1) = 0 ∧
    (coloringInstance isolatedG).partitionFunction (coloringWeight 3) = 9 ∧
    (coloringInstance isolatedG).partitionFunction (coloringWeight 1) = 1 ∧
    (coloringInstance emptyG).partitionFunction (coloringWeight 3) = 1 := by
  decide

-- Exact bridge to Mathlib's `SimpleGraph.Coloring` on `triangleG` (positive and negative) and
-- `emptyG`.
example : Nat.card (triangleG.induced.Coloring (Fin 3)) = 6 ∧
    Nat.card (triangleG.induced.Coloring (Fin 2)) = 0 ∧
    Nat.card (emptyG.induced.Coloring (Fin 3)) = 1 := by
  rw [← partitionFunction_coloringInstance, ← partitionFunction_coloringInstance,
    ← partitionFunction_coloringInstance]
  decide

-- Contraction counter on the expanded `3`-colouring instance of `noisyEdgeG` and `2`-colouring
-- instance of `triangleG`.
example : ContractionPartitionFunction.count 4 1 (CSP.weightBoolean 3 (coloringWeight 3))
      ((coloringInstance noisyEdgeG).expandBits 3) = 6 ∧
    ContractionPartitionFunction.count 2 1 (CSP.weightBoolean 2 (coloringWeight 2))
      ((coloringInstance triangleG).expandBits 2) = 0 := by
  have hle (q : ℕ) : ∀ R bs, bs.length ≤ 2 * CSP.bitWidth q →
      CSP.weightBoolean q (coloringWeight q) R bs ≤ 1 :=
    CSP.weightBoolean_le fun R w _ => by
      cases R with
      | false => simp [coloringWeight]
      | true =>
        rcases w with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩ <;> simp [coloringWeight]
        split_ifs <;> omega
  refine ⟨?_, ?_⟩
  · rw [count_eq (fun R bs hbs => hle 3 R bs (hbs.trans (by decide))) (by decide)]
    decide
  · rw [count_eq (fun R bs hbs => hle 2 R bs (hbs.trans (by decide))) (by decide)]
    decide

end ContractionFiniteCSP

end CslibFrontierTests.ContractionPartitionFunction
