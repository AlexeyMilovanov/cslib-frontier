/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.DataStructure.SplayTree.Deque.Lifetime
import CslibFrontier.DataStructure.SplayTree.Deque.PhysicalLift
import CslibFrontier.DataStructure.SplayTree.Deque.PhysicalRecords
import CslibFrontier.DataStructure.SplayTree.Deque.SplayExecution
import CslibFrontier.DataStructure.SplayTree.Deque.Greedy
import Mathlib.Data.Finset.Sort

/-!
# Concrete witnesses for Splay and Geometric Greedy deque bounds

This test module provides concrete computed witnesses verifying:
* `pattern24315` evaluation by `decide`;
* `dequeStep` agreement with `SplayTree.splayMin` and `SplayTree.splayMax` on concrete trees;
* `Legal` push/pop sequence `dequeCost` and `dequeRotations` (and keyed variants) by `rfl`;
* concrete `Physical.Legal` and computable `Greedy.dequeCost` through `Greedy.treeHistory` on a
  right-chain BST (`0 → 1 → 2`) with deletion and reinsertion recovering non-singleton push
  touches despite `¬ Physical.Survives` on the pushed key.
-/

set_option linter.privateModule false

namespace Cslib.DataStructure.SplayTree.Deque.Tests

open Cslib.DataStructure.SplayTree.Geometry

/-- Concrete 5-node right-skewed shape tree for deque execution tests. -/
private def sampleShape : BinaryTree Unit :=
  .node () .nil (.node () .nil (.node () .nil (.node () .nil (.node () .nil .nil))))

/-- Concrete 5-node ordered tree on `ℕ` (`0 < 1 < 2 < 3 < 4`) leaning left for `splayMin`. -/
private def sampleLeftTree : BinaryTree ℕ :=
  .node 4 (.node 3 (.node 2 (.node 1 (.node 0 .nil .nil) .nil) .nil) .nil) .nil

/-- Concrete 5-node ordered tree on `ℕ` leaning right for `splayMax`. -/
private def sampleRightTree : BinaryTree ℕ :=
  .node 0 .nil (.node 1 .nil (.node 2 .nil (.node 3 .nil (.node 4 .nil .nil))))

/-- Concrete legal `DequeOp` sequence mixing pushes and pops at both ends. -/
private def sampleOps : List DequeOp :=
  [.pushMin, .popMin, .pushMax, .popMax, .popMin, .popMax, .pushMin, .popMin]

/-- Concrete full initial key set `Finset.univ : Finset (Fin 3)` for Greedy deque tests. -/
private def sampleInitSet : Finset (Fin 3) := Finset.univ

/-- Concrete full right-chain BST `0 → 1 → 2` on `Fin 3`. -/
private def sampleInitTree : BinaryTree (Fin 3) :=
  .node 0 .nil (.node 1 .nil (.node 2 .nil .nil))

/-- Concrete keyed deque sequence popping both extremes and reinserting key `0`. -/
private def sampleGreedyOps : List (KeyedOp (Fin 3)) :=
  [ ⟨.popMin, 0⟩
  , ⟨.popMax, 2⟩
  , ⟨.pushMin, 0⟩
  ]

private theorem sampleTreeHistory_eq :
    Greedy.treeHistory sampleInitSet sampleInitTree = initialStack sampleInitTree := by
  let f := sampleInitSet.orderEmbOfFin rfl
  have hord : ∀ x : Fin sampleInitSet.card, f x = x := fun x =>
    congrFun (Finset.orderEmbOfFin_unique rfl (fun y => Finset.mem_univ y) strictMono_id).symm x
  simp only [Greedy.treeHistory, f, hord]
  exact Finset.image_id

private instance instDecidableAllowedFin {n : ℕ} (s : Finset (Fin n)) (o : KeyedOp (Fin n)) :
    Decidable (o.Allowed s) :=
  decidable_of_iff
    ((o.key ∈ s ↔ o.op.isPush = false) ∧
      (o.op.isMin = true → ∀ z ∈ o.live s, o.key ≤ z) ∧
      (o.op.isMin = false → ∀ z ∈ o.live s, z ≤ o.key))
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

private def decidableLegalFin {n : ℕ} :
    ∀ (s : Finset (Fin n)) (ops : List (KeyedOp (Fin n))), Decidable (Physical.Legal s ops)
  | _, [] => isTrue trivial
  | s, o :: ops =>
    let _ := decidableLegalFin (o.next s) ops
    inferInstanceAs (Decidable (o.Allowed s ∧ Physical.Legal (o.next s) ops))

private instance instDecidableLegalFin {n : ℕ} (s : Finset (Fin n))
    (ops : List (KeyedOp (Fin n))) : Decidable (Physical.Legal s ops) :=
  decidableLegalFin s ops

/-! ### `pattern24315` concrete evaluation -/

example : [0, 1, 2, 3, 4].map pattern24315 = [1, 3, 2, 0, 4] := by
  decide

/-! ### `dequeStep` rotation counts and resulting tree shapes -/

example :
    dequeStep .popMin 0 sampleLeftTree =
      ⟨.node 3 (.node 1 .nil (.node 2 .nil .nil)) (.node 4 .nil .nil), 4⟩ ∧
    dequeStep .popMax 0 sampleRightTree =
      ⟨.node 1 (.node 0 .nil .nil) (.node 3 (.node 2 .nil .nil) .nil), 4⟩ :=
  ⟨rfl, rfl⟩

/-! ### Concrete `Legal`, `dequeCost`, and `dequeRotations` -/

example : Legal sampleShape.numNodes sampleOps := by
  simp [sampleShape, sampleOps, Legal, DequeOp.isPush, DequeOp.nextCount]

example :
    dequeRotations sampleShape sampleOps = 3 ∧
    dequeCost sampleShape sampleOps = 11 ∧
    keyedDequeRotations sampleRightTree (sampleOps.map fun op => ⟨op, 99⟩) = 3 ∧
    keyedDequeCost sampleRightTree (sampleOps.map fun op => ⟨op, 99⟩) = 11 ∧
    keyedDequeRotations sampleLeftTree (sampleOps.map fun op => ⟨op, 99⟩) = 5 ∧
    keyedDequeCost sampleLeftTree (sampleOps.map fun op => ⟨op, 99⟩) = 13 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Concrete keyed Greedy deque through `Greedy.treeHistory` -/

example :
    initialStack sampleInitTree =
      {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (2, -2)} := by
  decide

example : Physical.Legal sampleInitSet sampleGreedyOps := by
  decide

example :
    Greedy.touches sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps ⟨0, by decide⟩ = {0} ∧
    Greedy.touches sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps ⟨1, by decide⟩ = {1, 2} ∧
    Greedy.touches sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps ⟨2, by decide⟩ = {0, 1} ∧
    Greedy.dequeCost sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps = 5 := by
  rw [sampleTreeHistory_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

example :
    historyRectangleEmpty (Greedy.past sampleInitSet (initialStack sampleInitTree)
      sampleGreedyOps 2) 3 0 1 2 ∧
    Physical.Survives sampleInitSet sampleGreedyOps 1 2 2 ∧
    ¬ Physical.Survives sampleInitSet sampleGreedyOps 0 2 2 ∧
    1 ∈ Greedy.touches sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps ⟨2, by decide⟩ := by
  rw [sampleTreeHistory_eq]
  decide

/-! ### Ordinary-import checks for `Physical.Lift.label` and `height_core` (`#14149`) -/

example {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))} {u : Finset ℤ}
    {rs : List LifetimeRow} (L : Physical.Lift s ops u rs)
    (i : Fin rs.length) (x : L.activeKeys i) (y : Physical.before s ops i)
    {X : Fin rs.length → Finset (Fin n)} (hX : ∀ k, X k ⊆ L.activeKeys k)
    (hraw : ∀ k, (L.atOp k).key ∈ X k) {z : Fin rs.length}
    (hz : L.labeled.dateColumns.address z = coreAddress rs (L.same.stateEquiv i y).val) :
    ((rs.map LifetimeRow.cmd)[i.val]'(by simp)).live
      (Physical.before u (rs.map LifetimeRow.cmd) i) = rs[i].live ∧
    (L.label i x).val = ((L.same.rowEquiv i (L.length_eq.symm ▸ i.isLt)) x).val ∧
    L.column i x = (L.labeled.rowEncoding i).column (L.label i x).val ∧
    (L.label i ⟨(L.atOp i).key, Finset.mem_insert_self ..⟩).val = rs[i].key ∧
    (L.same.stateEquiv i y).val =
      (L.label i ⟨y.val, Finset.mem_insert_of_mem y.property⟩).val ∧
    colHeightBelow (L.grid X hX) z (Physical.Lift.time i) =
      colHeightBelow (Physical.Lift.physicalGrid X) y.val (Physical.Lift.time i) :=
  ⟨L.targetLive i, by dsimp only [Physical.Lift.label]; rfl, rfl,
    L.label_endpoint i, L.label_before i y, L.height_core hX hraw i y hz⟩

end Cslib.DataStructure.SplayTree.Deque.Tests
