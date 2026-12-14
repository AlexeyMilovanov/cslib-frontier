/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Binarize
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryWeights
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Constraint

/-!
# Tests for explicit, direct, binarized, and binary-weight tensor networks

Hand-checked contractions, boundary cases (precision zero, out-of-range ports, short tables,
zero-edge networks, unused binary codewords, non-rows-first bipartitions), constraint-network
counting, and non-vacuity of the binary-weight resource bound.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Frontier.TensorNetwork

open Cslib.Circuits.Frontier

/-! ### Explicit networks and subdivision -/

private def parallel : ExplicitTensorNetwork ℤ :=
  ⟨2, [([0, 1], [1, 2, 3, 4]), ([0, 1], [5, 6, 7, 8])]⟩

example : parallel.contraction = 70 ∧ parallel.maxDegree = 2 ∧ parallel.tableLength = 8 := by
  decide

private def eqTable : List (ZMod 8) := [1, 0, 0, 1]
private def neTable : List (ZMod 8) := [0, 1, 1, 0]

private def cycle (t : List (ZMod 8)) : ExplicitTensorNetwork (ZMod 8) :=
  ⟨4, [([3, 0], eqTable), ([0, 1], eqTable), ([1, 2], eqTable), ([2, 3], t)]⟩

example : (cycle eqTable).contraction = 2 ∧ (cycle neTable).contraction = 0 := by decide

private def parallelTable (v : Fin 2) (x : Fin 2 → Bool) : ℤ :=
  [[1, 2, 3, 4], [5, 6, 7, 8]][v]!.getD (Cslib.BitString.lsbValue [x 0, x 1]) 0

private def parallelNetwork : TensorNetwork ℤ Bool (Fin 2) (Fin 2) where
  src _ := 0
  tgt _ := 1
  tensor := parallelTable
  tensor_congr v x y h := by
    have hxy : x = y := funext fun e => h e (by fin_cases v <;> simp)
    rw [hxy]

example : parallelNetwork.contraction = 70 := by
  rw [← parallelNetwork.contraction_toExplicit (Equiv.refl _) (Equiv.refl _)]
  decide

example : parallelNetwork.subdivide.contraction = 70 ∧ parallelNetwork.subdivide.IsBipartite ∧
    parallelNetwork.subdivide.MaxDegreeLE 2 := by
  refine ⟨?_, parallelNetwork.isBipartite_subdivide,
    parallelNetwork.maxDegreeLE_subdivide (fun e => by simp [parallelNetwork])
      (fun v => (Set.ncard_le_card _).trans (by simp)) le_rfl⟩
  rw [TensorNetwork.contraction_subdivide,
    ← parallelNetwork.contraction_toExplicit (Equiv.refl _) (Equiv.refl _)]
  decide

example : parallel.IsRowsFirstBipartite 1 ∧ ¬ parallel.IsRowsFirstBipartite 2 ∧
    ¬ (cycle eqTable).IsRowsFirstBipartite 2 ∧
    ¬ DescribedNetwork.IsRowsFirstBipartite
      (⟨1, [([0], [1, 1]), ([0, 5], [1, 1, 1, 1])]⟩ : ExplicitTensorNetwork ℕ) 1 := by
  decide

example : (parallelNetwork.subdivide.toExplicit finSumFinEquiv finSumFinEquiv).IsRowsFirstBipartite
      2 ∧ (parallelNetwork.subdivide.toExplicit finSumFinEquiv finSumFinEquiv).maxDegree = 2 := by
  decide

private def agree : Network Bool Empty (Fin 2) (Fin 2) where
  src _ := 0
  tgt _ := 1
  site := Empty.elim
  Constraint _ _ α := α 0 = α 1
  constraint_congr v _ _ α β _ h hα := by
    have h' : ∀ e, α e = β e := fun e => h e (by fin_cases v <;> simp)
    rw [← h' 0, ← h' 1]
    exact hα

example : (agree.toTensorNetwork ℕ Empty.elim).contraction = 2 := by
  rw [Network.contraction_toTensorNetwork, Nat.cast_id]
  have hsat : {α | agree.Satisfies Empty.elim α} = {fun _ => false, fun _ => true} := by
    ext α
    simp only [Network.Satisfies, agree, Set.mem_ofPred_eq, forall_const, Set.mem_insert_iff,
      Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two]
    cases α 0 <;> cases α 1 <;> simp
  rw [hsat, Set.ncard_pair (fun h => Bool.false_ne_true (congrFun h 0))]

/-! ### Direct summation boundaries -/

private def directPath : ExplicitTensorNetwork ℕ :=
  ⟨2, [([0, 1], [1, 2, 3, 4]), ([0], [5, 7])]⟩

private def ragged : ExplicitTensorNetwork ℕ :=
  ⟨1, [([5], [3, 4]), ([0], [3])]⟩

private def noEdges : ExplicitTensorNetwork ℕ :=
  ⟨0, [([], [6]), ([], [7])]⟩

example : directPath.contraction = 62 ∧
    ExplicitTensorNetwork.directContraction ⟨4, 1, directPath⟩ = 14 ∧
    ExplicitTensorNetwork.directContraction ⟨6, 1, directPath⟩ = 62 ∧
    ExplicitTensorNetwork.directContraction ⟨0, 1, directPath⟩ = 0 ∧
    ExplicitTensorNetwork.directContraction ⟨4, 0, directPath⟩ =
      ExplicitTensorNetwork.directContraction ⟨4, 2, directPath⟩ ∧
    ragged.contraction = 9 ∧ ExplicitTensorNetwork.directContraction ⟨10, 0, ragged⟩ = 9 ∧
    ExplicitTensorNetwork.directContraction ⟨5, 0, noEdges⟩ = 42 % 32 := by
  decide

-- `encContractionInput`, `encBinaryInput`, `encSumParams`, `encSumState`, and `encWeightInput`
-- preserve the exact bitstrings of the former tuple encodings.
example (x : ExplicitTensorNetwork.ContractionInput) :
    ExplicitTensorNetwork.encContractionInput x =
      Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
          ExplicitTensorNetwork.encExplicitNetwork)
        (x.precision, x.rows, x.network) := rfl

example (x : ExplicitTensorNetwork.ContractionInput) :
    ExplicitTensorNetwork.encBinaryInput x =
      Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
          ExplicitTensorNetwork.encExplicitNetwork)
        (x.precision, x.rows, x.network) := rfl

example (p : ExplicitTensorNetwork.SumParams) :
    ExplicitTensorNetwork.encSumParams p =
      Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        ExplicitTensorNetwork.encExplicitNetwork
        (p.precision, p.network) := rfl

example (s : ExplicitTensorNetwork.SumState) :
    ExplicitTensorNetwork.encSumState s =
      Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          ExplicitTensorNetwork.encExplicitNetwork)
        Turing.MultiTapeTM.encNat
        ((s.params.precision, s.params.network), s.acc) := rfl

example (q : ExplicitTensorNetwork.SumParams × List Bool) :
    ExplicitTensorNetwork.encWeightInput q =
      Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          ExplicitTensorNetwork.encExplicitNetwork)
        Turing.MultiTapeTM.encBits
        ((q.1.precision, q.1.network), q.2) := rfl

-- Executable checks on `capPrecision` and `sumStep`.
example :
    (ExplicitTensorNetwork.capPrecision ⟨1000, 1, directPath⟩).precision =
      (ExplicitTensorNetwork.encExplicitNetwork directPath).length ∧
    (ExplicitTensorNetwork.capPrecision ⟨4, 1, directPath⟩).precision = 4 ∧
    (ExplicitTensorNetwork.sumStep ⟨⟨2, [true, false]⟩, ⟨⟨4, directPath⟩, 3⟩⟩).acc = 1 := by
  decide

/-! ### Binarization -/

private def ternary : TensorNetwork ℕ (Fin 3) (Fin 2) Unit where
  src _ := 0
  tgt _ := 1
  tensor v x := ![![1, 2, 3], ![4, 5, 6]] v (x ())
  tensor_congr v x y h := by rw [h () (by fin_cases v <;> simp)]

private def code (u : Fin 3) : Fin 2 → Bool :=
  ![u.val.testBit 0, u.val.testBit 1]

private theorem code_injective : Function.Injective code := by decide

example : (ternary.binarize code).contraction = 32 := by
  rw [TensorNetwork.contraction_binarize _ code_injective]
  decide

example : (ternary.binarize code).tensor 0 (fun _ => true) = 0 := by
  have : TensorNetwork.bitsOn (fun _ : Unit × Fin 2 => true) () ∉ Set.range code := by
    rintro ⟨u, hu⟩
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    revert h0 h1
    fin_cases u <;> decide
  simp only [TensorNetwork.binarize]
  exact ite_eq_right fun h => this (h () (Or.inl rfl))

example : (ternary.binarize code).tensor 1 (fun p => p.2 = 1) = 6 := by
  have hword : TensorNetwork.bitsOn (fun p : Unit × Fin 2 => decide (p.2 = 1)) () = code 2 := by
    funext j; fin_cases j <;> rfl
  have hdec : Function.invFun code (code 2) = 2 :=
    Function.leftInverse_invFun code_injective 2
  simp only [TensorNetwork.binarize]
  rw [ite_eq_left fun e _ => ⟨2, by cases e; exact hword.symm⟩]
  simp only [ternary, hword, hdec]
  rfl

example : (ternary.binarize code).MaxDegreeLE 2 ∧ (ternary.binarize code).IsBipartite := by
  refine ⟨ternary.maxDegreeLE_binarize code (d := 1) fun v => (Set.ncard_le_card _).trans (by simp),
    ternary.isBipartite_binarize code ⟨fun v => v = 0, fun _ => by simp [ternary]⟩⟩

/-! ### Binary digits and binary weights -/

private def weightedPair : ExplicitTensorNetwork ℕ :=
  ⟨1, [([0], [3, 5]), ([0], [7, 11])]⟩

private def weighted : ExplicitTensorNetwork ℕ :=
  ⟨2, [([0, 1], [2 ^ 32, 0, 3, 5]), ([0, 1], [1, 1, 1, 1])]⟩

example : ExplicitTensorNetwork.binaryEntry [13] [] = [1, 0, 1, 1] ∧
    ExplicitTensorNetwork.binaryEntry [] [true] = [] ∧
    weightedPair.contraction = 76 ∧
    weightedPair.binaryDegreeBound 4 = 6 ∧ weightedPair.binaryPrecision 4 = 8 ∧
    ExplicitTensorNetwork.tablePopcount [] = 0 ∧
    ExplicitTensorNetwork.tablePopcount [0] = 0 ∧
    ExplicitTensorNetwork.tablePopcount [2 ^ 32, 1] = 1 ∧
    weightedPair.localPrecision = 5 ∧ weighted.localPrecision = 4 := by
  decide

example : Polynomial.evalCoeffList 2 (weightedPair.truncContraction
    ExplicitTensorNetwork.binaryEntry 8 7) = 76 := by
  calc _ = weightedPair.contraction :=
      ExplicitTensorNetwork.evalCoeffList_truncContraction_binaryEntry (B := 4) (by decide)
    _ = 76 := by decide

-- Non-vacuity of the binary-weight resource bound on a rows-first instance with large entries.
example : ∃ K : ℕ,
    (BinaryWeights.certificate 2).time (1, weighted) ≤
        K * ((BinaryWeights.encInput (1, weighted)).length + 1) ^ K *
          2 ^ (K * 2 / Nat.sqrt (Nat.log 2 2)) ∧
      (BinaryWeights.certificate 2).space (1, weighted) ≤
        K * ((BinaryWeights.encInput (1, weighted)).length + 1) ^ K := by
  obtain ⟨K, hK⟩ := BinaryWeights.certificate_bound 2 1 100 2
  exact ⟨K, hK 1 weighted (by decide) (by decide) (by decide) (by decide) (by decide)⟩

-- Empty networks retain exact correctness without structural premises.
example : Polynomial.evalCoeffList 2
    ((⟨0, []⟩ : ExplicitTensorNetwork ℕ).truncContraction ExplicitTensorNetwork.binaryEntry
      (ExplicitTensorNetwork.binaryPrecision 1 ⟨0, []⟩)
      (ExplicitTensorNetwork.binaryDegreeBound 1 ⟨0, []⟩ + 1)) = 1 := by
  rw [ExplicitTensorNetwork.evalCoeffList_truncContraction_binaryEntry
    (by simp : ∀ v ∈ ([] : List (List ℕ × List ℕ)), ∀ n ∈ v.2, n.size ≤ 1)]
  simp [ExplicitTensorNetwork.contraction]

end CslibFrontierTests.Computability.Circuit.Frontier.TensorNetwork
