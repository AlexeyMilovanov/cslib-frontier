/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.SpernerHardness
import CslibFrontier.Foundations.Combinatorics.Sperner.Kuhn
import CslibFrontier.Foundations.Combinatorics.Sperner.Simplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Tests for Sperner's lemma (2D grid, Kuhn hypergrid, simplex) and `2D-SPERNER`

Boundary witnesses, `encSperner2D` wire-layout guard, door paths, boundary-condition
counterexamples, Kuhn/Freudenthal triangulation counts across dimensions `0` to `3`, and
classical simplex Sperner checks in barycentric coordinates.
-/

namespace CslibFrontierTests.Sperner

section Grid2DAndCircuit

open Cslib Cslib.Sperner Cslib.Sperner.GridTriangle Cslib.Circuits.Boolean Cslib.Complexity
  Turing.MultiTapeTM

private def c3 (p : ℕ × ℕ) : Fin 3 :=
  if p = (1, 1) then 0 else if p = (1, 2) ∨ p = (2, 1) then 1 else if p = (2, 2) then 2
  else boundaryColor p

private def c2 (p : ℕ × ℕ) : Fin 3 := if p = (1, 1) then 1 else boundaryColor p

private def stripes (p : ℕ × ℕ) : Fin 3 := if p.2 = 0 then 2 else if p.2 = 1 then 1 else 0

private def firstBit : CircuitCode := ([], [0])
private def caseTwo : CircuitCode := ([(.not, [0])], [2, 2, 0])

-- Wire-layout preservation: `encSperner2D` matches `encProd encUnary encCode`.
example (inst : Sperner2DInstance) :
    encSperner2D inst = encProd encUnary encCode (inst.gridExp, inst.circuit) := rfl

-- 2D Sperner counts, door paths, `stripes` counterexample, and circuit `2D-SPERNER` checks.
example :
    ((triangles 3 3).filter (Trichromatic c3)).card = 7 ∧
    Trichromatic c3 start ∧ next c3 3 3 start = start ∧
    next c2 2 2 start = ⟨true, 0, 0⟩ ∧ next c2 2 2 ⟨true, 0, 0⟩ = ⟨false, 1, 0⟩ ∧
    prev c2 2 2 ⟨false, 1, 0⟩ = ⟨true, 0, 0⟩ ∧ next c2 2 2 ⟨false, 1, 0⟩ = ⟨false, 1, 0⟩ ∧
    ¬Trichromatic c2 start ∧ Trichromatic c2 ⟨false, 1, 0⟩ ∧
    ((triangles 2 2).filter (Trichromatic stripes)).card = 0 ∧
    Sperner2D { gridExp := 0, circuit := firstBit } [false] ∧
    Sperner2D ⟨1, firstBit⟩ [false, true, false] ∧
    ¬Sperner2D ⟨1, firstBit⟩ [false, false, false] ∧
    Sperner2D.succ (⟨1, firstBit⟩, [false, false, false]) = [true, false, false] ∧
    Sperner2D.succ (⟨1, firstBit⟩, [true, false, false]) = [false, true, false] ∧
    Sperner2D.color ⟨1, caseTwo⟩ (1, 1) = 2 ∧
    Sperner2D ⟨1, caseTwo⟩ [true, false, true] ∧
    ¬Sperner2D ⟨1, caseTwo⟩ [false, true, false] ∧
    ¬Sperner2D ⟨1, firstBit⟩ [true, true] := by
  decide

example : ¬IsSpernerColoring 2 stripes := fun h =>
  absurd (h 2 1 le_rfl (by decide) (.inr (.inr (.inl rfl)))) (by decide)

-- Concrete 1-bit `endOfLineRel` and 0-bit `EndOfLine` checks.
example :
    endOfLineRel (fun _ : Bool => 1) (fun _ => [false]) (fun _ => [true]) false [true] ∧
    ¬endOfLineRel (fun _ : Bool => 1) (fun _ => [false]) (fun _ => [true]) false [false] ∧
    EndOfLine (0, ([], []), ([], [])) [] := by
  unfold EndOfLine endOfLineRel hasIn hasOut zeroVertex
  decide

end Grid2DAndCircuit

section KuhnHypergrid

open Cslib Cslib.Sperner Cslib.Sperner.KuhnSimplex Finset

private def c1 (p : Fin 1 → ℕ) : Fin 2 := if p 0 % 2 = 0 then 1 else 0

private def cg (p : Fin 2 → ℕ) : Fin 3 :=
  if p 0 = 0 ∧ p 1 = 1 then 2 else hypergridBoundaryColor p

-- Kuhn simplex counts, facet adjacency, dims 0..3 panchromatic counts, and constant counterexample.
example :
    #(kuhnSimplices 2 ![3, 3]) = 18 ∧
    #(kuhnSimplices 3 ![1, 1, 1]) = 6 ∧
    across (⟨![0, 0], 1⟩ : KuhnSimplex 2) 1 = ⟨![0, 0], Equiv.swap 0 1⟩ ∧
    across (across (⟨![0, 0], 1⟩ : KuhnSimplex 2) 1) (mate 1) = ⟨![0, 0], 1⟩ ∧
    (across (⟨![1, 0], 1⟩ : KuhnSimplex 2) 0).base = ![0, 0] ∧
    #{s ∈ kuhnSimplices 1 ![3] | IsPanchromatic c1 s} = 3 ∧
    #{s ∈ kuhnSimplices 2 ![3, 3] | IsPanchromatic (fun p => c3 (p 0, p 1)) s} = 7 ∧
    #{s ∈ kuhnSimplices 2 ![2, 2] | IsPanchromatic cg s} = 1 ∧
    #{s ∈ kuhnSimplices 2 ![2, 2] | IsPanchromatic (fun _ => (0 : Fin 3)) s} = 0 ∧
    #{s ∈ kuhnSimplices 0 ![] | IsPanchromatic (fun _ => (0 : Fin 1)) s} = 1 ∧
    #{s ∈ kuhnSimplices 3 ![2, 2, 2] | IsPanchromatic hypergridBoundaryColor s} = 1 := by
  decide

-- Separating `IsHypergridSperner` from `IsValidColoring`, and boundary-condition necessity.
example : IsHypergridSperner ![2, 2] cg ∧ ¬IsValidColoring ![2, 2] cg ∧
    ¬IsHypergridSperner ![2, 2] (fun _ => (0 : Fin 3)) := by
  refine ⟨?_, fun h => ?_, fun h =>
    absurd ((h ![0, 0] (by intro i; fin_cases i <;> decide) 0).1 rfl) (by decide)⟩
  · intro p hp i
    obtain ⟨a, b, rfl⟩ : ∃ a b, p = ![a, b] := ⟨p 0, p 1, by ext j; fin_cases j <;> rfl⟩
    have ha := hp 0; have hb := hp 1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb
    interval_cases a <;> interval_cases b <;> fin_cases i <;> decide
  · have := h ![0, 1] (by intro i; fin_cases i <;> decide) ⟨0, .inl rfl⟩
    revert this; decide

end KuhnHypergrid

section SimplexSperner

open Cslib.Sperner

private def cSimplex0 (_v : Fin 1 → ℕ) : Fin 1 := 0

private lemma cSimplex0_isSperner : Simplex.IsSpernerColoring 0 2 cSimplex0 := by
  intro v hsum
  change ∑ i : Fin 1, v i = 2 at hsum
  rw [Fin.sum_univ_one] at hsum
  dsimp only [cSimplex0]
  omega

private def cSimplex2 (v : Fin 3 → ℕ) : Fin 3 :=
  if v 0 ≠ 0 then 0 else if v 1 ≠ 0 then 1 else 2

private lemma cSimplex2_isSperner : Simplex.IsSpernerColoring 2 2 cSimplex2 := by
  intro v hsum
  change ∑ i : Fin 3, v i = 2 at hsum
  rw [Fin.sum_univ_three] at hsum
  dsimp only [cSimplex2]
  split_ifs <;> omega

private def σSimplex2 : Simplex.KuhnSimplex 2 2 :=
  ⟨![0, 0], Equiv.swap 0 1,
    fun a b _ => by fin_cases a <;> fin_cases b <;> decide,
    fun j => by fin_cases j <;> decide,
    fun j hj _ => by
      obtain rfl : j = 0 := by omega
      have h1 : (⟨0 + 1, hj⟩ : Fin 2) = 1 := rfl
      have h0 : (⟨0, Nat.lt_of_succ_lt hj⟩ : Fin 2) = 0 := rfl
      rw [h1, h0]
      decide⟩

private lemma σSimplex2_vertex (k : Fin 3) :
    σSimplex2.vertex k = ![![0, 0, 2], ![0, 1, 1], ![1, 0, 1]] k := by
  rw [Simplex.KuhnSimplex.vertex_eq]
  ext i
  fin_cases i
  · change Simplex.cumToBary 2 (σSimplex2.cumVertex k) 0 = _
    rw [Simplex.cumToBary_zero, Simplex.KuhnSimplex.cumVertex_apply]
    fin_cases k <;> decide
  · change Simplex.cumToBary 2 (σSimplex2.cumVertex k) (0 : Fin 1).succ.castSucc = _
    rw [Simplex.cumToBary_succ_castSucc, Simplex.KuhnSimplex.cumVertex_apply,
      Simplex.KuhnSimplex.cumVertex_apply]
    fin_cases k <;> decide
  · change Simplex.cumToBary 2 (σSimplex2.cumVertex k) (Fin.last 2) = _
    rw [Simplex.cumToBary_last, Simplex.KuhnSimplex.cumVertex_apply]
    fin_cases k <;> decide

-- Concrete simplex checks: rainbow witness, `vertex_diff_le_one`, parity, and boundary sharpness.
example :
    σSimplex2.IsRainbow cSimplex2 ∧
    σSimplex2.vertex 0 2 = 2 ∧ σSimplex2.vertex 1 1 = 1 ∧ σSimplex2.vertex 2 0 = 1 ∧
    |((σSimplex2.vertex 0 2 : ℤ) - (σSimplex2.vertex 2 2 : ℤ))| ≤ 1 := by
  have hcol : ∀ k : Fin 3, cSimplex2 (σSimplex2.vertex k) = ![2, 1, 0] k := fun k => by
    rw [σSimplex2_vertex]
    fin_cases k <;> decide
  refine ⟨?_, ?_, ?_, ?_, σSimplex2.vertex_diff_le_one 0 2 2⟩
  · simp only [Simplex.KuhnSimplex.IsRainbow, hcol]
    decide
  · simp only [σSimplex2_vertex]; decide
  · simp only [σSimplex2_vertex]; decide
  · simp only [σSimplex2_vertex]; decide

example :
    Odd ((Simplex.allKuhnSimplices 0 2).filter (Simplex.KuhnSimplex.IsRainbow cSimplex0)).card ∧
    Odd ((Simplex.allKuhnSimplices 2 2).filter (Simplex.KuhnSimplex.IsRainbow cSimplex2)).card ∧
    (∃ σ : Simplex.KuhnSimplex 2 2, σ.IsRainbow cSimplex2) :=
  ⟨Simplex.odd_card_isRainbow 0 cSimplex0 cSimplex0_isSperner,
    Simplex.odd_card_isRainbow 2 cSimplex2 cSimplex2_isSperner,
    Simplex.exists_isRainbow 2 cSimplex2 cSimplex2_isSperner⟩

-- Non-Sperner counterexample and automatic `1 ≤ N` enforcement (`N = 0` admits no Sperner
-- coloring, so `IsSpernerColoring d N c` implies `0 < N` via `IsSpernerColoring.pos`).
example (d : ℕ) (c : (Fin (d + 1) → ℕ) → Fin (d + 1)) :
    ¬Simplex.IsSpernerColoring d 0 c :=
  fun h => Nat.lt_irrefl 0 h.pos

example : ¬Simplex.IsSpernerColoring 1 2 (fun _ => 0) :=
  fun h => absurd (h ![0, 2] (by decide)) (by decide)

end SimplexSperner

end CslibFrontierTests.Sperner
