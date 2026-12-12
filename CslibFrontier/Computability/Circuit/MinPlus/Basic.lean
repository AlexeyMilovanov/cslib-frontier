/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Pi
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Complexity
public import Cslib.Computability.Circuit.Program
public import Cslib.Computability.Circuit.Signature
public import Cslib.Computability.Circuit.Simulation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.Circuit.CriticalPath
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tropical `(min, +)` straight-line programs and syntactic linear-form semantics

This module instantiates the canonical `Cslib.Circuits` straight-line program and circuit framework
with the tropical `(min, +)` basis over `ℝ` (arbitrary real constants, binary `+`, and binary
`min`), following [Kerr1970].

1. **Basis and gate costs (`Cslib.Circuits.MinPlus`):**
   * `Op`, `signature`, and `interpretation`: real constants (`0`-ary), binary addition (`+`), and
     binary minimum (`min`).
   * `addCost`, `minCost`: operation cost functions for counting addition and minimum gates via
     upstream `Cslib.Circuits.Program.cost`.
2. **Tropical matrix multiplication and exact upper bound:**
   * `inputA`, `inputB`, `mkMatMulInput`, and `minPlusMatMulFn m p q hp`: the
     `m × p × q` `(min, +)` product `(A ⊗ B)_{i, j} = min_k (A_{i, k} + B_{k, j})` for `0 < p`
     (with outputs indexed directly by `finProdFinEquiv (i, j)`).
   * `minPlusMatMulCircuit`: explicit naive circuit computing `minPlusMatMulFn m p q hp` with
     exactly `m * p * q` addition gates (`minPlusMatMulCircuit_addCost`), `m * q * (p - 1)`
     minimum gates (`minPlusMatMulCircuit_minCost`), and total size `m * q * (2 * p - 1)`
     (`minPlusMatMulCircuit_size`, `ecomplexity_minPlusMatMulFn_le`).
3. **Syntactic linear-form semantics (`LinearForm`, `formsInterpretation`, `wireForms`):**
   * Every wire evaluates to the minimum of a finite nonempty set of affine linear forms with
     natural-number variable coefficients (`trace_eq_inf'_wireForms`), proved via a
     `Cslib.Circuits.Homomorphism` into `interpretation`.
   * `ConstReaches`: additive-constant reachability along `min` gates and `+ const` gates,
     preserving linear-form coefficients up to an additive constant shift
     (`ConstReaches.exists_shift`).
   * **Single-point triple extraction (`mem_wireForms_triple_of_computes`)** and **master support
     criterion (`exists_pair_mem_support_of_mem_output_wireForms`)**, yielding the forbidden-form
     lemmas (`not_constForm_mem_output_wireForms`, `not_single_mem_output_wireForms`,
     `not_twoA_mem_output_wireForms`, `not_twoB_mem_output_wireForms`,
     `eq_of_triple_mem_output_wireForms`) toward Kerr's [Kerr1970] exact `m * p * q` addition-gate
     and `m * q * (p - 1)` minimum-gate lower bounds (the matching gate-count lower bounds
     themselves are not yet proved here and are tracked in issue #3076).

## Main definitions

* `Cslib.Circuits.MinPlus.Op`, `Cslib.Circuits.MinPlus.signature`,
  `Cslib.Circuits.MinPlus.interpretation`
* `Cslib.Circuits.MinPlus.addCost`, `Cslib.Circuits.MinPlus.minCost`
* `Cslib.Circuits.MinPlus.inputA`, `Cslib.Circuits.MinPlus.inputB`,
  `Cslib.Circuits.MinPlus.mkMatMulInput`, `Cslib.Circuits.MinPlus.minPlusMatMulFn`,
  `Cslib.Circuits.MinPlus.minSumCircuit`, `Cslib.Circuits.MinPlus.minPlusMatMulCircuit`
* `Cslib.Circuits.MinPlus.LinearForm`, `Cslib.Circuits.MinPlus.NonemptyForms`,
  `Cslib.Circuits.MinPlus.formsInterpretation`, `Cslib.Circuits.MinPlus.wireForms`,
  `Cslib.Circuits.MinPlus.ConstReaches`

## Main results

* `Cslib.Circuits.MinPlus.minPlusMatMulCircuit_size`,
  `Cslib.Circuits.MinPlus.minPlusMatMulCircuit_addCost`,
  `Cslib.Circuits.MinPlus.minPlusMatMulCircuit_minCost`,
  `Cslib.Circuits.MinPlus.minPlusMatMulCircuit_computes`,
  `Cslib.Circuits.MinPlus.ecomplexity_minPlusMatMulFn_le`
* `Cslib.Circuits.MinPlus.trace_eq_inf'_wireForms`,
  `Cslib.Circuits.MinPlus.ConstReaches.exists_shift`,
  `Cslib.Circuits.MinPlus.ConstReaches.trans`,
  `Cslib.Circuits.MinPlus.exists_pairBirthAddGate`,
  `Cslib.Circuits.MinPlus.mem_wireForms_finSum_of_eval_eq`,
  `Cslib.Circuits.MinPlus.mem_wireForms_pairForm_of_eval_eq`
* `Cslib.Circuits.MinPlus.mem_wireForms_triple_of_computes`,
  `Cslib.Circuits.MinPlus.exists_pair_mem_support_of_mem_output_wireForms`,
  `Cslib.Circuits.MinPlus.not_constForm_mem_output_wireForms`,
  `Cslib.Circuits.MinPlus.not_single_mem_output_wireForms`,
  `Cslib.Circuits.MinPlus.not_twoA_mem_output_wireForms`,
  `Cslib.Circuits.MinPlus.not_twoB_mem_output_wireForms`,
  `Cslib.Circuits.MinPlus.eq_of_triple_mem_output_wireForms`

## References

* [L. R. Kerr, *The Effect of Algebraic Structure on the Computational Complexity of Matrix
  Multiplication*][Kerr1970]
-/

public section

namespace Cslib.Circuits.MinPlus

open Finset

/-! ### Tropical `(min, +)` signature, interpretation, and gate counts -/

/-- Operations of the tropical `(min, +)` basis over `ℝ`. -/
inductive Op where
  /-- An arbitrary real constant. -/
  | const (c : ℝ)
  /-- Binary addition. -/
  | add
  /-- Binary minimum. -/
  | min

/-- The tropical `(min, +)` signature: real constants (`0`-ary), binary `+`, and binary `min`. -/
abbrev signature : Signature where
  Op := Op
  Arity
    | .const _ => 0
    | .add | .min => 2

/-- Standard real-valued interpretation of the tropical `(min, +)` basis. -/
@[expose] noncomputable def interpretation : Interpretation signature ℝ
  | .const c, _ => c
  | .add, args => args 0 + args 1
  | .min, args => min (args 0) (args 1)

@[simp]
theorem interpretation_const (c : ℝ) (args : Fin 0 → ℝ) :
    interpretation (.const c) args = c :=
  rfl

@[simp]
theorem interpretation_add (args : Fin 2 → ℝ) :
    interpretation .add args = args 0 + args 1 :=
  rfl

@[simp]
theorem interpretation_min (args : Fin 2 → ℝ) :
    interpretation .min args = min (args 0) (args 1) :=
  rfl

/-- Count binary addition gates, with constants and minimum gates free (for `Program.cost`). -/
@[expose] def addCost : Op → ℕ
  | .add => 1
  | _ => 0

@[simp] theorem addCost_add : addCost .add = 1 := rfl
@[simp] theorem addCost_min : addCost .min = 0 := rfl
@[simp] theorem addCost_const (c : ℝ) : addCost (.const c) = 0 := rfl

/-- Count binary minimum gates, with constants and addition gates free (for `Program.cost`). -/
@[expose] def minCost : Op → ℕ
  | .min => 1
  | _ => 0

@[simp] theorem minCost_min : minCost .min = 1 := rfl
@[simp] theorem minCost_add : minCost .add = 0 := rfl
@[simp] theorem minCost_const (c : ℝ) : minCost (.const c) = 0 := rfl

/-! ### Matrix multiplication indexing and `(min, +)` product -/

/-- Input wire index of matrix entry `A_{i, k}` in an `m × p × q` matrix product. -/
@[expose] def inputA (m p q : ℕ) (i : Fin m) (k : Fin p) : Fin (m * p + p * q) :=
  finSumFinEquiv (Sum.inl (finProdFinEquiv (i, k)))

/-- Input wire index of matrix entry `B_{k, j}` in an `m × p × q` matrix product. -/
@[expose] def inputB (m p q : ℕ) (k : Fin p) (j : Fin q) : Fin (m * p + p * q) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (k, j)))

theorem inputA_injective {m p q : ℕ} {i₁ i₂ : Fin m} {k₁ k₂ : Fin p}
    (h : inputA m p q i₁ k₁ = inputA m p q i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  have h1 := finSumFinEquiv.injective h
  have h2 := finProdFinEquiv.injective (Sum.inl.inj h1)
  exact Prod.mk.inj h2

theorem inputB_injective {m p q : ℕ} {k₁ k₂ : Fin p} {j₁ j₂ : Fin q}
    (h : inputB m p q k₁ j₁ = inputB m p q k₂ j₂) : k₁ = k₂ ∧ j₁ = j₂ := by
  have h1 := finSumFinEquiv.injective h
  have h2 := finProdFinEquiv.injective (Sum.inr.inj h1)
  exact Prod.mk.inj h2

theorem inputA_ne_inputB {m p q : ℕ} (i : Fin m) (k₁ k₂ : Fin p) (j : Fin q) :
    inputA m p q i k₁ ≠ inputB m p q k₂ j := by
  intro h
  have h1 := finSumFinEquiv.injective h
  cases h1

/-- Pack two matrices `A : Fin m → Fin p → α` and `B : Fin p → Fin q → α` into an input vector
`Fin (m * p + p * q) → α`. -/
@[expose] def mkMatMulInput {α : Type*} {m p q : ℕ}
    (A : Fin m → Fin p → α) (B : Fin p → Fin q → α) : Fin (m * p + p * q) → α := fun v =>
  match finSumFinEquiv.symm v with
  | Sum.inl idx => let (i, k) := finProdFinEquiv.symm idx; A i k
  | Sum.inr idx => let (k, j) := finProdFinEquiv.symm idx; B k j

@[simp]
theorem mkMatMulInput_inputA {α : Type*} {m p q : ℕ}
    (A : Fin m → Fin p → α) (B : Fin p → Fin q → α) (i : Fin m) (k : Fin p) :
    mkMatMulInput A B (inputA m p q i k) = A i k := by
  simp [mkMatMulInput, inputA]

@[simp]
theorem mkMatMulInput_inputB {α : Type*} {m p q : ℕ}
    (A : Fin m → Fin p → α) (B : Fin p → Fin q → α) (k : Fin p) (j : Fin q) :
    mkMatMulInput A B (inputB m p q k j) = B k j := by
  simp [mkMatMulInput, inputB]

/-- The `m × p × q` tropical matrix product `(A ⊗ B)_{i, j} = min_k (A_{i, k} + B_{k, j})`
for `0 < p`, with output entry `(i, j)` at wire `finProdFinEquiv (i, j)`. -/
@[expose] noncomputable def minPlusMatMulFn (m p q : ℕ) (hp : 0 < p) :
    (Fin (m * p + p * q) → ℝ) → Fin (m * q) → ℝ := fun x out =>
  let (i, j) := finProdFinEquiv.symm out
  (Finset.univ : Finset (Fin p)).inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    fun k => x (inputA m p q i k) + x (inputB m p q k j)

@[simp]
theorem minPlusMatMulFn_apply {m p q : ℕ} (hp : 0 < p) (x : Fin (m * p + p * q) → ℝ)
    (i : Fin m) (j : Fin q) :
    minPlusMatMulFn m p q hp x (finProdFinEquiv (i, j)) =
      (Finset.univ : Finset (Fin p)).inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
        fun k => x (inputA m p q i k) + x (inputB m p q k j) := by
  simp [minPlusMatMulFn]

theorem minPlusMatMulFn_le {m p q : ℕ} (hp : 0 < p) (x : Fin (m * p + p * q) → ℝ)
    (i : Fin m) (k : Fin p) (j : Fin q) :
    minPlusMatMulFn m p q hp x (finProdFinEquiv (i, j)) ≤
      x (inputA m p q i k) + x (inputB m p q k j) := by
  rw [minPlusMatMulFn_apply]
  exact Finset.inf'_le (fun r => x (inputA m p q i r) + x (inputB m p q r j)) (Finset.mem_univ k)

theorem le_minPlusMatMulFn {m p q : ℕ} (hp : 0 < p) (x : Fin (m * p + p * q) → ℝ)
    (i : Fin m) (j : Fin q) {y : ℝ}
    (h : ∀ k : Fin p, y ≤ x (inputA m p q i k) + x (inputB m p q k j)) :
    y ≤ minPlusMatMulFn m p q hp x (finProdFinEquiv (i, j)) := by
  rw [minPlusMatMulFn_apply]
  exact Finset.le_inf' _ _ fun k _ => h k

/-! ### Exact matching naive upper bound -/

/-- Build a single-output tropical circuit computing `min_{k < r + 1} (x (a k) + x (b k))` with
exactly `2 * r + 1` gates (`r + 1` addition gates and `r` minimum gates). -/
@[expose] def minSumCircuit {N : ℕ} :
    (r : ℕ) → (Fin (r + 1) → Fin N) → (Fin (r + 1) → Fin N) → Circuit signature N 1
  | 0, a, b =>
      { size := 1
        program := Program.empty.gate ⟨.add, ![.input (a 0), .input (b 0)]⟩
        outputs := fun _ => .gate ⟨0, by omega⟩ }
  | r + 1, a, b =>
      let prev := minSumCircuit r (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
      let p1 := prev.program.gate ⟨.add, ![.input (a (Fin.last (r + 1))),
        .input (b (Fin.last (r + 1)))]⟩
      let p2 := p1.gate ⟨.min, ![(prev.outputs 0).castSucc,
        .gate (Fin.last prev.size)]⟩
      { size := prev.size + 2
        program := p2
        outputs := fun _ => .gate (Fin.last (prev.size + 1)) }

private theorem minSumCircuit_size {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N) :
    (minSumCircuit r a b).size = 2 * r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [minSumCircuit, ih]
    omega

private theorem minSumCircuit_addCost {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N) :
    (minSumCircuit r a b).program.cost addCost = r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [minSumCircuit]
    rw [Program.cost_gate, Program.cost_gate, ih]
    simp

private theorem minSumCircuit_minCost {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N) :
    (minSumCircuit r a b).program.cost minCost = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [minSumCircuit]
    rw [Program.cost_gate, Program.cost_gate, ih]
    simp

private theorem minSumCircuit_eval {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N)
    (x : Fin N → ℝ) :
    (minSumCircuit r a b).eval interpretation x 0 =
      (Finset.univ : Finset (Fin (r + 1))).inf' ⟨0, Finset.mem_univ _⟩
        fun k => x (a k) + x (b k) := by
  induction r with
  | zero =>
    change (Program.empty.gate _).eval interpretation x (Fin.last 0) =
      (Finset.univ : Finset (Fin 1)).inf' ⟨0, Finset.mem_univ _⟩ fun k => x (a k) + x (b k)
    rw [Program.eval_gate_last]
    simp [Line.eval]
  | succ r ih =>
    let prev := minSumCircuit r (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
    have hprev : prev.eval interpretation x 0 =
        (Finset.univ : Finset (Fin (r + 1))).inf' ⟨0, Finset.mem_univ _⟩
          fun k => x (a k.castSucc) + x (b k.castSucc) :=
      ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
    have hcur : (minSumCircuit (r + 1) a b).eval interpretation x 0 =
        min (prev.eval interpretation x 0)
          (x (a (Fin.last (r + 1))) + x (b (Fin.last (r + 1)))) := by
      let addLine : Line signature N prev.size :=
        ⟨.add, ![.input (a (Fin.last (r + 1))), .input (b (Fin.last (r + 1)))]⟩
      let p1 := prev.program.gate addLine
      have htraceL : p1.trace interpretation x (prev.outputs 0).castSucc =
          prev.eval interpretation x 0 :=
        Program.trace_gate_castSucc prev.program addLine interpretation x (prev.outputs 0)
      have htraceR : p1.trace interpretation x (.gate (Fin.last prev.size)) =
          x (a (Fin.last (r + 1))) + x (b (Fin.last (r + 1))) := by
        simp [p1, addLine, Program.trace, Line.eval]
      change (p1.gate ⟨.min, ![(prev.outputs 0).castSucc, .gate (Fin.last prev.size)]⟩).eval
          interpretation x (Fin.last (prev.size + 1)) = _
      rw [Program.eval_gate_last]
      exact congrArg₂ min htraceL htraceR
    rw [hcur, hprev]
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun k _ => ?_
      refine Fin.lastCases ?_ (fun k₀ => ?_) k
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans
          (Finset.inf'_le (fun s : Fin (r + 1) => x (a s.castSucc) + x (b s.castSucc))
            (Finset.mem_univ k₀))
    · refine le_min ?_ ?_
      · refine Finset.le_inf' _ _ fun k₀ _ => ?_
        exact Finset.inf'_le (fun s : Fin (r + 2) => x (a s) + x (b s))
          (Finset.mem_univ k₀.castSucc)
      · exact Finset.inf'_le (fun s : Fin (r + 2) => x (a s) + x (b s))
          (Finset.mem_univ (Fin.last (r + 1)))

/-- Explicit naive `(min, +)` circuit computing `m × p × q` tropical matrix multiplication using
exactly `m * q * (2 * p - 1)` gates (`m * p * q` addition gates and `m * q * (p - 1)` minimum
gates). -/
@[expose] def minPlusMatMulCircuit (m p q : ℕ) (hp : 0 < p) :
    Circuit signature (m * p + p * q) (m * q) :=
  Circuit.pi fun out =>
    let (i, j) := finProdFinEquiv.symm out
    minSumCircuit (p - 1)
      (fun k => inputA m p q i ⟨k.val, by omega⟩)
      (fun k => inputB m p q ⟨k.val, by omega⟩ j)

theorem minPlusMatMulCircuit_size (m p q : ℕ) (hp : 0 < p) :
    (minPlusMatMulCircuit m p q hp).size = m * q * (2 * p - 1) := by
  unfold minPlusMatMulCircuit
  rw [Circuit.size_pi]
  have hterm : ∀ out : Fin (m * q),
      (let (i, j) := finProdFinEquiv.symm out;
        minSumCircuit (p - 1) (fun k => inputA m p q i ⟨k.val, by omega⟩)
          (fun k => inputB m p q ⟨k.val, by omega⟩ j)).size = 2 * p - 1 := by
    intro out
    rcases finProdFinEquiv.symm out with ⟨i, j⟩
    dsimp only
    rw [minSumCircuit_size]
    omega
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `minPlusMatMulCircuit m p q hp` uses exactly `m * p * q` addition gates. -/
theorem minPlusMatMulCircuit_addCost (m p q : ℕ) (hp : 0 < p) :
    (minPlusMatMulCircuit m p q hp).program.cost addCost = m * p * q := by
  unfold minPlusMatMulCircuit
  rw [Circuit.cost_program_pi]
  have hterm : ∀ out : Fin (m * q),
      (let (i, j) := finProdFinEquiv.symm out;
        minSumCircuit (p - 1) (fun k => inputA m p q i ⟨k.val, by omega⟩)
          (fun k => inputB m p q ⟨k.val, by omega⟩ j)).program.cost addCost = p := by
    intro out
    rcases finProdFinEquiv.symm out with ⟨i, j⟩
    dsimp only
    rw [minSumCircuit_addCost]
    omega
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- `minPlusMatMulCircuit m p q hp` uses exactly `m * q * (p - 1)` minimum gates. -/
theorem minPlusMatMulCircuit_minCost (m p q : ℕ) (hp : 0 < p) :
    (minPlusMatMulCircuit m p q hp).program.cost minCost = m * q * (p - 1) := by
  unfold minPlusMatMulCircuit
  rw [Circuit.cost_program_pi]
  have hterm : ∀ out : Fin (m * q),
      (let (i, j) := finProdFinEquiv.symm out;
        minSumCircuit (p - 1) (fun k => inputA m p q i ⟨k.val, by omega⟩)
          (fun k => inputB m p q ⟨k.val, by omega⟩ j)).program.cost minCost = p - 1 := by
    intro out
    rcases finProdFinEquiv.symm out with ⟨i, j⟩
    exact minSumCircuit_minCost _ _ _
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem minPlusMatMulCircuit_computes (m p q : ℕ) (hp : 0 < p) :
    (minPlusMatMulCircuit m p q hp).Computes interpretation (minPlusMatMulFn m p q hp) := by
  intro x
  unfold minPlusMatMulCircuit minPlusMatMulFn
  rw [Circuit.eval_pi]
  funext out
  rcases hpair : finProdFinEquiv.symm out with ⟨i, j⟩
  dsimp only
  rw [minSumCircuit_eval]
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun k _ => ?_
    exact Finset.inf'_le
      (fun r : Fin (p - 1 + 1) =>
        x (inputA m p q i ⟨r.val, by omega⟩) + x (inputB m p q ⟨r.val, by omega⟩ j))
      (Finset.mem_univ ⟨k.val, by omega⟩)
  · refine Finset.le_inf' _ _ fun r _ => ?_
    exact Finset.inf'_le (fun k : Fin p => x (inputA m p q i k) + x (inputB m p q k j))
      (Finset.mem_univ ⟨r.val, by omega⟩)

/-- Upper bound `ecomplexity interpretation (minPlusMatMulFn m p q hp) ≤ m * q * (2 * p - 1)`. -/
theorem ecomplexity_minPlusMatMulFn_le (m p q : ℕ) (hp : 0 < p) :
    ecomplexity interpretation (minPlusMatMulFn m p q hp) ≤ (m * q * (2 * p - 1) : ℕ) := by
  rw [ecomplexity]
  have hle := ecomplexityOn_le_of_computesOn (minPlusMatMulCircuit m p q hp)
    ((minPlusMatMulCircuit_computes m p q hp).computesOn Set.univ)
  rwa [minPlusMatMulCircuit_size] at hle

/-! ### Syntactic linear-form semantics via `Cslib.Circuits.Homomorphism` -/

/-- An affine linear form `∑ v, coeff v * x v + const` with natural-number variable coefficients
and an arbitrary real constant term. -/
structure LinearForm (N : ℕ) where
  /-- Nonnegative integer coefficient on each input variable. -/
  coeff : Fin N → ℕ
  /-- Additive real constant offset. -/
  const : ℝ

@[ext]
theorem LinearForm.ext {N : ℕ} {f g : LinearForm N}
    (hc : f.coeff = g.coeff) (hk : f.const = g.const) : f = g := by
  cases f; cases g; cases hc; cases hk; rfl

namespace LinearForm

variable {N : ℕ}

/-- Evaluate a linear form on an input vector `x : Fin N → ℝ`. -/
@[expose] def eval (f : LinearForm N) (x : Fin N → ℝ) : ℝ :=
  (∑ v : Fin N, (f.coeff v : ℝ) * x v) + f.const

/-- Constant linear form with zero variable coefficients and offset `c`. -/
@[expose] def constForm (c : ℝ) : LinearForm N :=
  ⟨fun _ => 0, c⟩

/-- Single-variable linear form `x v`. -/
@[expose] def single (v : Fin N) : LinearForm N :=
  ⟨Pi.single v (1 : ℕ), 0⟩

/-- Sum of two linear forms. -/
@[expose] def add (f g : LinearForm N) : LinearForm N :=
  ⟨fun v => f.coeff v + g.coeff v, f.const + g.const⟩

@[simp]
theorem eval_constForm (c : ℝ) (x : Fin N → ℝ) :
    (constForm (N := N) c).eval x = c := by
  simp [eval, constForm]

@[simp]
theorem eval_single (v : Fin N) (x : Fin N → ℝ) :
    (single v).eval x = x v := by
  unfold eval single
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv
    simp [Pi.single_eq_of_ne huv]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

@[simp]
theorem eval_add (f g : LinearForm N) (x : Fin N → ℝ) :
    (f.add g).eval x = f.eval x + g.eval x := by
  unfold eval add
  have hsum : ∑ v : Fin N, ((f.coeff v + g.coeff v : ℕ) : ℝ) * x v =
      (∑ v : Fin N, (f.coeff v : ℝ) * x v) + ∑ v : Fin N, (g.coeff v : ℝ) * x v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    push_cast
    ring
  linarith

@[simp]
theorem coeff_add (f g : LinearForm N) (v : Fin N) :
    (f.add g).coeff v = f.coeff v + g.coeff v :=
  rfl

@[simp]
theorem const_add (f g : LinearForm N) :
    (f.add g).const = f.const + g.const :=
  rfl

@[simp]
theorem add_constForm_zero (f : LinearForm N) :
    f.add (constForm 0) = f := by
  ext v
  · simp [add, constForm]
  · simp [add, constForm]

/-- Total variable-coefficient weight `∑ v, f.coeff v` of a linear form `f`. -/
@[expose] def weight (f : LinearForm N) : ℕ :=
  ∑ v : Fin N, f.coeff v

/-- Two-variable linear form `x v₁ + x v₂ + c`. -/
@[expose] def pairForm (v₁ v₂ : Fin N) (c : ℝ) : LinearForm N :=
  ⟨fun v => Pi.single (M := fun _ => ℕ) v₁ 1 v + Pi.single (M := fun _ => ℕ) v₂ 1 v, c⟩

@[simp]
theorem weight_constForm (c : ℝ) :
    (constForm (N := N) c).weight = 0 := by
  simp [weight, constForm]

@[simp]
theorem weight_single (v : Fin N) :
    (single v).weight = 1 := by
  simp [weight, single]

@[simp]
theorem weight_add (f g : LinearForm N) :
    (f.add g).weight = f.weight + g.weight := by
  simp [weight, add, Finset.sum_add_distrib]

@[simp]
theorem weight_pairForm (v₁ v₂ : Fin N) (c : ℝ) :
    (pairForm v₁ v₂ c).weight = 2 := by
  simp [weight, pairForm, Finset.sum_add_distrib]

/-- A linear form of weight `0` is a constant form `constForm f.const`. -/
theorem eq_constForm_of_weight_eq_zero {f : LinearForm N} (hw : f.weight = 0) :
    f = constForm f.const := by
  ext v
  · have hv : f.coeff v = 0 := (Finset.sum_eq_zero_iff.mp hw) v (Finset.mem_univ v)
    simp [constForm, hv]
  · rfl

/-- A linear form of weight `1` has coefficient vector `Pi.single v 1` for some `v`. -/
theorem coeff_eq_single_of_weight_eq_one {f : LinearForm N} (hw : f.weight = 1) :
    ∃ v : Fin N, f.coeff = Pi.single v (1 : ℕ) := by
  have hne : ∃ v : Fin N, f.coeff v ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : f.weight = 0 := Finset.sum_eq_zero fun v _ => hall v
    omega
  obtain ⟨v₀, hv₀⟩ := hne
  have hle : f.coeff v₀ ≤ 1 := by
    calc f.coeff v₀ ≤ ∑ v : Fin N, f.coeff v :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v₀)
      _ = 1 := hw
  have hv₀_eq : f.coeff v₀ = 1 := by omega
  refine ⟨v₀, funext fun v => ?_⟩
  by_cases hv : v = v₀
  · subst hv; rw [hv₀_eq, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hv]
    have hpair : f.coeff v₀ + f.coeff v ≤ 1 := by
      have hsub : ({v₀, v} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset (f := f.coeff) hsub
      rw [Finset.sum_pair (Ne.symm hv)] at hsum
      exact hsum.trans_eq hw
    omega

private theorem eq_constForm_left_of_weight_zero {h f₀ f₁ : LinearForm N}
    (heq : h = f₀.add f₁) (hw0 : f₀.weight = 0) :
    f₀ = constForm f₀.const ∧ f₁ = ⟨h.coeff, h.const - f₀.const⟩ := by
  have hf0 := eq_constForm_of_weight_eq_zero hw0
  refine ⟨hf0, ?_⟩
  ext v
  · have h0 : f₀.coeff v = 0 := by rw [hf0]; rfl
    have hc : f₀.coeff v + f₁.coeff v = h.coeff v := (congrArg (fun u => u.coeff v) heq).symm
    dsimp only
    omega
  · have hconst : f₀.const + f₁.const = h.const := (congrArg const heq).symm
    linarith

private theorem eq_constForm_right_of_weight_zero {h f₀ f₁ : LinearForm N}
    (heq : h = f₀.add f₁) (hw1 : f₁.weight = 0) :
    f₁ = constForm f₁.const ∧ f₀ = ⟨h.coeff, h.const - f₁.const⟩ := by
  have hcomm : h = f₁.add f₀ := by
    rw [heq]
    ext v
    · exact Nat.add_comm _ _
    · exact add_comm _ _
  exact eq_constForm_left_of_weight_zero hcomm hw1

/-- Decomposition of a sum equal to `pairForm v₁ v₂ c`. -/
theorem pairForm_eq_add_cases {v₁ v₂ : Fin N} {c : ℝ}
    {f₀ f₁ : LinearForm N} (heq : pairForm v₁ v₂ c = f₀.add f₁) :
    (f₀ = constForm f₀.const ∧ f₁ = pairForm v₁ v₂ (c - f₀.const)) ∨
    (f₁ = constForm f₁.const ∧ f₀ = pairForm v₁ v₂ (c - f₁.const)) ∨
    (f₀.coeff = Pi.single v₁ (1 : ℕ) ∧ f₁.coeff = Pi.single v₂ (1 : ℕ)) ∨
    (f₀.coeff = Pi.single v₂ (1 : ℕ) ∧ f₁.coeff = Pi.single v₁ (1 : ℕ)) := by
  have hwt : f₀.weight + f₁.weight = 2 := by rw [← weight_add, ← heq, weight_pairForm]
  have hcoeff : ∀ v, f₀.coeff v + f₁.coeff v = (pairForm v₁ v₂ c).coeff v := fun v =>
    (congrArg (fun u => u.coeff v) heq).symm
  by_cases hw0 : f₀.weight = 0
  · exact Or.inl (eq_constForm_left_of_weight_zero heq hw0)
  · by_cases hw1 : f₁.weight = 0
    · exact Or.inr (Or.inl (eq_constForm_right_of_weight_zero heq hw1))
    · right
      right
      obtain ⟨u₀, hu₀⟩ := coeff_eq_single_of_weight_eq_one (by omega : f₀.weight = 1)
      have hu0_mem : u₀ = v₁ ∨ u₀ = v₂ := by
        by_contra hnot
        push Not at hnot
        have h := hcoeff u₀
        simp only [hu₀, Pi.single_eq_same, pairForm, Pi.single_eq_of_ne hnot.left,
          Pi.single_eq_of_ne hnot.right, add_zero] at h
        omega
      rcases hu0_mem with rfl | rfl
      · exact Or.inl ⟨hu₀, funext fun v => by
          have h := hcoeff v
          simp only [hu₀, pairForm] at h
          omega⟩
      · exact Or.inr ⟨hu₀, funext fun v => by
          have h := hcoeff v
          simp only [hu₀, pairForm] at h
          omega⟩

end LinearForm

/-- Nonempty finite sets of linear forms, serving as the semantic carrier for syntactic `(min, +)`
evaluation. -/
abbrev NonemptyForms (N : ℕ) :=
  { S : Finset (LinearForm N) // S.Nonempty }

/-- Syntactic linear-form interpretation of the tropical `(min, +)` signature. -/
@[expose] noncomputable def formsInterpretation (N : ℕ) :
    Interpretation signature (NonemptyForms N)
  | .const c, _ => ⟨{LinearForm.constForm c}, Finset.singleton_nonempty _⟩
  | .min, args =>
      letI := Classical.decEq (LinearForm N)
      ⟨(args 0).val ∪ (args 1).val, (args 0).property.mono Finset.subset_union_left⟩
  | .add, args =>
      letI := Classical.decEq (LinearForm N)
      ⟨(args 0).val.biUnion fun f => (args 1).val.image (f.add ·), by
        obtain ⟨f, hf⟩ := (args 0).property
        obtain ⟨g, hg⟩ := (args 1).property
        exact ⟨f.add g, Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image_of_mem _ hg⟩⟩⟩

private theorem evalFormsHom_homomorphic (N : ℕ) (x : Fin N → ℝ)
    (op : signature.Op) (args : Fin (signature.Arity op) → NonemptyForms N) :
    (formsInterpretation N op args).val.inf' (formsInterpretation N op args).property
        (fun f => f.eval x) =
      interpretation op
        ((fun S : NonemptyForms N => S.val.inf' S.property (fun f => f.eval x)) ∘ args) := by
  cases op with
  | const c =>
    simp [formsInterpretation, interpretation]
  | min =>
    classical
    simp only [formsInterpretation, interpretation, Function.comp_apply]
    apply le_antisymm
    · refine le_min ?_ ?_
      · refine Finset.le_inf' _ _ fun f hf => ?_
        exact Finset.inf'_le (fun g : LinearForm N => g.eval x) (Finset.mem_union_left _ hf)
      · refine Finset.le_inf' _ _ fun f hf => ?_
        exact Finset.inf'_le (fun g : LinearForm N => g.eval x) (Finset.mem_union_right _ hf)
    · refine Finset.le_inf' _ _ fun f hf => ?_
      rcases Finset.mem_union.mp hf with h0 | h1
      · exact (min_le_left _ _).trans (Finset.inf'_le (fun g : LinearForm N => g.eval x) h0)
      · exact (min_le_right _ _).trans (Finset.inf'_le (fun g : LinearForm N => g.eval x) h1)
  | add =>
    classical
    simp only [formsInterpretation, interpretation, Function.comp_apply]
    apply le_antisymm
    · obtain ⟨f₀, hf₀, hf₀eq⟩ := Finset.exists_mem_eq_inf' (args 0).property (fun f => f.eval x)
      obtain ⟨g₀, hg₀, hg₀eq⟩ := Finset.exists_mem_eq_inf' (args 1).property (fun g => g.eval x)
      rw [hf₀eq, hg₀eq, ← LinearForm.eval_add]
      exact Finset.inf'_le (fun h : LinearForm N => h.eval x)
        (Finset.mem_biUnion.mpr ⟨f₀, hf₀, Finset.mem_image_of_mem _ hg₀⟩)
    · refine Finset.le_inf' _ _ fun h hh => ?_
      obtain ⟨f, hf, hmem⟩ := Finset.mem_biUnion.mp hh
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hmem
      rw [LinearForm.eval_add]
      exact add_le_add
        (Finset.inf'_le (fun u : LinearForm N => u.eval x) hf)
        (Finset.inf'_le (fun u : LinearForm N => u.eval x) hg)

/-- Pointwise minimum evaluation is a `Cslib.Circuits.Homomorphism` from `formsInterpretation N` to
`interpretation`. -/
private noncomputable def evalFormsHom (N : ℕ) (x : Fin N → ℝ) :
    Homomorphism (formsInterpretation N) interpretation where
  map S := S.val.inf' S.property (fun f => f.eval x)
  homomorphic := evalFormsHom_homomorphic N x

/-- The finite set of syntactic linear forms associated with wire `w` in program `P`. -/
@[expose] noncomputable def wireForms {N g : ℕ} (P : Program signature N g)
    (w : Wire N g) : Finset (LinearForm N) :=
  (P.trace (formsInterpretation N)
    (fun v => ⟨{LinearForm.single v}, Finset.singleton_nonempty _⟩) w).val

theorem wireForms_nonempty {N g : ℕ} (P : Program signature N g) (w : Wire N g) :
    (wireForms P w).Nonempty :=
  (P.trace (formsInterpretation N)
    (fun v => ⟨{LinearForm.single v}, Finset.singleton_nonempty _⟩) w).property

/-- **Fundamental linear-form evaluation identity:** every wire of a `(min, +)` program evaluates
to the exact minimum of its syntactic linear forms `wireForms P w`. -/
theorem trace_eq_inf'_wireForms {N g : ℕ} (P : Program signature N g) (x : Fin N → ℝ)
    (w : Wire N g) :
    P.trace interpretation x w =
      (wireForms P w).inf' (wireForms_nonempty P w) (fun f => f.eval x) := by
  have h := congrFun (P.map_trace (evalFormsHom N x)
    (fun v => ⟨{LinearForm.single v}, Finset.singleton_nonempty _⟩)) w
  have hinp : (evalFormsHom N x).map ∘
      (fun v => ⟨{LinearForm.single v}, Finset.singleton_nonempty _⟩) = x := by
    funext v
    simp [evalFormsHom]
  rw [hinp] at h
  exact h.symm

/-- Every linear form in `wireForms P w` upper-bounds `P.trace interpretation x w`. -/
theorem trace_le_eval_of_mem_wireForms {N g : ℕ} (P : Program signature N g)
    (x : Fin N → ℝ) {w : Wire N g} {f : LinearForm N} (hf : f ∈ wireForms P w) :
    P.trace interpretation x w ≤ f.eval x := by
  rw [trace_eq_inf'_wireForms]
  exact Finset.inf'_le (fun u => u.eval x) hf

@[simp]
theorem wireForms_input {N g : ℕ} (P : Program signature N g) (v : Fin N) :
    wireForms P (.input v) = {LinearForm.single v} :=
  rfl

private theorem wireForms_gate_eq_line_eval {N g : ℕ} (P : Program signature N g) (j : Fin g) :
    wireForms P (.gate j) =
      ((P.lines j).eval (formsInterpretation N)
        (fun v => ⟨{LinearForm.single v}, Finset.singleton_nonempty _⟩)
        (P.eval (formsInterpretation N)
          (fun v => ⟨{LinearForm.single v}, Finset.singleton_nonempty _⟩))).val := by
  have hev := P.lines_eval (formsInterpretation N)
    (fun v => ⟨{LinearForm.single v}, Finset.singleton_nonempty _⟩) j
  change (P.eval (formsInterpretation N)
    (fun v => ⟨{LinearForm.single v}, Finset.singleton_nonempty _⟩) j).val = _
  rw [← hev]

theorem mem_wireForms_gate_const {N g : ℕ} (P : Program signature N g) (j : Fin g)
    (c : ℝ) (hop : (P.lines j).op = .const c) (f : LinearForm N) :
    f ∈ wireForms P (.gate j) ↔ f = LinearForm.constForm c := by
  rw [wireForms_gate_eq_line_eval, Line.eval]
  generalize P.lines j = l at hop ⊢
  rcases l with ⟨op, wires⟩
  dsimp only at hop ⊢
  subst hop
  simp [formsInterpretation]

theorem mem_wireForms_gate_min {N g : ℕ} (P : Program signature N g) (j : Fin g)
    (hop : (P.lines j).op = .min) (f : LinearForm N) :
    f ∈ wireForms P (.gate j) ↔
      f ∈ wireForms P ((P.lines j).wires (hop ▸ (0 : Fin 2))) ∨
        f ∈ wireForms P ((P.lines j).wires (hop ▸ (1 : Fin 2))) := by
  classical
  rw [wireForms_gate_eq_line_eval, Line.eval]
  generalize P.lines j = l at hop ⊢
  rcases l with ⟨op, wires⟩
  dsimp only at hop ⊢
  subst hop
  simp [formsInterpretation, wireForms, Program.trace]

theorem mem_wireForms_gate_add {N g : ℕ} (P : Program signature N g) (j : Fin g)
    (hop : (P.lines j).op = .add) (f : LinearForm N) :
    f ∈ wireForms P (.gate j) ↔
      ∃ f₀ ∈ wireForms P ((P.lines j).wires (hop ▸ (0 : Fin 2))),
        ∃ f₁ ∈ wireForms P ((P.lines j).wires (hop ▸ (1 : Fin 2))),
          f = f₀.add f₁ := by
  classical
  rw [wireForms_gate_eq_line_eval, Line.eval]
  generalize P.lines j = l at hop ⊢
  rcases l with ⟨op, wires⟩
  dsimp only at hop ⊢
  subst hop
  simp only [formsInterpretation, Finset.mem_biUnion, Finset.mem_image, wireForms,
    Program.trace, Function.comp_apply]
  constructor
  · rintro ⟨f₀, hf₀, f₁, hf₁, rfl⟩
    exact ⟨f₀, hf₀, f₁, hf₁, rfl⟩
  · rintro ⟨f₀, hf₀, f₁, hf₁, rfl⟩
    exact ⟨f₀, hf₀, f₁, hf₁, rfl⟩

/-! ### Additive-constant reachability -/

/-- `ConstReaches P src dst` holds when `src` reaches `dst` along a chain of `min` gates and `add`
gates whose other argument contains a constant form `(0, c)`. -/
inductive ConstReaches {N g : ℕ} (P : Program signature N g) :
    Wire N g → Wire N g → Prop where
  | refl (w : Wire N g) : ConstReaches P w w
  | min_left (j : Fin g) (hop : (P.lines j).op = .min) {dst : Wire N g}
      (hr : ConstReaches P (.gate j) dst) :
      ConstReaches P ((P.lines j).wires (hop ▸ (0 : Fin 2))) dst
  | min_right (j : Fin g) (hop : (P.lines j).op = .min) {dst : Wire N g}
      (hr : ConstReaches P (.gate j) dst) :
      ConstReaches P ((P.lines j).wires (hop ▸ (1 : Fin 2))) dst
  | add_left (j : Fin g) (hop : (P.lines j).op = .add) (c : ℝ)
      (hc : LinearForm.constForm c ∈ wireForms P ((P.lines j).wires (hop ▸ (1 : Fin 2))))
      {dst : Wire N g} (hr : ConstReaches P (.gate j) dst) :
      ConstReaches P ((P.lines j).wires (hop ▸ (0 : Fin 2))) dst
  | add_right (j : Fin g) (hop : (P.lines j).op = .add) (c : ℝ)
      (hc : LinearForm.constForm c ∈ wireForms P ((P.lines j).wires (hop ▸ (0 : Fin 2))))
      {dst : Wire N g} (hr : ConstReaches P (.gate j) dst) :
      ConstReaches P ((P.lines j).wires (hop ▸ (1 : Fin 2))) dst

/-- If `ConstReaches P src dst`, then every linear form in `wireForms P src` appears in
`wireForms P dst` shifted by a single real constant `c₀`. -/
theorem ConstReaches.exists_shift {N g : ℕ} {P : Program signature N g}
    {src dst : Wire N g} (h : ConstReaches P src dst) :
    ∃ c₀ : ℝ, ∀ f ∈ wireForms P src, f.add (LinearForm.constForm c₀) ∈ wireForms P dst := by
  induction h with
  | refl w =>
    exact ⟨0, fun f hf => by simpa only [LinearForm.add_constForm_zero] using hf⟩
  | min_left j hop _ ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    refine ⟨c₀, fun f hf => hc₀ f ?_⟩
    exact (mem_wireForms_gate_min P j hop f).mpr (Or.inl hf)
  | min_right j hop _ ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    refine ⟨c₀, fun f hf => hc₀ f ?_⟩
    exact (mem_wireForms_gate_min P j hop f).mpr (Or.inr hf)
  | add_left j hop c hc _ ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    refine ⟨c + c₀, fun f hf => ?_⟩
    have hmem : f.add (LinearForm.constForm c) ∈ wireForms P (.gate j) :=
      (mem_wireForms_gate_add P j hop _).mpr ⟨f, hf, LinearForm.constForm c, hc, rfl⟩
    have hdst := hc₀ _ hmem
    have hassoc : (f.add (LinearForm.constForm c)).add (LinearForm.constForm c₀) =
        f.add (LinearForm.constForm (c + c₀)) := by
      ext v
      · simp [LinearForm.add, LinearForm.constForm]
      · simp [LinearForm.add, LinearForm.constForm, add_assoc]
    rwa [hassoc] at hdst
  | add_right j hop c hc _ ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    refine ⟨c + c₀, fun f hf => ?_⟩
    have hmem : (LinearForm.constForm c).add f ∈ wireForms P (.gate j) :=
      (mem_wireForms_gate_add P j hop _).mpr ⟨LinearForm.constForm c, hc, f, hf, rfl⟩
    have hdst := hc₀ _ hmem
    have hassoc : ((LinearForm.constForm c).add f).add (LinearForm.constForm c₀) =
        f.add (LinearForm.constForm (c + c₀)) := by
      ext v
      · simp [LinearForm.add, LinearForm.constForm]
      · simp [LinearForm.add, LinearForm.constForm]
        ring
    rwa [hassoc] at hdst

/-- Transitivity of additive-constant reachability. -/
theorem ConstReaches.trans {N g : ℕ} {P : Program signature N g}
    {a b c : Wire N g} (h₁ : ConstReaches P a b) (h₂ : ConstReaches P b c) :
    ConstReaches P a c := by
  induction h₁ with
  | refl _ => exact h₂
  | min_left j hop _ ih => exact ConstReaches.min_left j hop (ih h₂)
  | min_right j hop _ ih => exact ConstReaches.min_right j hop (ih h₂)
  | add_left j hop c₀ hc _ ih => exact ConstReaches.add_left j hop c₀ hc (ih h₂)
  | add_right j hop c₀ hc _ ih => exact ConstReaches.add_right j hop c₀ hc (ih h₂)

/-! ### Generic birth-gate localization and positive multi-scale linear-form extraction -/

private theorem exists_birthAddGate_aux {N g : ℕ} (P : Program signature N g)
    (F : ℝ → LinearForm N) (hw : ∀ c, 2 ≤ (F c).weight)
    (hshift : ∀ c d, (⟨(F c).coeff, (F c).const - d⟩ : LinearForm N) = F (c - d))
    (dst : Wire N g) :
    ∀ (r : ℕ) (w : Wire N g) (c : ℝ),
      w.rank ≤ r →
      ConstReaches P w dst →
      F c ∈ wireForms P w →
      ∃ (j : Fin g) (hop : (P.lines j).op = .add),
        ConstReaches P (.gate j) dst ∧
        ∃ c' f₀ f₁,
          f₀ ∈ wireForms P ((P.lines j).wires (hop ▸ (0 : Fin 2))) ∧
          f₁ ∈ wireForms P ((P.lines j).wires (hop ▸ (1 : Fin 2))) ∧
          F c' = f₀.add f₁ ∧ f₀.weight ≠ 0 ∧ f₁.weight ≠ 0
  | _, .input v, c, _, _, hmem => by
    rw [wireForms_input, Finset.mem_singleton] at hmem
    have h := congrArg LinearForm.weight hmem
    rw [LinearForm.weight_single] at h
    have := hw c
    omega
  | 0, .gate j, _, hle, _, _ => by simp [Wire.rank_gate] at hle
  | r + 1, .gate j, c, hle, hreach, hmem => by
    cases hop : (P.lines j).op with
    | const c₀ =>
      rw [mem_wireForms_gate_const P j c₀ hop] at hmem
      have h := congrArg LinearForm.weight hmem
      rw [LinearForm.weight_constForm] at h
      have := hw c
      omega
    | min =>
      rw [mem_wireForms_gate_min P j hop] at hmem
      rcases hmem with h0 | h1
      · have hlt := P.rank_lt_of_lines_eq j rfl (hop ▸ (0 : Fin 2))
        exact exists_birthAddGate_aux P F hw hshift dst r _ c (by omega)
          (ConstReaches.min_left j hop hreach) h0
      · have hlt := P.rank_lt_of_lines_eq j rfl (hop ▸ (1 : Fin 2))
        exact exists_birthAddGate_aux P F hw hshift dst r _ c (by omega)
          (ConstReaches.min_right j hop hreach) h1
    | add =>
      rw [mem_wireForms_gate_add P j hop] at hmem
      obtain ⟨f₀, hf₀, f₁, hf₁, heq⟩ := hmem
      by_cases hw0 : f₀.weight = 0
      · obtain ⟨hc₀, hf₁'⟩ := LinearForm.eq_constForm_left_of_weight_zero heq hw0
        have hlt := P.rank_lt_of_lines_eq j rfl (hop ▸ (1 : Fin 2))
        exact exists_birthAddGate_aux P F hw hshift dst r _ (c - f₀.const) (by omega)
          (ConstReaches.add_right j hop f₀.const (hc₀ ▸ hf₀) hreach)
          ((hshift c f₀.const ▸ hf₁') ▸ hf₁)
      · by_cases hw1 : f₁.weight = 0
        · obtain ⟨hc₁, hf₀'⟩ := LinearForm.eq_constForm_right_of_weight_zero heq hw1
          have hlt := P.rank_lt_of_lines_eq j rfl (hop ▸ (0 : Fin 2))
          exact exists_birthAddGate_aux P F hw hshift dst r _ (c - f₁.const) (by omega)
            (ConstReaches.add_left j hop f₁.const (hc₁ ▸ hf₁) hreach)
            ((hshift c f₁.const ▸ hf₀') ▸ hf₀)
        · exact ⟨j, hop, hreach, c, f₀, f₁, hf₀, hf₁, heq, hw0, hw1⟩

/-- Tracing a pair linear form `x v₁ + x v₂ + c` backwards from wire `w` locates an addition gate
`j` reaching `w` via `ConstReaches` whose two children supply single-variable forms for `v₁` and
`v₂` (in either order). -/
theorem exists_pairBirthAddGate {N g : ℕ} {P : Program signature N g}
    {w : Wire N g} {v₁ v₂ : Fin N} {c : ℝ}
    (hmem : LinearForm.pairForm v₁ v₂ c ∈ wireForms P w) :
    ∃ (j : Fin g) (hop : (P.lines j).op = .add),
      ConstReaches P (.gate j) w ∧
      ((∃ f₀ ∈ wireForms P ((P.lines j).wires (hop ▸ (0 : Fin 2))),
          f₀.coeff = Pi.single v₁ (1 : ℕ)) ∧
        (∃ f₁ ∈ wireForms P ((P.lines j).wires (hop ▸ (1 : Fin 2))),
          f₁.coeff = Pi.single v₂ (1 : ℕ)) ∨
      (∃ f₀ ∈ wireForms P ((P.lines j).wires (hop ▸ (0 : Fin 2))),
          f₀.coeff = Pi.single v₂ (1 : ℕ)) ∧
        (∃ f₁ ∈ wireForms P ((P.lines j).wires (hop ▸ (1 : Fin 2))),
          f₁.coeff = Pi.single v₁ (1 : ℕ))) := by
  obtain ⟨j, hop, hreach, c', f₀, f₁, hf₀, hf₁, heq, hw0, hw1⟩ :=
    exists_birthAddGate_aux P (LinearForm.pairForm v₁ v₂)
      (fun _ => by rw [LinearForm.weight_pairForm]) (fun _ _ => rfl)
      w w.rank w c le_rfl (ConstReaches.refl w) hmem
  rcases LinearForm.pairForm_eq_add_cases heq with
    ⟨hc₀, _⟩ | ⟨hc₁, _⟩ | ⟨hA, hB⟩ | ⟨hB, hA⟩
  · exact absurd (by rw [hc₀, LinearForm.weight_constForm]) hw0
  · exact absurd (by rw [hc₁, LinearForm.weight_constForm]) hw1
  · exact ⟨j, hop, hreach, Or.inl ⟨⟨f₀, hf₀, hA⟩, ⟨f₁, hf₁, hB⟩⟩⟩
  · exact ⟨j, hop, hreach, Or.inr ⟨⟨f₀, hf₀, hB⟩, ⟨f₁, hf₁, hA⟩⟩⟩

private noncomputable def scaleSeq (K : ℝ) (i : ℕ) : ℝ :=
  (2 * K + 1) * (K + 2) ^ i

private theorem scaleSeq_pos {K : ℝ} (hK : 1 ≤ K) (i : ℕ) : 0 < scaleSeq K i := by
  unfold scaleSeq
  positivity

private theorem scaleSeq_eq (K : ℝ) :
    ∀ i, scaleSeq K i = (K + 1) * (∑ j ∈ Finset.range i, scaleSeq K j) + 2 * K + 1
  | 0 => by simp [scaleSeq]
  | i + 1 => by
    rw [Finset.sum_range_succ, mul_add]
    have ih := scaleSeq_eq K i
    have hpow : scaleSeq K (i + 1) = (K + 2) * scaleSeq K i := by
      simp only [scaleSeq, pow_succ]; ring
    linarith

private theorem scaleSeq_strictMono {K : ℝ} (hK : 1 ≤ K) : StrictMono (scaleSeq K) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have hpos := scaleSeq_pos hK i
  have hpow : scaleSeq K (i + 1) = (K + 2) * scaleSeq K i := by
    simp only [scaleSeq, pow_succ]; ring
  nlinarith

/-- Unique natural-coefficient representation in the super-increasing base `scaleSeq K`: if
`∑ i, (c i - 1) * scaleSeq K i + c₀ = 0` with `c i ≤ K` and `|c₀| ≤ K - 1`, then `∀ i, c i = 1`. -/
private theorem scaleSeq_coeff_eq_one_of_sum_eq_zero {k K : ℕ} (hK : 1 ≤ K)
    {c : Fin k → ℕ} (hc : ∀ i, (c i : ℝ) ≤ K) {c₀ : ℝ} (hc₀ : |c₀| ≤ (K : ℝ) - 1)
    (hsum : (∑ i : Fin k, ((c i : ℝ) - 1) * scaleSeq (K : ℝ) i.val) + c₀ = 0) :
    ∀ i : Fin k, c i = 1 := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcb := abs_le.mp hc₀
  have htop : ∀ d : ℕ, ∀ i : Fin k, k - d ≤ i.val → c i = 1 := by
    intro d
    induction d with
    | zero => intro i hi; omega
    | succ d ih =>
      intro i hi
      by_cases hgt : k - d ≤ i.val
      · exact ih i hgt
      · have habove : ∀ j : Fin k, i.val < j.val → c j = 1 := fun j hj => ih j (by omega)
        let LT : Finset (Fin k) := Finset.univ.filter fun j => j.val < i.val
        have hsum_cut : ∑ j : Fin k, ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val =
            ((c i : ℝ) - 1) * scaleSeq (K : ℝ) i.val +
              ∑ j ∈ LT, ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val := by
          have hsub : ∑ j : Fin k, ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val =
              ∑ j ∈ insert i LT, ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
            simp only [Finset.mem_insert, LT, Finset.mem_filter, Finset.mem_univ, true_and,
              not_or] at hj
            have hjgt : i.val < j.val := by
              have hne : j.val ≠ i.val := fun h => hj.1 (Fin.ext h)
              omega
            rw [habove j hjgt]
            ring
          rw [hsub, Finset.sum_insert (by simp [LT])]
        have hLT_eq : ∑ j ∈ LT, scaleSeq (K : ℝ) j.val =
            ∑ r ∈ Finset.range i.val, scaleSeq (K : ℝ) r :=
          Finset.sum_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun r hr => ⟨⟨r, lt_trans (Finset.mem_range.mp hr) i.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
            (fun _ _ => rfl)
        set Si : ℝ := ∑ j ∈ LT, scaleSeq (K : ℝ) j.val
        have hSi_nn : 0 ≤ Si := Finset.sum_nonneg fun j _ => (scaleSeq_pos hK1 j.val).le
        have hwsi : scaleSeq (K : ℝ) i.val = ((K : ℝ) + 1) * Si + 2 * (K : ℝ) + 1 := by
          rw [hLT_eq]
          exact scaleSeq_eq (K : ℝ) i.val
        have hLT_le : ∑ j ∈ LT, ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val ≤ (K : ℝ) * Si :=
          (Finset.sum_le_sum fun j _ => by
            nlinarith [hc j, (scaleSeq_pos hK1 j.val).le]).trans_eq
            (Finset.mul_sum LT (fun j => scaleSeq (K : ℝ) j.val) (K : ℝ)).symm
        have hLT_ge : -Si ≤ ∑ j ∈ LT, ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val := by
          calc -Si = ∑ j ∈ LT, (-1 : ℝ) * scaleSeq (K : ℝ) j.val := by
                simp only [neg_one_mul, Finset.sum_neg_distrib, Si]
            _ ≤ ∑ j ∈ LT, ((c j : ℝ) - 1) * scaleSeq (K : ℝ) j.val :=
                Finset.sum_le_sum fun j _ => by
                  nlinarith [Nat.cast_nonneg (α := ℝ) (c j), (scaleSeq_pos hK1 j.val).le]
        rcases Nat.lt_trichotomy (c i) 1 with hlt | heq1 | hgt'
        · have h0 : c i = 0 := by omega
          rw [h0] at hsum_cut
          simp only [Nat.cast_zero] at hsum_cut
          nlinarith
        · exact heq1
        · cast_nlinarith
  exact fun i => htop k i (by omega)

private theorem fin_injective_of_extend_trace_eq {N g k : ℕ} {P : Program signature N g}
    {w : Wire N g} {vs : Fin k → Fin N}
    (heq : ∀ (ws : Fin k → ℝ) (M : ℝ),
      (∀ i, 0 < ws i) → StrictMono ws → (∑ i, ws i) < M →
      P.trace interpretation (Function.extend vs ws (fun _ => M)) w = ∑ i, ws i) :
    Function.Injective vs := by
  classical
  intro i j hij
  by_contra hne
  let v₀ : Fin N := vs i
  have hex : ∃ a : Fin k, vs a = v₀ := ⟨i, rfl⟩
  let i₀ : Fin k := Classical.choose hex
  let r : Fin k := if i = i₀ then j else i
  have hr_ne : r ≠ i₀ := by
    by_cases h : i = i₀
    · simp only [r, h, ite_true]
      exact fun h' => hne (h.trans h'.symm)
    · simp [r, h]
  have hr_eq : vs r = v₀ := by
    by_cases h : i = i₀ <;> simp [r, h, v₀, hij]
  let ws₀ : Fin k → ℝ := fun t => (t.val : ℝ) + 1
  let ws₁ : Fin k → ℝ := fun t => if t = r then (t.val : ℝ) + 3 / 2 else (t.val : ℝ) + 1
  have hws₀_pos : ∀ t, 0 < ws₀ t := fun t => by dsimp [ws₀]; positivity
  have hws₁_pos : ∀ t, 0 < ws₁ t := fun t => by dsimp [ws₁]; split_ifs <;> positivity
  have hws₀_mono : StrictMono ws₀ := fun a b hab => by
    dsimp [ws₀]; exact_mod_cast Nat.add_lt_add_right hab 1
  have hws₁_mono : StrictMono ws₁ := fun a b hab => by
    dsimp [ws₁]
    have hlt : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt hab
    split_ifs <;> linarith
  let M : ℝ := (∑ t : Fin k, ws₁ t) + 1
  have hM₀ : (∑ t : Fin k, ws₀ t) < M := by
    have hle : ∀ t, ws₀ t ≤ ws₁ t := fun t => by dsimp [ws₀, ws₁]; split_ifs <;> linarith
    linarith [Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hle t]
  have hext : Function.extend vs ws₀ (fun _ => M) = Function.extend vs ws₁ (fun _ => M) := by
    funext v
    by_cases hv : ∃ a : Fin k, vs a = v
    · have hch : Classical.choose hv ≠ r := by
        intro heqr
        have hv0 : v = v₀ := by rw [← Classical.choose_spec hv, heqr, hr_eq]
        subst hv0
        exact hr_ne heqr.symm
      simp [Function.extend, hv, ws₀, ws₁, hch]
    · rw [Function.extend_apply' ws₀ _ v hv, Function.extend_apply' ws₁ _ v hv]
  have h0 := heq ws₀ M hws₀_pos hws₀_mono hM₀
  have h1 := heq ws₁ M hws₁_pos hws₁_mono (lt_add_one _)
  rw [hext, h1] at h0
  have hdiff : ∑ t : Fin k, (ws₁ t - ws₀ t) = 1 / 2 := by
    have hterm : ∀ t : Fin k, ws₁ t - ws₀ t = if t = r then (1 / 2 : ℝ) else 0 := fun t => by
      dsimp [ws₁, ws₀]; split_ifs <;> ring
    simp [hterm]
  rw [Finset.sum_sub_distrib, h0, sub_self] at hdiff
  norm_num at hdiff

/-- Generic positive multi-scale linear-form extraction for any `k` variables `vs`: if wire
`w` evaluates to `∑ i, ws i` on every strictly increasing positive weight vector `ws` extended with
background `M > ∑ i, ws i`, then the exact zero-offset sum form belongs to `wireForms P w` (and
`vs` is forced to be injective). -/
theorem mem_wireForms_finSum_of_eval_eq {N g k : ℕ} {P : Program signature N g}
    {w : Wire N g} {vs : Fin k → Fin N}
    (heq : ∀ (ws : Fin k → ℝ) (M : ℝ),
      (∀ i, 0 < ws i) → StrictMono ws → (∑ i, ws i) < M →
      P.trace interpretation (Function.extend vs ws (fun _ => M)) w = ∑ i, ws i) :
    ⟨fun v => ∑ i : Fin k, Pi.single (M := fun _ => ℕ) (vs i) 1 v, 0⟩ ∈ wireForms P w := by
  classical
  have hvs : Function.Injective vs := fin_injective_of_extend_trace_eq heq
  let S := wireForms P w
  have hne : S.Nonempty := wireForms_nonempty P w
  let Kcoeff : ℕ := S.sup LinearForm.weight
  let Kconst : ℕ := S.sup fun f => Nat.ceil |f.const|
  let K : ℕ := max Kcoeff Kconst + 1
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  let ws : Fin k → ℝ := fun i => scaleSeq (K : ℝ) i.val
  have hws_pos : ∀ i, 0 < ws i := fun i => scaleSeq_pos hK1 i.val
  have hsum_nn : 0 ≤ ∑ i : Fin k, ws i := Finset.sum_nonneg fun i _ => (hws_pos i).le
  let M : ℝ := ((K : ℝ) + 1) * ((∑ i : Fin k, ws i) + 1)
  have hM : (∑ i : Fin k, ws i) < M := by nlinarith
  let x : Fin N → ℝ := Function.extend vs ws (fun _ => M)
  have hx_vs : ∀ i : Fin k, x (vs i) = ws i := hvs.extend_apply ws _
  have hx_not : ∀ v : Fin N, (∀ i, vs i ≠ v) → x v = M := fun v hv =>
    Function.extend_apply' ws _ v fun ⟨i, hi⟩ => hv i hi
  have hx_nn : ∀ v : Fin N, 0 ≤ x v := fun v => by
    by_cases hv : ∃ i, vs i = v
    · obtain ⟨i, rfl⟩ := hv
      exact (hx_vs i).symm ▸ (hws_pos i).le
    · push Not at hv
      linarith [hx_not v hv]
  have htrace : S.inf' hne (fun f => f.eval x) = ∑ i : Fin k, ws i :=
    (trace_eq_inf'_wireForms P x w).symm.trans
      (heq ws M hws_pos (fun _ _ hab => scaleSeq_strictMono hK1 hab) hM)
  obtain ⟨f, hfS, hfeq⟩ := Finset.exists_mem_eq_inf' hne (fun f => f.eval x)
  have hf_val : f.eval x = ∑ i : Fin k, ws i := hfeq.symm.trans htrace
  have hf_coeff_le : ∀ v : Fin N, (f.coeff v : ℝ) ≤ K := fun v => by
    have h1 : f.coeff v ≤ f.weight :=
      Finset.single_le_sum (f := f.coeff) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    have h2 : f.weight ≤ Kcoeff := Finset.le_sup (f := LinearForm.weight) hfS
    exact_mod_cast (by omega : f.coeff v ≤ K)
  have hf_const : |f.const| ≤ (K : ℝ) - 1 := by
    have h1 := Finset.le_sup (f := fun u : LinearForm N => Nat.ceil |u.const|) hfS
    have hK : Kconst + 1 ≤ K := by omega
    have h2 : |f.const| ≤ (Nat.ceil |f.const| : ℝ) := Nat.le_ceil _
    cast_linarith
  have hcb := abs_le.mp hf_const
  have hzero_other : ∀ v : Fin N, (∀ i, vs i ≠ v) → f.coeff v = 0 := by
    intro v hv
    by_contra hnz
    have hsum_ge : M ≤ ∑ u : Fin N, (f.coeff u : ℝ) * x u :=
      calc M = 1 * M := (one_mul M).symm
        _ ≤ (f.coeff v : ℝ) * x v := by
            rw [hx_not v hv]
            have hpos : 1 ≤ f.coeff v := Nat.pos_of_ne_zero hnz
            cast_nlinarith
        _ ≤ ∑ u : Fin N, (f.coeff u : ℝ) * x u :=
            Finset.single_le_sum (fun u _ => mul_nonneg (Nat.cast_nonneg _) (hx_nn u))
              (Finset.mem_univ v)
    have hf_def : f.eval x = (∑ u : Fin N, (f.coeff u : ℝ) * x u) + f.const := rfl
    nlinarith
  have hf_sum : f.eval x = (∑ i : Fin k, (f.coeff (vs i) : ℝ) * ws i) + f.const := by
    have hsub : ∑ u : Fin N, (f.coeff u : ℝ) * x u =
        ∑ u ∈ Finset.univ.image vs, (f.coeff u : ℝ) * x u :=
      (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
        simp [hzero_other u fun i hi => hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)]).symm
    simp only [LinearForm.eval, hsub, Finset.sum_image (fun _ _ _ _ h => hvs h), hx_vs]
  have hdiff_zero :
      (∑ i : Fin k, ((f.coeff (vs i) : ℝ) - 1) * ws i) + f.const = 0 := by
    have hsub : ∑ i : Fin k, ((f.coeff (vs i) : ℝ) - 1) * ws i =
        (∑ i : Fin k, (f.coeff (vs i) : ℝ) * ws i) - ∑ i : Fin k, ws i := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
    linarith
  have hc1 : ∀ i : Fin k, f.coeff (vs i) = 1 :=
    scaleSeq_coeff_eq_one_of_sum_eq_zero (by omega) (fun i => hf_coeff_le (vs i)) hf_const
      hdiff_zero
  have hconst0 : f.const = 0 := by
    have hzero : ∑ i : Fin k, ((f.coeff (vs i) : ℝ) - 1) * ws i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hc1 i]; ring
    linarith
  have hfeq_target :
      f = ⟨fun v => ∑ i : Fin k, Pi.single (M := fun _ => ℕ) (vs i) 1 v, 0⟩ := by
    ext v
    · dsimp only
      by_cases hv : ∃ i : Fin k, vs i = v
      · obtain ⟨i, rfl⟩ := hv
        rw [hc1 i, Finset.sum_eq_single i
          (fun j _ hji => Pi.single_eq_of_ne (M := fun _ => ℕ) (fun h => hji (hvs h).symm) 1)
          (fun hi => absurd (Finset.mem_univ i) hi)]
        exact (Pi.single_eq_same (M := fun _ => ℕ) (vs i) 1).symm
      · push Not at hv
        rw [hzero_other v hv]
        exact (Finset.sum_eq_zero fun i _ =>
          Pi.single_eq_of_ne (M := fun _ => ℕ) (Ne.symm (hv i)) 1).symm
    · exact hconst0
  rwa [← hfeq_target]

/-- Positive multi-scale `k = 2` linear-form extraction (distinctness `v₁ ≠ v₂` follows from
`heq`). -/
theorem mem_wireForms_pairForm_of_eval_eq {N g : ℕ} {P : Program signature N g}
    {w : Wire N g} {v₁ v₂ : Fin N}
    (heq : ∀ (w₁ w₂ M : ℝ), 0 < w₁ → w₁ < w₂ → w₁ + w₂ < M →
      P.trace interpretation (fun v => if v = v₁ then w₁ else if v = v₂ then w₂ else M) w =
        w₁ + w₂) :
    LinearForm.pairForm v₁ v₂ 0 ∈ wireForms P w := by
  have h12 : v₁ ≠ v₂ := by
    intro h
    subst h
    have h1 := heq 1 2 10 zero_lt_one (by norm_num) (by norm_num)
    have h2 := heq 1 3 10 zero_lt_one (by norm_num) (by norm_num)
    have hfun :
        (fun v => if v = v₁ then (1 : ℝ) else if v = v₁ then 2 else 10) =
          (fun v => if v = v₁ then (1 : ℝ) else if v = v₁ then 3 else 10) := by
      funext v
      by_cases hv : v = v₁ <;> simp [hv]
    rw [hfun, h2] at h1
    norm_num at h1
  let vs : Fin 2 → Fin N := ![v₁, v₂]
  have hvs : Function.Injective vs := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all [vs, h12.symm]
  have h := mem_wireForms_finSum_of_eval_eq (P := P) (w := w) (vs := vs)
      fun ws M hpos hmono hM => by
    have h1 := heq (ws 0) (ws 1) M (hpos 0) (hmono (by decide : (0 : Fin 2) < 1))
      (by simpa [Fin.sum_univ_two] using hM)
    refine Eq.trans ?_ (by simpa [Fin.sum_univ_two] using h1)
    congr 1
    funext v
    by_cases hv1 : v = v₁
    · subst hv1
      simpa [vs] using hvs.extend_apply ws (fun _ => M) 0
    · by_cases hv2 : v = v₂
      · subst hv2
        simp [hv1, ← hvs.extend_apply ws (fun _ => M) 1, vs]
      · rw [Function.extend_apply' ws _ v (by rintro ⟨i, hi⟩; fin_cases i <;> simp_all [vs])]
        simp only [hv1, hv2, ↓reduceIte]
  convert h using 1
  ext v <;> simp [LinearForm.pairForm, Fin.sum_univ_two, vs]

/-! ### Single-point triple extraction and master support criterion -/

/-- **Single-point triple extraction:** if a `(min, +)` circuit `C` computes `minPlusMatMulFn`,
then for every triple `(i, k, j)` the exact linear form `A_{i, k} + B_{k, j}` (with constant `0`)
belongs to `wireForms C.program (C.outputs (finProdFinEquiv (i, j)))`. -/
theorem mem_wireForms_triple_of_computes {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    (i : Fin m) (k : Fin p) (j : Fin q) :
    LinearForm.pairForm (inputA m p q i k) (inputB m p q k j) 0 ∈
      wireForms C.program (C.outputs (finProdFinEquiv (i, j))) := by
  let vA := inputA m p q i k
  let vB := inputB m p q k j
  have hvAB : vA ≠ vB := inputA_ne_inputB i k k j
  refine mem_wireForms_pairForm_of_eval_eq fun w₁ w₂ M hw1 _ hwM => ?_
  let x : Fin (m * p + p * q) → ℝ := fun v => if v = vA then w₁ else if v = vB then w₂ else M
  have h1 := congrFun (hC x) (finProdFinEquiv (i, j))
  change C.program.trace interpretation x (C.outputs (finProdFinEquiv (i, j))) =
    minPlusMatMulFn m p q hp x (finProdFinEquiv (i, j)) at h1
  rw [h1]
  apply le_antisymm
  · have hle := minPlusMatMulFn_le hp x i k j
    have hxA : x vA = w₁ := by simp [x]
    have hxB : x vB = w₂ := by simp [x, hvAB.symm]
    change minPlusMatMulFn m p q hp x (finProdFinEquiv (i, j)) ≤ x vA + x vB at hle
    linarith
  · refine le_minPlusMatMulFn hp x i j fun r => ?_
    by_cases hrk : r = k
    · subst hrk
      have hxA : x vA = w₁ := by simp [x]
      have hxB : x vB = w₂ := by simp [x, hvAB.symm]
      change w₁ + w₂ ≤ x vA + x vB
      linarith
    · have hneA : inputA m p q i r ≠ vA := fun h => hrk (inputA_injective h).2
      have hneAB : inputA m p q i r ≠ vB := inputA_ne_inputB i r k j
      have hneBA : inputB m p q r j ≠ vA := (inputA_ne_inputB i k r j).symm
      have hneB : inputB m p q r j ≠ vB := fun h => hrk (inputB_injective h).1
      have hx1 : x (inputA m p q i r) = M := by simp [x, hneA, hneAB]
      have hx2 : x (inputB m p q r j) = M := by simp [x, hneBA, hneB]
      rw [hx1, hx2]
      linarith

/-- **Master support criterion:** every linear form `f` in the syntactic set of output `(i, j)` of
a `(min, +)` circuit computing `minPlusMatMulFn` must have positive coefficient on BOTH `A_{i, k}`
and `B_{k, j}` for some `k : Fin p`. -/
theorem exists_pair_mem_support_of_mem_output_wireForms {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    {i : Fin m} {j : Fin q} {f : LinearForm (m * p + p * q)}
    (hf : f ∈ wireForms C.program (C.outputs (finProdFinEquiv (i, j)))) :
    ∃ k : Fin p, f.coeff (inputA m p q i k) ≠ 0 ∧ f.coeff (inputB m p q k j) ≠ 0 := by
  by_contra! hall
  let M : ℝ := |f.const| + 1
  have hM_pos : 0 < M := by positivity
  let x : Fin (m * p + p * q) → ℝ := fun v =>
    if f.coeff v ≠ 0 then -M else 2 * M
  have hlow : M ≤ minPlusMatMulFn m p q hp x (finProdFinEquiv (i, j)) := by
    refine le_minPlusMatMulFn hp x i j fun k => ?_
    by_cases hA : f.coeff (inputA m p q i k) ≠ 0
    · have hB : f.coeff (inputB m p q k j) = 0 := hall k hA
      have hxA : x (inputA m p q i k) = -M := by simp [x, hA]
      have hxB : x (inputB m p q k j) = 2 * M := by simp [x, hB]
      linarith
    · have hxA : x (inputA m p q i k) = 2 * M := by simp [x, hA]
      have hxB : -M ≤ x (inputB m p q k j) := by
        dsimp only [x]
        split_ifs <;> linarith
      linarith
  have hhigh : f.eval x ≤ f.const := by
    unfold LinearForm.eval
    have hsum : ∑ v : Fin (m * p + p * q), (f.coeff v : ℝ) * x v ≤ 0 := by
      refine Finset.sum_nonpos fun v _ => ?_
      by_cases hv : f.coeff v ≠ 0
      · have hxv : x v = -M := by simp [x, hv]
        rw [hxv]
        have hnn : (0 : ℝ) ≤ f.coeff v := Nat.cast_nonneg _
        nlinarith
      · push Not at hv
        simp [hv]
    linarith
  have hle : minPlusMatMulFn m p q hp x (finProdFinEquiv (i, j)) ≤ f.eval x := by
    have h1 := congrFun (hC x) (finProdFinEquiv (i, j))
    change C.program.trace interpretation x (C.outputs (finProdFinEquiv (i, j))) = _ at h1
    rw [← h1]
    exact trace_le_eval_of_mem_wireForms C.program x hf
  have hconst_le : f.const ≤ |f.const| := le_abs_self f.const
  linarith

/-- No constant linear form can belong to any output's syntactic linear-form set. -/
theorem not_constForm_mem_output_wireForms {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    {i : Fin m} {j : Fin q} (c : ℝ) :
    LinearForm.constForm c ∉ wireForms C.program (C.outputs (finProdFinEquiv (i, j))) := by
  intro hf
  obtain ⟨k, hA, _⟩ := exists_pair_mem_support_of_mem_output_wireForms hp C hC hf
  exact hA rfl

/-- No single-variable linear form can belong to any output's syntactic linear-form set. -/
theorem not_single_mem_output_wireForms {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    {i : Fin m} {j : Fin q} {f : LinearForm (m * p + p * q)}
    (hf : f ∈ wireForms C.program (C.outputs (finProdFinEquiv (i, j))))
    (v : Fin (m * p + p * q)) (hcoeff : f.coeff = Pi.single v (1 : ℕ)) : False := by
  obtain ⟨k, hA, hB⟩ := exists_pair_mem_support_of_mem_output_wireForms hp C hC hf
  rw [hcoeff] at hA hB
  have h1 : inputA m p q i k = v := by
    by_contra hne
    exact hA (Pi.single_eq_of_ne hne 1)
  have h2 : inputB m p q k j = v := by
    by_contra hne
    exact hB (Pi.single_eq_of_ne hne 1)
  exact inputA_ne_inputB i k k j (h1.trans h2.symm)

/-- No sum of two `A`-variables can belong to any output's syntactic linear-form set. -/
theorem not_twoA_mem_output_wireForms {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    {i : Fin m} {j : Fin q} {f : LinearForm (m * p + p * q)}
    (hf : f ∈ wireForms C.program (C.outputs (finProdFinEquiv (i, j))))
    (i₁ i₂ : Fin m) (k₁ k₂ : Fin p)
    (hcoeff : f.coeff = fun v =>
      Pi.single (inputA m p q i₁ k₁) (1 : ℕ) v + Pi.single (inputA m p q i₂ k₂) (1 : ℕ) v) :
    False := by
  obtain ⟨k, _, hB⟩ := exists_pair_mem_support_of_mem_output_wireForms hp C hC hf
  rw [hcoeff] at hB
  simp only [Pi.single_eq_of_ne (inputA_ne_inputB i₁ k₁ k j).symm,
    Pi.single_eq_of_ne (inputA_ne_inputB i₂ k₂ k j).symm, add_zero, ne_eq, not_true_eq_false] at hB

/-- No sum of two `B`-variables can belong to any output's syntactic linear-form set. -/
theorem not_twoB_mem_output_wireForms {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    {i : Fin m} {j : Fin q} {f : LinearForm (m * p + p * q)}
    (hf : f ∈ wireForms C.program (C.outputs (finProdFinEquiv (i, j))))
    (k₁ k₂ : Fin p) (j₁ j₂ : Fin q)
    (hcoeff : f.coeff = fun v =>
      Pi.single (inputB m p q k₁ j₁) (1 : ℕ) v + Pi.single (inputB m p q k₂ j₂) (1 : ℕ) v) :
    False := by
  obtain ⟨k, hA, _⟩ := exists_pair_mem_support_of_mem_output_wireForms hp C hC hf
  rw [hcoeff] at hA
  simp only [Pi.single_eq_of_ne (inputA_ne_inputB i k k₁ j₁),
    Pi.single_eq_of_ne (inputA_ne_inputB i k k₂ j₂), add_zero, ne_eq, not_true_eq_false] at hA

/-- **Triple-exclusivity criterion:** any `A_{i', k₁} + B_{k₂, j'}` form appearing in output
`(i, j)` must satisfy `i' = i`, `k₁ = k₂`, and `j' = j`. -/
theorem eq_of_triple_mem_output_wireForms {m p q : ℕ} (hp : 0 < p)
    (C : Circuit signature (m * p + p * q) (m * q))
    (hC : C.Computes interpretation (minPlusMatMulFn m p q hp))
    {i i' : Fin m} {k₁ k₂ : Fin p} {j j' : Fin q} {f : LinearForm (m * p + p * q)}
    (hf : f ∈ wireForms C.program (C.outputs (finProdFinEquiv (i, j))))
    (hcoeff : f.coeff = fun v =>
      Pi.single (inputA m p q i' k₁) (1 : ℕ) v + Pi.single (inputB m p q k₂ j') (1 : ℕ) v) :
    i' = i ∧ k₁ = k₂ ∧ j' = j := by
  obtain ⟨k, hA, hB⟩ := exists_pair_mem_support_of_mem_output_wireForms hp C hC hf
  rw [hcoeff] at hA hB
  have h1 : inputA m p q i k = inputA m p q i' k₁ := by
    by_contra hne
    simp only [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (inputA_ne_inputB i k k₂ j'),
      add_zero, ne_eq, not_true_eq_false] at hA
  have h2 : inputB m p q k j = inputB m p q k₂ j' := by
    by_contra hne
    simp only [Pi.single_eq_of_ne (inputA_ne_inputB i' k₁ k j).symm, Pi.single_eq_of_ne hne,
      add_zero, ne_eq, not_true_eq_false] at hB
  obtain ⟨hi, hk₁⟩ := inputA_injective h1
  obtain ⟨hk₂, hj⟩ := inputB_injective h2
  exact ⟨hi.symm, hk₁.symm.trans hk₂, hj.symm⟩

end Cslib.Circuits.MinPlus
