/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SignedTropical.Defs
import CslibFrontier.Computability.Circuit.CastLE
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Exact ReLU-ICNN and Maxout-ICNN embeddings into pure max-circuits

Embeddings of unrestricted signed-input Input Convex Neural Networks into pure signed-input
`max`-circuits (`G_min = ∅`):

1. **Amos–Xu–Kolter ReLU-ICNNs (`ReLUICNN`, [AmosXuKolter2017]):** `s` hidden ReLU neurons with
   nonnegative hidden-to-hidden / output weights and unrestricted signed input and skip-from-input
   weights embed with exact evaluation equivalence (`ReLUICNN.eval_toCircuit`) and pure-`max`
   complexity `2 * (s_+ + s_max + W_max) ≤ s * (s + 7)` with no input-dimension factor `N`
   (`ReLUICNN.toCircuit_complexity_le`).
2. **Input-convex maxout networks (`MaxoutICNN`):** `s` hidden maxout neurons of arbitrary positive
   ranks `r_i = rankPred i + 1` and total affine pre-activation count `N_aff = ∑ i, r_i` embed with
   exact evaluation equivalence (`MaxoutICNN.eval_toCircuit`) and pure-`max` complexity
   `s_+ + s_max + W_max ≤ N_aff ^ 2 + 2 * N_aff` (`MaxoutICNN.toCircuit_complexity_le`).

## Main definitions

* `Cslib.Circuits.SignedTropical.ReLUICNN`, `Cslib.Circuits.SignedTropical.ReLUICNN.hiddenVal`,
  `Cslib.Circuits.SignedTropical.ReLUICNN.eval`,
  `Cslib.Circuits.SignedTropical.ReLUICNN.toCircuit`
* `Cslib.Circuits.SignedTropical.MaxoutICNN`,
  `Cslib.Circuits.SignedTropical.MaxoutICNN.totalAffine`,
  `Cslib.Circuits.SignedTropical.MaxoutICNN.hiddenVal`,
  `Cslib.Circuits.SignedTropical.MaxoutICNN.eval`,
  `Cslib.Circuits.SignedTropical.MaxoutICNN.toCircuit`

## Main results

* `Cslib.Circuits.SignedTropical.ReLUICNN.eval_toCircuit`
* `Cslib.Circuits.SignedTropical.ReLUICNN.toCircuit_complexity_le`
* `Cslib.Circuits.SignedTropical.MaxoutICNN.eval_toCircuit`
* `Cslib.Circuits.SignedTropical.MaxoutICNN.toCircuit_complexity_le`

## Implementation notes

* Wire widening reuses `Wire.castSucc` (`Cslib.Computability.Circuit.Wire`) and `Wire.castLE`
  (`CslibFrontier.Computability.Circuit.CastLE`); `evalWire_gate_castLE` encapsulates wire
  preservation across appended gates.
* Both `ReLUICNN` and `MaxoutICNN` share the nonnegative weighted-sum builder `appendWeightedSum`,
  which uses `k` binary `+`-gates and zero `max`/`min` gates to accumulate `k` scaled hidden wires.

## References

* [B. Amos, L. Xu, and J. Z. Kolter, *Input Convex Neural Networks*][AmosXuKolter2017]
-/

public section

namespace Cslib.Circuits.SignedTropical

open Finset

variable {N g s : ℕ}

/-! ### Shared weighted-sum builder -/

private theorem evalWire_gate_castLE {g' : ℕ} (h : g ≤ g')
    (p : Program (signature N) N g') (l : Line (signature N) N g')
    (x : Fin N → ℝ) (w : Wire N g) :
    evalWire (p.gate l) x (Wire.castLE (Nat.le_succ_of_le h) w) =
      evalWire p x (Wire.castLE h w) := by
  cases w with
  | input i => rfl
  | gate j => exact evalWire_gate_castSucc p l x (j.castLE h)

/-- Append a nonnegative weighted sum to an accumulator wire using `k` binary `+`-gates and zero
`max`/`min` gates. -/
private def appendWeightedSum (p : Program (signature N) N g) (acc : Wire N g) :
    ∀ (k : ℕ) (w : Fin k → ℝ) (_hw : ∀ i, 0 ≤ w i), (Fin k → Wire N g) →
      Program (signature N) N (g + 2 * k)
  | 0, _, _, _ => p
  | k + 1, w, hw, src =>
    let p₁ := appendWeightedSum p acc k (fun i => w i.castSucc) (fun i => hw i.castSucc)
      (fun i => src i.castSucc)
    let acc₁ : Wire N (g + 2 * k) :=
      if hk : k = 0 then Wire.castLE (by omega) acc
      else .gate ⟨g + 2 * k - 1, by omega⟩
    let p₂ := p₁.gate ⟨.scale (w (Fin.last k)) (hw (Fin.last k)),
      fun _ => Wire.castLE (by omega) (src (Fin.last k))⟩
    p₂.gate ⟨.add, fun i => if i.val = 0 then acc₁.castSucc
      else .gate (Fin.last (g + 2 * k))⟩

private def appendWeightedSumOut (acc : Wire N g) (k : ℕ) : Wire N (g + 2 * k) :=
  if hk : k = 0 then Wire.castLE (by omega) acc
  else .gate ⟨g + 2 * k - 1, by omega⟩

private theorem evalWire_appendWeightedSum_old (p : Program (signature N) N g)
    (acc : Wire N g) (x : Fin N → ℝ) (old : Wire N g) :
    ∀ (k : ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (src : Fin k → Wire N g),
      evalWire (appendWeightedSum p acc k w hw src) x (Wire.castLE (by omega) old) =
        evalWire p x old
  | 0, _, _, _ => by cases old <;> rfl
  | k + 1, w, hw, src => by
    dsimp only [appendWeightedSum]
    rw [evalWire_gate_castLE (show g ≤ g + 2 * k + 1 by omega)]
    rw [evalWire_gate_castLE (show g ≤ g + 2 * k by omega)]
    exact evalWire_appendWeightedSum_old p acc x old k _ _ _

private theorem evalWire_appendWeightedSum_out (p : Program (signature N) N g)
    (acc : Wire N g) (x : Fin N → ℝ) :
    ∀ (k : ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (src : Fin k → Wire N g),
      evalWire (appendWeightedSum p acc k w hw src) x (appendWeightedSumOut acc k) =
        evalWire p x acc + ∑ i : Fin k, w i * evalWire p x (src i)
  | 0, _, _, _ => by
    cases acc <;> simp [appendWeightedSum, appendWeightedSumOut, Wire.castLE]
  | k + 1, w, hw, src => by
    let p₁ := appendWeightedSum p acc k (fun i => w i.castSucc) (fun i => hw i.castSucc)
      (fun i => src i.castSucc)
    let p₂ := p₁.gate ⟨.scale (w (Fin.last k)) (hw (Fin.last k)),
      fun _ => Wire.castLE (by omega) (src (Fin.last k))⟩
    have hlast : (⟨g + 2 * (k + 1) - 1, by omega⟩ : Fin (g + 2 * (k + 1))) =
        Fin.last (g + 2 * k + 1) := by
      ext
      simp only [Fin.val_last]
      omega
    -- Evaluate the final `+`-gate summing the prior accumulator and the last scaled term.
    change evalWire (p₂.gate _) x (.gate (⟨g + 2 * (k + 1) - 1, _⟩ : Fin (g + 2 * (k + 1)))) = _
    rw [hlast, evalWire_gate_last]
    simp only [interpretation, Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    have hacc : evalWire p₂ x (appendWeightedSumOut acc k).castSucc =
        evalWire p x acc + ∑ i : Fin k, w i.castSucc * evalWire p x (src i.castSucc) := by
      rw [evalWire_castSucc]
      exact evalWire_appendWeightedSum_out p acc x k _ _ _
    have hsc : evalWire p₂ x (.gate (Fin.last (g + 2 * k))) =
        w (Fin.last k) * evalWire p x (src (Fin.last k)) := by
      dsimp only [p₂]
      rw [evalWire_gate_last]
      simp only [interpretation]
      rw [evalWire_appendWeightedSum_old p acc x (src (Fin.last k)) k]
    change evalWire p₂ x (appendWeightedSumOut acc k).castSucc +
      evalWire p₂ x (.gate (Fin.last (g + 2 * k))) = _
    rw [hacc, hsc, Fin.sum_univ_castSucc]
    ring

private theorem appendWeightedSum_stats (p : Program (signature N) N g) (acc : Wire N g) :
    ∀ (k : ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (src : Fin k → Wire N g),
      addGates (appendWeightedSum p acc k w hw src) = addGates p + k ∧
      maxGates (appendWeightedSum p acc k w hw src) = maxGates p ∧
      maxWires (appendWeightedSum p acc k w hw src) = maxWires p ∧
      minGates (appendWeightedSum p acc k w hw src) = minGates p ∧
      minWires (appendWeightedSum p acc k w hw src) = minWires p ∧
      minFanInProd (appendWeightedSum p acc k w hw src) = minFanInProd p
  | 0, _, _, _ => ⟨by simp [appendWeightedSum], rfl, rfl, rfl, rfl, rfl⟩
  | k + 1, w, hw, src => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      appendWeightedSum_stats p acc k (fun i => w i.castSucc) (fun i => hw i.castSucc)
        (fun i => src i.castSucc)
    simp [appendWeightedSum, h1, h2, h3, h4, h5, h6]
    omega

private theorem appendWeightedSum_affine_stats (p : Program (signature N) N g)
    (a : Fin N → ℝ) (b : ℝ) (k : ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (src : Fin k → Wire N (g + 1)) :
    addGates (appendWeightedSum (p.gate ⟨.affine a b, Fin.elim0⟩) (.gate (Fin.last g))
        k w hw src) = addGates p + k ∧
    maxGates (appendWeightedSum (p.gate ⟨.affine a b, Fin.elim0⟩) (.gate (Fin.last g))
        k w hw src) = maxGates p ∧
    maxWires (appendWeightedSum (p.gate ⟨.affine a b, Fin.elim0⟩) (.gate (Fin.last g))
        k w hw src) = maxWires p ∧
    minGates (appendWeightedSum (p.gate ⟨.affine a b, Fin.elim0⟩) (.gate (Fin.last g))
        k w hw src) = minGates p ∧
    minWires (appendWeightedSum (p.gate ⟨.affine a b, Fin.elim0⟩) (.gate (Fin.last g))
        k w hw src) = minWires p ∧
    minFanInProd (appendWeightedSum (p.gate ⟨.affine a b, Fin.elim0⟩) (.gate (Fin.last g))
        k w hw src) = minFanInProd p := by
  simpa using appendWeightedSum_stats (p.gate ⟨.affine a b, Fin.elim0⟩)
    (.gate (Fin.last g)) k w hw src

/-! ### Amos–Xu–Kolter ReLU-ICNN model and pure max-circuit embedding -/

/-- An unrestricted signed-input **Amos–Xu–Kolter ReLU-ICNN** ([AmosXuKolter2017]) on `ℝ^N` with
`s` hidden ReLU neurons in topological order. All hidden-to-hidden and hidden-to-output weights
are nonnegative (`≥ 0`), while all direct input and skip-from-input weights `hiddenA`, `outA` are
completely unrestricted signed real vectors, and biases `hiddenB`, `outB` are arbitrary reals. -/
structure ReLUICNN (N s : ℕ) where
  /-- Nonnegative hidden-to-hidden weights `w_{ij} ≥ 0` (`j < i`). -/
  hiddenW : (i : Fin s) → Fin i.val → ℝ
  /-- Nonnegativity of hidden-to-hidden weights. -/
  hiddenW_nonneg : ∀ (i : Fin s) (j : Fin i.val), 0 ≤ hiddenW i j
  /-- Unrestricted signed input/skip weights `a_i ∈ ℝ^N`. -/
  hiddenA : Fin s → Fin N → ℝ
  /-- Arbitrary real bias `b_i ∈ ℝ`. -/
  hiddenB : Fin s → ℝ
  /-- Nonnegative output weights `w_{out, j} ≥ 0`. -/
  outW : Fin s → ℝ
  /-- Nonnegativity of output weights. -/
  outW_nonneg : ∀ j : Fin s, 0 ≤ outW j
  /-- Unrestricted signed direct input-to-output weights `a_{out} ∈ ℝ^N`. -/
  outA : Fin N → ℝ
  /-- Arbitrary real output bias `b_{out} ∈ ℝ`. -/
  outB : ℝ

/-- Evaluate hidden neuron `k` (`k < s`) of a `ReLUICNN` by well-founded recursion on `k`. -/
@[expose] noncomputable def ReLUICNN.hiddenVal (net : ReLUICNN N s) (x : Fin N → ℝ)
    (k : ℕ) (hk : k < s) : ℝ :=
  max 0 (((∑ m : Fin N, net.hiddenA ⟨k, hk⟩ m * x m) + net.hiddenB ⟨k, hk⟩) +
    ∑ j : Fin k, net.hiddenW ⟨k, hk⟩ j * net.hiddenVal x j.val (lt_trans j.isLt hk))

/-- Evaluate a `ReLUICNN` at input vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def ReLUICNN.eval (net : ReLUICNN N s) (x : Fin N → ℝ) : ℝ :=
  ((∑ m : Fin N, net.outA m * x m) + net.outB) +
    ∑ j : Fin s, net.outW j * net.hiddenVal x j.val j.isLt

private structure PartialBuild (N k : ℕ) where
  size : ℕ
  prog : Program (signature N) N size
  neuronWire : Fin k → Wire N size

private def ReLUICNN.buildPrefix (net : ReLUICNN N s) :
    ∀ k : ℕ, k ≤ s → PartialBuild N k
  | 0, _ => ⟨0, .empty, Fin.elim0⟩
  | k + 1, hk =>
    let prev := net.buildPrefix k (Nat.le_of_succ_le hk)
    let i : Fin s := ⟨k, hk⟩
    let p₁ := prev.prog.gate ⟨.affine (net.hiddenA i) (net.hiddenB i), Fin.elim0⟩
    let acc : Wire N (prev.size + 1) := .gate (Fin.last prev.size)
    let src : Fin k → Wire N (prev.size + 1) := fun j => (prev.neuronWire j).castSucc
    let p₂ := appendWeightedSum p₁ acc k (net.hiddenW i) (net.hiddenW_nonneg i) src
    let preWire := appendWeightedSumOut acc k
    let p₃ := p₂.gate ⟨.affine 0 0, Fin.elim0⟩
    let p₄ := p₃.gate ⟨.max 1, fun b => if b.val = 0 then .gate (Fin.last _)
      else preWire.castSucc⟩
    { size := prev.size + 1 + 2 * k + 2
      prog := p₄
      neuronWire := Fin.snoc (fun j => Wire.castLE (by omega) (prev.neuronWire j))
        (.gate (Fin.last _)) }

/-- Embed a `ReLUICNN` into a pure signed-input `max`-circuit (`G_min = ∅`). -/
def ReLUICNN.toCircuit (net : ReLUICNN N s) : Circuit (signature N) N 1 :=
  let pref := net.buildPrefix s le_rfl
  let p₁ := pref.prog.gate ⟨.affine net.outA net.outB, Fin.elim0⟩
  let acc : Wire N (pref.size + 1) := .gate (Fin.last pref.size)
  let src : Fin s → Wire N (pref.size + 1) := fun j => (pref.neuronWire j).castSucc
  { size := pref.size + 1 + 2 * s
    program := appendWeightedSum p₁ acc s net.outW net.outW_nonneg src
    outputs _ := appendWeightedSumOut acc s }

private theorem ReLUICNN.eval_buildPrefix (net : ReLUICNN N s) (x : Fin N → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ s) (j : Fin k),
      evalWire (net.buildPrefix k hk).prog x ((net.buildPrefix k hk).neuronWire j) =
        net.hiddenVal x j.val (lt_of_lt_of_le j.isLt hk)
  | 0, _, j => j.elim0
  | k + 1, hk, j => by
    let prev := net.buildPrefix k (Nat.le_of_succ_le hk)
    let p₁ := prev.prog.gate ⟨.affine (net.hiddenA ⟨k, hk⟩) (net.hiddenB ⟨k, hk⟩), Fin.elim0⟩
    let acc : Wire N (prev.size + 1) := .gate (Fin.last prev.size)
    let src : Fin k → Wire N (prev.size + 1) := fun j => (prev.neuronWire j).castSucc
    let p₂ := appendWeightedSum p₁ acc k (net.hiddenW ⟨k, hk⟩) (net.hiddenW_nonneg ⟨k, hk⟩) src
    let p₃ := p₂.gate ⟨.affine 0 0, Fin.elim0⟩
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · -- New hidden neuron `k`: evaluate the ReLU `max(0, pre-activation)` gate.
      change evalWire (p₃.gate _) x
        (Fin.snoc (α := fun _ => Wire N (prev.size + 1 + 2 * k + 2))
          (fun j => Wire.castLE (show prev.size ≤ prev.size + 1 + 2 * k + 2 by omega)
            (prev.neuronWire j)) (Wire.gate (Fin.last _)) (Fin.last k)) = _
      rw [Fin.snoc_last, evalWire_gate_last]
      simp only [interpretation]
      have hsup2 : ∀ f : Fin 2 → ℝ,
          Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
        intro f
        simp [Fin.univ_succ]
      rw [hsup2]
      simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      have hz : evalWire p₃ x (.gate (Fin.last (prev.size + 1 + 2 * k))) = 0 := by
        dsimp only [p₃]
        rw [evalWire_gate_last]
        simp [interpretation]
      rw [hz, evalWire_castSucc, evalWire_appendWeightedSum_out, evalWire_gate_last]
      simp only [interpretation]
      rw [ReLUICNN.hiddenVal]
      have hsum : ∑ m : Fin k, net.hiddenW ⟨k, hk⟩ m * evalWire p₁ x (src m) =
          ∑ m : Fin k, net.hiddenW ⟨k, hk⟩ m *
            net.hiddenVal x m.val (lt_trans m.isLt hk) :=
        Finset.sum_congr rfl fun m _ => by
          rw [evalWire_castSucc, net.eval_buildPrefix x k (Nat.le_of_succ_le hk) m]
      exact congrArg (max 0) (congrArg _ hsum)
    · -- Earlier hidden neuron `j' < k`: wire value is preserved through the appended block.
      dsimp only [ReLUICNN.buildPrefix]
      rw [Fin.snoc_castSucc]
      change evalWire (p₃.gate _) x (Wire.castLE _ (prev.neuronWire j')) = _
      rw [evalWire_gate_castLE (show prev.size ≤ prev.size + 1 + 2 * k + 1 by omega)]
      rw [evalWire_gate_castLE (show prev.size ≤ prev.size + 1 + 2 * k by omega)]
      have hstep : Wire.castLE (show prev.size ≤ prev.size + 1 + 2 * k by omega)
          (prev.neuronWire j') =
          Wire.castLE (show prev.size + 1 ≤ prev.size + 1 + 2 * k by omega)
            (prev.neuronWire j').castSucc := by
        cases prev.neuronWire j' <;> rfl
      rw [hstep, evalWire_appendWeightedSum_old, evalWire_castSucc]
      exact net.eval_buildPrefix x k (Nat.le_of_succ_le hk) j'

/-- Exact evaluation equivalence between a `ReLUICNN` and its pure `max`-circuit embedding. -/
theorem ReLUICNN.eval_toCircuit (net : ReLUICNN N s) (x : Fin N → ℝ) :
    evalCircuit net.toCircuit x = net.eval x := by
  rw [evalCircuit_eq_evalWire, ReLUICNN.toCircuit, evalWire_appendWeightedSum_out,
    evalWire_gate_last]
  simp only [interpretation, ReLUICNN.eval]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalWire_castSucc, net.eval_buildPrefix x s le_rfl j]

private theorem ReLUICNN.buildPrefix_stats (net : ReLUICNN N s) :
    ∀ (k : ℕ) (hk : k ≤ s),
      2 * addGates (net.buildPrefix k hk).prog = k * (k - 1) ∧
      maxGates (net.buildPrefix k hk).prog = k ∧
      maxWires (net.buildPrefix k hk).prog = 2 * k ∧
      minGates (net.buildPrefix k hk).prog = 0 ∧
      minFanInProd (net.buildPrefix k hk).prog = 1
  | 0, _ => by simp [ReLUICNN.buildPrefix]
  | k + 1, hk => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := net.buildPrefix_stats k (Nat.le_of_succ_le hk)
    obtain ⟨ha, hm, hmw, hmi, _, hq⟩ := appendWeightedSum_affine_stats
      (net.buildPrefix k (Nat.le_of_succ_le hk)).prog
      (net.hiddenA ⟨k, hk⟩) (net.hiddenB ⟨k, hk⟩) k
      (net.hiddenW ⟨k, hk⟩) (net.hiddenW_nonneg ⟨k, hk⟩)
      (fun j => ((net.buildPrefix k (Nat.le_of_succ_le hk)).neuronWire j).castSucc)
    refine ⟨?_, by simp [ReLUICNN.buildPrefix, hm, h2], ?_,
      by simp [ReLUICNN.buildPrefix, hmi, h4], by simp [ReLUICNN.buildPrefix, hq, h5]⟩
    · -- Update the triangular `+`-gate count `2 * (s_+ + k) = (k + 1) * k`.
      simp only [ReLUICNN.buildPrefix, addGates, Op.addCount, add_zero, ha]
      cases k with
      | zero =>
        simp only [zero_add, add_zero, mul_zero, Nat.zero_sub] at h1 ⊢
        omega
      | succ k' =>
        simp only [Nat.add_sub_cancel] at h1 ⊢
        rw [Nat.mul_add, h1]
        ring
    · simp only [ReLUICNN.buildPrefix, maxWires, Op.maxWireCount, add_zero, hmw, h3]
      omega

/-- Exact pure-`max` circuit complexity of `ReLUICNN.toCircuit` (zero dimension `N` factor!). -/
theorem ReLUICNN.toCircuit_complexity_le (net : ReLUICNN N s) :
    circuitMinGates net.toCircuit = 0 ∧
    circuitMinFanInProd net.toCircuit = 1 ∧
    2 * (circuitAddGates net.toCircuit + circuitMaxGates net.toCircuit +
      circuitMaxWires net.toCircuit) ≤ s * (s + 7) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := net.buildPrefix_stats s le_rfl
  obtain ⟨ha, hm, hmw, hmi, _, hq⟩ := appendWeightedSum_affine_stats
    (net.buildPrefix s le_rfl).prog net.outA net.outB s net.outW net.outW_nonneg
    (fun j => ((net.buildPrefix s le_rfl).neuronWire j).castSucc)
  refine ⟨by simp [ReLUICNN.toCircuit, hmi, h4], by simp [ReLUICNN.toCircuit, hq, h5], ?_⟩
  -- Combine hidden-layer counts with the `s` output-layer addition gates.
  dsimp only [ReLUICNN.toCircuit, circuitAddGates, circuitMaxGates, circuitMaxWires]
  rw [ha, hm, hmw, h2, h3]
  cases s with
  | zero =>
    simp only [zero_add, add_zero, mul_zero, Nat.zero_sub] at h1 ⊢
    omega
  | succ s' =>
    simp only [Nat.add_sub_cancel] at h1 ⊢
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, h1]
    exact le_of_eq (by ring)

/-! ### Input-convex maxout network model and pure max-circuit embedding -/

/-- A general signed-input **input-convex maxout network** on `ℝ^N` with `s` hidden maxout
neurons, where neuron `i` takes the maximum of `rankPred i + 1 ≥ 1` affine pre-activations with
nonnegative hidden weights and arbitrary signed input/skip weights. -/
structure MaxoutICNN (N s : ℕ) where
  /-- One less than the rank `r_i ≥ 1` of hidden neuron `i`. -/
  rankPred : Fin s → ℕ
  /-- Nonnegative hidden-to-hidden weights `w_{i, m, j} ≥ 0`. -/
  hiddenW : (i : Fin s) → Fin (rankPred i + 1) → Fin i.val → ℝ
  /-- Nonnegativity of hidden-to-hidden weights. -/
  hiddenW_nonneg : ∀ (i : Fin s) (m : Fin (rankPred i + 1)) (j : Fin i.val), 0 ≤ hiddenW i m j
  /-- Unrestricted signed input/skip weights. -/
  hiddenA : (i : Fin s) → Fin (rankPred i + 1) → Fin N → ℝ
  /-- Arbitrary real biases. -/
  hiddenB : (i : Fin s) → Fin (rankPred i + 1) → ℝ
  /-- Nonnegative output weights. -/
  outW : Fin s → ℝ
  /-- Nonnegativity of output weights. -/
  outW_nonneg : ∀ j : Fin s, 0 ≤ outW j
  /-- Unrestricted signed direct input-to-output weights. -/
  outA : Fin N → ℝ
  /-- Arbitrary real output bias. -/
  outB : ℝ

/-- Total number of affine pre-activations `N_aff = ∑_{i=1}^s r_i ≥ s`. -/
@[expose] def MaxoutICNN.totalAffine (net : MaxoutICNN N s) : ℕ :=
  ∑ i : Fin s, (net.rankPred i + 1)

/-- Evaluate hidden neuron `k` (`k < s`) of a `MaxoutICNN`. -/
@[expose] noncomputable def MaxoutICNN.hiddenVal (net : MaxoutICNN N s)
    (x : Fin N → ℝ) (k : ℕ) (hk : k < s) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m : Fin (net.rankPred ⟨k, hk⟩ + 1) =>
    ((∑ e : Fin N, net.hiddenA ⟨k, hk⟩ m e * x e) + net.hiddenB ⟨k, hk⟩ m) +
      ∑ j : Fin k, net.hiddenW ⟨k, hk⟩ m j * net.hiddenVal x j.val (lt_trans j.isLt hk)

/-- Evaluate a `MaxoutICNN` at input vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def MaxoutICNN.eval (net : MaxoutICNN N s) (x : Fin N → ℝ) : ℝ :=
  ((∑ e : Fin N, net.outA e * x e) + net.outB) +
    ∑ j : Fin s, net.outW j * net.hiddenVal x j.val j.isLt

private structure PartialBuildGe (N g k : ℕ) where
  size : ℕ
  size_ge : g ≤ size
  prog : Program (signature N) N size
  neuronWire : Fin k → Wire N size

private def appendBranches {k : ℕ} (base : Program (signature N) N g)
    (src : Fin k → Wire N g) :
    ∀ (r : ℕ) (w : Fin r → Fin k → ℝ) (_hw : ∀ m j, 0 ≤ w m j),
      (Fin r → Fin N → ℝ) → (Fin r → ℝ) → PartialBuildGe N g r
  | 0, _, _, _, _ => ⟨g, le_rfl, base, Fin.elim0⟩
  | r + 1, w, hw, a, b =>
    let prev := appendBranches base src r (fun m => w m.castSucc) (fun m => hw m.castSucc)
      (fun m => a m.castSucc) (fun m => b m.castSucc)
    let p₁ := prev.prog.gate ⟨.affine (a (Fin.last r)) (b (Fin.last r)), Fin.elim0⟩
    let acc : Wire N (prev.size + 1) := .gate (Fin.last prev.size)
    let src' : Fin k → Wire N (prev.size + 1) :=
      fun j => Wire.castLE (Nat.le_succ_of_le prev.size_ge) (src j)
    let p₂ := appendWeightedSum p₁ acc k (w (Fin.last r)) (hw (Fin.last r)) src'
    { size := prev.size + 1 + 2 * k
      size_ge := Nat.le_trans prev.size_ge (by omega)
      prog := p₂
      neuronWire := Fin.snoc (fun m => Wire.castLE (by omega) (prev.neuronWire m))
        (appendWeightedSumOut acc k) }

private theorem evalWire_appendBranches_old {k : ℕ} (base : Program (signature N) N g)
    (src : Fin k → Wire N g) (x : Fin N → ℝ) (old : Wire N g) :
    ∀ (r : ℕ) (w : Fin r → Fin k → ℝ) (hw : ∀ m j, 0 ≤ w m j)
      (a : Fin r → Fin N → ℝ) (b : Fin r → ℝ),
      evalWire (appendBranches base src r w hw a b).prog x
        (Wire.castLE (appendBranches base src r w hw a b).size_ge old) =
        evalWire base x old
  | 0, _, _, _, _ => by cases old <;> rfl
  | r + 1, w, hw, a, b => by
    let prev := appendBranches base src r (fun m => w m.castSucc) (fun m => hw m.castSucc)
      (fun m => a m.castSucc) (fun m => b m.castSucc)
    dsimp only [appendBranches]
    have hsplit : Wire.castLE
        (Nat.le_trans prev.size_ge (show prev.size ≤ prev.size + 1 + 2 * k by omega)) old =
        Wire.castLE (show prev.size + 1 ≤ prev.size + 1 + 2 * k by omega)
          (Wire.castLE (Nat.le_succ_of_le prev.size_ge) old) := by
      cases old <;> rfl
    rw [hsplit, evalWire_appendWeightedSum_old, evalWire_gate_castLE prev.size_ge]
    exact evalWire_appendBranches_old base src x old r _ _ _ _

private theorem evalWire_appendBranches_branch {k : ℕ} (base : Program (signature N) N g)
    (src : Fin k → Wire N g) (x : Fin N → ℝ) :
    ∀ (r : ℕ) (w : Fin r → Fin k → ℝ) (hw : ∀ m j, 0 ≤ w m j)
      (a : Fin r → Fin N → ℝ) (b : Fin r → ℝ) (m : Fin r),
      evalWire (appendBranches base src r w hw a b).prog x
        ((appendBranches base src r w hw a b).neuronWire m) =
        ((∑ e : Fin N, a m e * x e) + b m) + ∑ j : Fin k, w m j * evalWire base x (src j)
  | 0, _, _, _, _, m => m.elim0
  | r + 1, w, hw, a, b, m => by
    let prev := appendBranches base src r (fun m => w m.castSucc) (fun m => hw m.castSucc)
      (fun m => a m.castSucc) (fun m => b m.castSucc)
    refine Fin.lastCases ?_ (fun m' => ?_) m
    · -- New branch `r`: evaluate the appended weighted sum on `src`.
      dsimp only [appendBranches]
      rw [Fin.snoc_last, evalWire_appendWeightedSum_out, evalWire_gate_last]
      simp only [interpretation]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [evalWire_gate_castLE prev.size_ge, evalWire_appendBranches_old]
    · -- Earlier branch `m' < r`: value is preserved by the new branch's gates.
      dsimp only [appendBranches]
      rw [Fin.snoc_castSucc]
      have hsplit : Wire.castLE (show prev.size ≤ prev.size + 1 + 2 * k by omega)
          (prev.neuronWire m') =
          Wire.castLE (show prev.size + 1 ≤ prev.size + 1 + 2 * k by omega)
            (prev.neuronWire m').castSucc := by
        cases prev.neuronWire m' <;> rfl
      rw [hsplit, evalWire_appendWeightedSum_old, evalWire_castSucc]
      exact evalWire_appendBranches_branch base src x r _ _ _ _ m'

private theorem appendBranches_stats {k : ℕ} (base : Program (signature N) N g)
    (src : Fin k → Wire N g) :
    ∀ (r : ℕ) (w : Fin r → Fin k → ℝ) (hw : ∀ m j, 0 ≤ w m j)
      (a : Fin r → Fin N → ℝ) (b : Fin r → ℝ),
      addGates (appendBranches base src r w hw a b).prog = addGates base + r * k ∧
      maxGates (appendBranches base src r w hw a b).prog = maxGates base ∧
      maxWires (appendBranches base src r w hw a b).prog = maxWires base ∧
      minGates (appendBranches base src r w hw a b).prog = minGates base ∧
      minFanInProd (appendBranches base src r w hw a b).prog = minFanInProd base
  | 0, _, _, _, _ => ⟨by simp [appendBranches], rfl, rfl, rfl, rfl⟩
  | r + 1, w, hw, a, b => by
    let prev := appendBranches base src r (fun m => w m.castSucc) (fun m => hw m.castSucc)
      (fun m => a m.castSucc) (fun m => b m.castSucc)
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      appendBranches_stats base src r (fun m => w m.castSucc) (fun m => hw m.castSucc)
        (fun m => a m.castSucc) (fun m => b m.castSucc)
    obtain ⟨ha, hm, hmw, hmi, _, hq⟩ := appendWeightedSum_affine_stats prev.prog
      (a (Fin.last r)) (b (Fin.last r)) k (w (Fin.last r)) (hw (Fin.last r))
      (fun j => Wire.castLE (Nat.le_succ_of_le prev.size_ge) (src j))
    simp only [appendBranches]
    refine ⟨?_, hm.trans h2, hmw.trans h3, hmi.trans h4, hq.trans h5⟩
    rw [ha, h1]
    ring

private def MaxoutICNN.buildPrefix (net : MaxoutICNN N s) :
    ∀ k : ℕ, k ≤ s → PartialBuild N k
  | 0, _ => ⟨0, .empty, Fin.elim0⟩
  | k + 1, hk =>
    let prev := net.buildPrefix k (Nat.le_of_succ_le hk)
    let i : Fin s := ⟨k, hk⟩
    let br := appendBranches prev.prog prev.neuronWire (net.rankPred i + 1)
      (net.hiddenW i) (net.hiddenW_nonneg i) (net.hiddenA i) (net.hiddenB i)
    { size := br.size + 1
      prog := br.prog.gate ⟨.max (net.rankPred i), br.neuronWire⟩
      neuronWire := Fin.snoc
        (fun j => Wire.castLE (Nat.le_succ_of_le br.size_ge) (prev.neuronWire j))
        (.gate (Fin.last br.size)) }

/-- Embed a `MaxoutICNN` into a pure signed-input `max`-circuit (`G_min = ∅`). -/
def MaxoutICNN.toCircuit (net : MaxoutICNN N s) : Circuit (signature N) N 1 :=
  let pref := net.buildPrefix s le_rfl
  let p₁ := pref.prog.gate ⟨.affine net.outA net.outB, Fin.elim0⟩
  let acc : Wire N (pref.size + 1) := .gate (Fin.last pref.size)
  let src : Fin s → Wire N (pref.size + 1) := fun j => (pref.neuronWire j).castSucc
  { size := pref.size + 1 + 2 * s
    program := appendWeightedSum p₁ acc s net.outW net.outW_nonneg src
    outputs _ := appendWeightedSumOut acc s }

private theorem MaxoutICNN.eval_buildPrefix (net : MaxoutICNN N s) (x : Fin N → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ s) (j : Fin k),
      evalWire (net.buildPrefix k hk).prog x ((net.buildPrefix k hk).neuronWire j) =
        net.hiddenVal x j.val (lt_of_lt_of_le j.isLt hk)
  | 0, _, j => j.elim0
  | k + 1, hk, j => by
    let prev := net.buildPrefix k (Nat.le_of_succ_le hk)
    let br := appendBranches prev.prog prev.neuronWire (net.rankPred ⟨k, hk⟩ + 1)
      (net.hiddenW ⟨k, hk⟩) (net.hiddenW_nonneg ⟨k, hk⟩) (net.hiddenA ⟨k, hk⟩) (net.hiddenB ⟨k, hk⟩)
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · -- New maxout neuron `k`: take `sup'` over all `rankPred k + 1` branch wires.
      dsimp only [MaxoutICNN.buildPrefix]
      rw [Fin.snoc_last, evalWire_gate_last]
      simp only [interpretation]
      rw [MaxoutICNN.hiddenVal]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun m _ => ?_
      rw [evalWire_appendBranches_branch]
      congr 1
      refine Finset.sum_congr rfl fun t _ =>
        congrArg _ (net.eval_buildPrefix x k (Nat.le_of_succ_le hk) t)
    · -- Earlier maxout neuron `j' < k`: wire value is preserved through `br` and the `max` gate.
      dsimp only [MaxoutICNN.buildPrefix]
      rw [Fin.snoc_castSucc, evalWire_gate_castLE br.size_ge, evalWire_appendBranches_old]
      exact net.eval_buildPrefix x k (Nat.le_of_succ_le hk) j'

/-- Exact evaluation equivalence between a `MaxoutICNN` and its pure `max`-circuit embedding. -/
theorem MaxoutICNN.eval_toCircuit (net : MaxoutICNN N s) (x : Fin N → ℝ) :
    evalCircuit net.toCircuit x = net.eval x := by
  rw [evalCircuit_eq_evalWire, MaxoutICNN.toCircuit, evalWire_appendWeightedSum_out,
    evalWire_gate_last]
  simp only [interpretation, MaxoutICNN.eval]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalWire_castSucc, net.eval_buildPrefix x s le_rfl j]

private theorem MaxoutICNN.buildPrefix_stats (net : MaxoutICNN N s) :
    ∀ (k : ℕ) (hk : k ≤ s),
      addGates (net.buildPrefix k hk).prog =
        ∑ i : Fin k, (net.rankPred ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ + 1) * i.val ∧
      maxGates (net.buildPrefix k hk).prog = k ∧
      maxWires (net.buildPrefix k hk).prog =
        ∑ i : Fin k, (net.rankPred ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ + 1) ∧
      minGates (net.buildPrefix k hk).prog = 0 ∧
      minFanInProd (net.buildPrefix k hk).prog = 1
  | 0, _ => by simp [MaxoutICNN.buildPrefix]
  | k + 1, hk => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := net.buildPrefix_stats k (Nat.le_of_succ_le hk)
    obtain ⟨ha, hm, hmw, hmi, hq⟩ := appendBranches_stats
      (net.buildPrefix k (Nat.le_of_succ_le hk)).prog
      (net.buildPrefix k (Nat.le_of_succ_le hk)).neuronWire
      (net.rankPred ⟨k, hk⟩ + 1) (net.hiddenW ⟨k, hk⟩) (net.hiddenW_nonneg ⟨k, hk⟩)
      (net.hiddenA ⟨k, hk⟩) (net.hiddenB ⟨k, hk⟩)
    simp [MaxoutICNN.buildPrefix, Fin.sum_univ_castSucc, ha, hm, hmw, hmi, hq, h1, h2, h3, h4, h5]

/-- Exact pure-`max` circuit complexity of `MaxoutICNN.toCircuit`:
`s_+ + s_max + W_max ≤ N_aff ^ 2 + 2 * N_aff`. -/
theorem MaxoutICNN.toCircuit_complexity_le (net : MaxoutICNN N s) :
    circuitMinGates net.toCircuit = 0 ∧
    circuitMinFanInProd net.toCircuit = 1 ∧
    circuitAddGates net.toCircuit + circuitMaxGates net.toCircuit +
      circuitMaxWires net.toCircuit ≤ net.totalAffine ^ 2 + 2 * net.totalAffine := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := net.buildPrefix_stats s le_rfl
  obtain ⟨ha, hm, hmw, hmi, _, hq⟩ := appendWeightedSum_affine_stats
    (net.buildPrefix s le_rfl).prog net.outA net.outB s net.outW net.outW_nonneg
    (fun j => ((net.buildPrefix s le_rfl).neuronWire j).castSucc)
  refine ⟨by simp [MaxoutICNN.toCircuit, hmi, h4], by simp [MaxoutICNN.toCircuit, hq, h5], ?_⟩
  dsimp only [MaxoutICNN.toCircuit, circuitAddGates, circuitMaxGates, circuitMaxWires]
  rw [ha, hm, hmw, h1, h2, h3]
  -- Bound the hidden `+`-gate sum by `N_aff * (s - 1)` using `s ≤ N_aff`.
  have hs_le : s ≤ net.totalAffine := by
    calc s = ∑ _ : Fin s, 1 := by simp
      _ ≤ ∑ i : Fin s, (net.rankPred i + 1) := Finset.sum_le_sum fun i _ => by omega
  have hsum_eq : ∑ i : Fin s, (net.rankPred ⟨i.val, i.isLt⟩ + 1) = net.totalAffine := rfl
  have hadd_le : ∑ i : Fin s, (net.rankPred ⟨i.val, i.isLt⟩ + 1) * i.val ≤
      net.totalAffine * (s - 1) := by
    rw [MaxoutICNN.totalAffine, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by omega)
  cases s with
  | zero => simp [MaxoutICNN.totalAffine]
  | succ s' =>
    have hmul : net.totalAffine * s' + (s' + 1) ≤ net.totalAffine ^ 2 := by
      have hstep : net.totalAffine * s' + (s' + 1) ≤ net.totalAffine * (s' + 1) := by
        rw [Nat.mul_succ]
        exact Nat.add_le_add_left hs_le _
      refine hstep.trans ?_
      rw [sq]
      exact Nat.mul_le_mul_left _ hs_le
    simp only [Nat.add_sub_cancel] at hadd_le
    rw [hsum_eq]
    omega

end Cslib.Circuits.SignedTropical
