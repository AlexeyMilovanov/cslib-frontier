/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer.WindowedInverter.Primitives
import CslibFrontier.Computability.Circuit.ReplicationDepth
import CslibFrontier.Computability.Circuit.Simps
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone Batcher odd–even sorting and top-down complement inversion

This module implements Stage 1 (bottom-up monotone Batcher odd–even merge sorting, [Batcher1968])
and Stage 4 (top-down complement-array propagation) of the windowed truncated Markov–Fischer
inverter, using zero `NOT` gates and zero constant gates.

Both stages operate on padded power-of-two arrays of length `2 ^ q`:

1. **All-levels Batcher sorter (`sortLevels`)**: recursively merges sorted sub-blocks of length
   `2 ^ ℓ` into sorted blocks of length `2 ^ (ℓ + 1)` via monotone `(a ∨ b, a ∧ b)` comparators,
   retaining every intermediate level `0, …, m` (`(m + 1) * 2 ^ q` output wires) so Stage 4 can
   invert block weights top-down.
2. **Top-down complement inverter (`topDownInvert`)**: given a shared `false` wire, all sorted
   levels `0, …, m - 1`, and the complement-sorted top level `z_m` (whose blocks hold
   `2 ^ m - blockWeight x m b` leading `true`s), refines down to `z_0`, whose `i`-th entry is
   `decide (0 < 1 - (x i).toNat) = !(x i)`.

## Main definitions

* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.blockWeight`: Hamming weight of the `b`-th
  block of length `2 ^ ℓ` inside a `2 ^ q`-bit string.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.LevelSorted`,
  `CompSorted`: level-`ℓ` descending-sorted and complement-sorted block invariants.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.sortLevels`: `0`-`NOT` all-levels
  Batcher sorting circuit.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.topDownInvert`: `0`-`NOT` top-down
  complement-propagation circuit.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.SortLevelsSpec`,
  `TopDownInvertSpec`: structured specifications for `sortLevels` and `topDownInvert`.

## Main results

* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.sortLevels_spec`: exact gate/binary cost,
  zero `NOT` cost, `∑ ℓ < m, (ℓ + 1)` depth, and `LevelSorted` invariant across all levels `ℓ ≤ m`.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.topDownInvert_spec`: exact gate/binary
  cost, zero `NOT` cost, `∑ ℓ < m, (ℓ + 2)` depth, and `CompSorted` propagation down to level `0`.
* `Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter.batcher_size_sum_le`,
  `batcher_depth_sum_le`: closed-form `O(q² · 2^q)` binary-gate and `q² + 2q` depth bounds for the
  combined Stage 1 + Stage 4 Batcher network.

## Implementation notes

The odd–even merge network uses the `0`-`NOT` single-bit comparator `maxMin = (a ∨ b, a ∧ b)`
rather than `Cslib.Circuits.Boolean.bitonicSortCircuit`, whose general record comparator introduces
`NOT` gates. Retaining all `q + 1` sorted levels in `sortLevels` avoids recomputing sub-block
sorts during the top-down complement pass.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
-/

public section

namespace Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter

open Cslib.BitString Finset

/-! ### Monotone descending Batcher odd–even merge -/

private def IsDesc {m : ℕ} (x : BitString m) (wt : ℕ) : Prop :=
  ∀ i : Fin m, x i = decide (i.val < wt)

private def oeMergeLayer (m : ℕ) (hm : 2 ≤ m) : Circuit signature (m + m) (2 * m) :=
  let pairs : Circuit signature (m + m) ((m - 1) * 2) :=
    (maxMin.replicate (m - 1)).comp (Circuit.wiring signature fun idx : Fin ((m - 1) * 2) =>
      let ab := finProdFinEquiv.symm idx
      if ab.2.val = 0 then ⟨m + ab.1.val, by omega⟩
      else ⟨ab.1.val + 1, by omega⟩)
  let ends : Circuit signature (m + m) 2 :=
    Circuit.wiring signature ![⟨0, by omega⟩, ⟨m + (m - 1), by omega⟩]
  (Circuit.wiring signature fun j : Fin (2 * m) =>
    if hj0 : j.val = 0 then Fin.castAdd ((m - 1) * 2) 0
    else if hjl : j.val = 2 * m - 1 then Fin.castAdd ((m - 1) * 2) 1
    else
      let i : Fin (m - 1) := ⟨(j.val - 1) / 2, by omega⟩
      let b : Fin 2 := ⟨(j.val - 1) % 2, by omega⟩
      Fin.natAdd 2 (finProdFinEquiv (i, b))).comp (ends.append pairs)

private structure OEMergeLayerSpec (m : ℕ) (hm : 2 ≤ m) (c : Circuit signature (m + m) (2 * m)) :
    Prop where
  size_eq : c.size = 2 * (m - 1)
  binaryCost_eq : c.program.cost binaryCost = 2 * (m - 1)
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ 1
  eval_isDesc : ∀ (ev od : BitString m) (E O : ℕ),
    IsDesc ev E → IsDesc od O → E ≤ m → O ≤ E → E ≤ O + 2 →
    IsDesc (c.eval interpretation (Fin.append ev od)) (E + O)

private theorem oeMergeLayer_spec (m : ℕ) (hm : 2 ≤ m) :
    OEMergeLayerSpec m hm (oeMergeLayer m hm) := by
  refine
    { size_eq := by simp [oeMergeLayer, Nat.mul_comm]
      binaryCost_eq := by
        simp only [oeMergeLayer, circuit_simps, Circuit.cost_program_replicate]
        simp only [cost_maxMin, binaryCost_or, binaryCost_and]
        ring
      notCost_eq := by
        simp only [oeMergeLayer, circuit_simps, Circuit.cost_program_replicate]
        simp
      depth_le := by circuit_bound [oeMergeLayer, depth_maxMin]
      eval_isDesc := ?_ }
  intro ev od E O hE hO hEm hOE hEO j
  have hL (k : Fin m) : Fin.append ev od ⟨k.val, by omega⟩ = ev k :=
    Fin.append_left ev od k
  have hR (k : Fin m) : Fin.append ev od ⟨m + k.val, by omega⟩ = od k :=
    Fin.append_right ev od k
  simp only [oeMergeLayer, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Function.comp_apply]
  split_ifs with h0 hlast
  · -- First output wire carries `ev 0`
    rw [Fin.append_left]
    change Fin.append ev od ⟨0, by omega⟩ = _
    rw [hL ⟨0, by omega⟩, hE]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    omega
  · -- Last output wire carries `od (m - 1)`
    rw [Fin.append_left]
    change Fin.append ev od ⟨m + (m - 1), by omega⟩ = _
    rw [hR ⟨m - 1, by omega⟩, hO]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    omega
  · -- Interior wire `j` comes from the `i`-th `maxMin` comparator on `(od i, ev (i + 1))`
    rw [Fin.append_right, Circuit.eval_replicate_apply]
    set i : Fin (m - 1) := ⟨(j.val - 1) / 2, by omega⟩
    have hinp0 : BitString.block
        (Fin.append ev od ∘ fun idx : Fin ((m - 1) * 2) =>
          if (finProdFinEquiv.symm idx).2.val = 0 then
            ⟨m + (finProdFinEquiv.symm idx).1.val, by omega⟩
          else ⟨(finProdFinEquiv.symm idx).1.val + 1, by omega⟩) i 0 =
        od ⟨i.val, by omega⟩ := by
      simp only [BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply,
        Fin.val_zero, ↓reduceIte]
      exact hR ⟨i.val, by omega⟩
    have hinp1 : BitString.block
        (Fin.append ev od ∘ fun idx : Fin ((m - 1) * 2) =>
          if (finProdFinEquiv.symm idx).2.val = 0 then
            ⟨m + (finProdFinEquiv.symm idx).1.val, by omega⟩
          else ⟨(finProdFinEquiv.symm idx).1.val + 1, by omega⟩) i 1 =
        ev ⟨i.val + 1, by omega⟩ := by
      simp only [BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply,
        Fin.val_one, one_ne_zero, ↓reduceIte]
      exact hL ⟨i.val + 1, by omega⟩
    have hival : i.val = (j.val - 1) / 2 := rfl
    rcases Nat.mod_two_eq_zero_or_one (j.val - 1) with hpar | hpar
    · have hb : (⟨(j.val - 1) % 2, by omega⟩ : Fin 2) = 0 := Fin.ext hpar
      rw [hb, eval_maxMin_zero, hinp0, hinp1, hO, hE]
      apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    · have hb : (⟨(j.val - 1) % 2, by omega⟩ : Fin 2) = 1 := Fin.ext hpar
      rw [hb, eval_maxMin_one, hinp0, hinp1, hO, hE]
      apply Bool.eq_iff_iff.2
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega

private def oeMergeSplit (q : ℕ) :
    Fin (2 ^ q + 2 ^ q + (2 ^ q + 2 ^ q)) → Fin (2 ^ (q + 1) + 2 ^ (q + 1)) :=
  let m := 2 ^ (q + 1)
  have hm : m = 2 * 2 ^ q := by
    dsimp only [m]
    rw [pow_succ, Nat.mul_comm]
  Fin.addCases
    (Fin.addCases (fun i : Fin (2 ^ q) => (⟨2 * i.val, by omega⟩ : Fin (m + m)))
      (fun i => ⟨m + 2 * i.val, by omega⟩))
    (Fin.addCases (fun i : Fin (2 ^ q) => (⟨2 * i.val + 1, by omega⟩ : Fin (m + m)))
      (fun i => ⟨m + (2 * i.val + 1), by omega⟩))

/-- Monotone descending Batcher odd–even merge of two sorted arrays of length `2 ^ q` [Batcher1968].
Uses zero `NOT` gates and zero constant gates. -/
private def oeMerge : (q : ℕ) → Circuit signature (2 ^ q + 2 ^ q) (2 ^ (q + 1))
  | 0 => maxMin
  | q + 1 =>
      let m := 2 ^ (q + 1)
      let hm : 2 ≤ m := by
        have : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by decide)
        dsimp [m]
        rw [pow_succ]
        omega
      let split : Circuit signature (m + m) ((2 ^ q + 2 ^ q) + (2 ^ q + 2 ^ q)) :=
        Circuit.wiring signature (oeMergeSplit q)
      have hcast : 2 ^ (q + 1 + 1) = 2 * m := by
        dsimp [m]
        rw [pow_succ, Nat.mul_comm]
      (Circuit.wiring signature (Fin.cast hcast)).comp
        ((oeMergeLayer m hm).comp (((oeMerge q).parallel (oeMerge q)).comp split))

private theorem stride_lt {q : ℕ} (i : Fin (2 ^ q)) {r : ℕ} (hr : r ≤ 1) :
    2 * i.val + r < 2 ^ (q + 1) := by
  rw [pow_succ]
  omega

private theorem isDesc_stride {q : ℕ} {a : BitString (2 ^ (q + 1))} {u : ℕ} (ha : IsDesc a u)
    (r : ℕ) (hr : r ≤ 1) :
    IsDesc (fun i : Fin (2 ^ q) => a ⟨2 * i.val + r, stride_lt i hr⟩)
      ((u + (1 - r)) / 2) := fun i => by
  dsimp only
  rw [ha]
  refine decide_eq_decide.2 ?_
  dsimp only
  omega

private theorem oeMerge_stride_append {q : ℕ} (a b : BitString (2 ^ (q + 1))) (r : ℕ)
    (hr : r ≤ 1) :
    have : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ, Nat.mul_comm]
    Fin.append a b ∘
      Fin.addCases
        (fun i : Fin (2 ^ q) => (⟨2 * i.val + r, by omega⟩ : Fin (2 ^ (q + 1) + 2 ^ (q + 1))))
        (fun i : Fin (2 ^ q) =>
          (⟨2 ^ (q + 1) + (2 * i.val + r), by omega⟩ : Fin (2 ^ (q + 1) + 2 ^ (q + 1)))) =
      Fin.append (fun i : Fin (2 ^ q) => a ⟨2 * i.val + r, stride_lt i hr⟩)
        (fun i : Fin (2 ^ q) => b ⟨2 * i.val + r, stride_lt i hr⟩) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
    exact Fin.append_left a b ⟨2 * i.val + r, stride_lt i hr⟩
  | right i =>
    simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
    exact Fin.append_right a b ⟨2 * i.val + r, stride_lt i hr⟩

private theorem oeMerge_split_even {q : ℕ} (a b : BitString (2 ^ (q + 1))) :
    (Fin.append a b ∘ oeMergeSplit q) ∘ Fin.castAdd (2 ^ q + 2 ^ q) =
      Fin.append
        (fun i : Fin (2 ^ q) => a ⟨2 * i.val + 0, stride_lt i (Nat.zero_le 1)⟩)
        (fun i : Fin (2 ^ q) => b ⟨2 * i.val + 0, stride_lt i (Nat.zero_le 1)⟩) := by
  funext i
  simpa only [oeMergeSplit, Function.comp_apply, Fin.addCases_left, Nat.add_zero] using
    congrFun (oeMerge_stride_append a b 0 (Nat.zero_le 1)) i

private theorem oeMerge_split_odd {q : ℕ} (a b : BitString (2 ^ (q + 1))) :
    (Fin.append a b ∘ oeMergeSplit q) ∘ Fin.natAdd (2 ^ q + 2 ^ q) =
      Fin.append
        (fun i : Fin (2 ^ q) => a ⟨2 * i.val + 1, stride_lt i le_rfl⟩)
        (fun i : Fin (2 ^ q) => b ⟨2 * i.val + 1, stride_lt i le_rfl⟩) := by
  funext i
  simpa only [oeMergeSplit, Function.comp_apply, Fin.addCases_right] using
    congrFun (oeMerge_stride_append a b 1 le_rfl) i

private structure OEMergeSpec (q : ℕ) (c : Circuit signature (2 ^ q + 2 ^ q) (2 ^ (q + 1))) :
    Prop where
  size_eq : c.size = 2 * (q * 2 ^ q + 1)
  binaryCost_eq : c.program.cost binaryCost = 2 * (q * 2 ^ q + 1)
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ q + 1
  eval_isDesc : ∀ (a b : BitString (2 ^ q)) (u v : ℕ),
    u ≤ 2 ^ q → v ≤ 2 ^ q → IsDesc a u → IsDesc b v →
    IsDesc (c.eval interpretation (Fin.append a b)) (u + v)

private theorem oeMerge_spec (q : ℕ) : OEMergeSpec q (oeMerge q) := by
  induction q with
  | zero =>
    -- Base case: single `maxMin` comparator on two 1-bit arrays
    refine
      { size_eq := by simp [oeMerge]
        binaryCost_eq := by simp [oeMerge]
        notCost_eq := by simp [oeMerge]
        depth_le := by rw [oeMerge, depth_maxMin]
        eval_isDesc := fun a b u v hu hv ha hb j => ?_ }
    simp only [pow_zero] at hu hv
    have h0 : Fin.append a b (0 : Fin 2) = a 0 := rfl
    have h1 : Fin.append a b (1 : Fin 2) = b 0 := rfl
    fin_cases j
    · change maxMin.eval interpretation (Fin.append a b) 0 = decide (0 < u + v)
      rw [eval_maxMin_zero, h0, h1, ha 0, hb 0]
      exact Bool.eq_iff_iff.2 (by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.val_zero]
        omega)
    · change maxMin.eval interpretation (Fin.append a b) 1 = decide (1 < u + v)
      rw [eval_maxMin_one, h0, h1, ha 0, hb 0]
      exact Bool.eq_iff_iff.2 (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.val_zero]
        omega)
  | succ q ih =>
    -- Recursive step: merge even/odd sub-arrays in parallel, then apply `oeMergeLayer`
    set m := 2 ^ (q + 1)
    have hm : 2 ≤ m := by
      have : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by decide)
      dsimp [m]
      rw [pow_succ]
      omega
    obtain ⟨hs, hb, hn, hd, he⟩ := ih
    obtain ⟨hsL, hbL, hnL, hdL, heL⟩ := oeMergeLayer_spec m hm
    have hm2 : m = 2 * 2 ^ q := by
      dsimp [m]
      rw [pow_succ, Nat.mul_comm]
    have hsum_size : 2 * (m - 1) + (2 * (q * 2 ^ q + 1) + 2 * (q * 2 ^ q + 1)) =
        2 * ((q + 1) * m + 1) := by
      have h1 : 2 * (m - 1) + 2 = 2 * m := by omega
      have h2 : 2 * (q * 2 ^ q) = q * m := by
        rw [hm2]
        ring
      linarith
    have hcost (f : Op → ℕ) : (oeMerge (q + 1)).program.cost f =
        ((oeMerge q).program.cost f + (oeMerge q).program.cost f) +
          (oeMergeLayer m hm).program.cost f := by
      simp only [oeMerge, circuit_simps, Circuit.cost_program_parallel, Nat.zero_add, Nat.add_zero]
      rfl
    refine
      { size_eq := ?_
        binaryCost_eq := ?_
        notCost_eq := by rw [hcost, hnL, hn]
        depth_le := by circuit_bound [oeMerge, Circuit.parallel]
        eval_isDesc := ?_ }
    · simp only [oeMerge, Circuit.size_comp, Circuit.size_wiring, Circuit.size_parallel, hs,
        Nat.zero_add, Nat.add_zero]
      change _ + (oeMergeLayer m _).size = 2 * ((q + 1) * m + 1)
      rw [hsL]
      linarith
    · rw [hcost, hbL, hb]
      change _ = 2 * ((q + 1) * m + 1)
      linarith
    · -- Correctness: combine even and odd merged halves via `oeMergeLayer_spec`
      intro a b u v hu hv ha hb j
      simp only [oeMerge, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_parallel,
        Function.comp_apply]
      rw [oeMerge_split_even a b, oeMerge_split_odd a b]
      have hres := heL _ _ ((u + 1) / 2 + (v + 1) / 2) (u / 2 + v / 2)
        (he _ _ _ _ (by omega) (by omega)
          (isDesc_stride ha 0 (Nat.zero_le 1)) (isDesc_stride hb 0 (Nat.zero_le 1)))
        (he _ _ _ _ (by omega) (by omega)
          (isDesc_stride ha 1 le_rfl) (isDesc_stride hb 1 le_rfl))
        (by omega) (by omega) (by omega)
        (Fin.cast (by rw [pow_succ, Nat.mul_comm]) j)
      have hsum : (u + 1) / 2 + (v + 1) / 2 + (u / 2 + v / 2) = u + v := by omega
      simpa only [hsum, Fin.val_cast] using hres

/-! ### Block weights and level-by-level Batcher sorting -/

section BlockWeights

variable {q : ℕ}

private theorem pow_split {ℓ : ℕ} (h : ℓ < q) :
    2 ^ (q - 1 - ℓ) * 2 ^ (ℓ + 1) = 2 ^ q := by
  rw [← pow_add]
  congr 1
  omega

private theorem pow_split_sum {ℓ : ℕ} (h : ℓ < q) :
    2 ^ (q - 1 - ℓ) * (2 ^ ℓ + 2 ^ ℓ) = 2 ^ q := by
  rw [← Nat.two_mul, Nat.mul_comm 2, ← pow_succ]
  exact pow_split h

private theorem mul_pow_succ_add_le {ℓ p : ℕ} (h : ℓ < q) (hp : p < 2 ^ (q - 1 - ℓ)) :
    p * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) ≤ 2 ^ q := by
  have hp1 := (Nat.mul_le_mul_right (2 ^ (ℓ + 1)) hp).trans_eq (pow_split h)
  rwa [Nat.succ_mul] at hp1

private theorem level_slice_lt {m : ℕ} (i : Fin (2 ^ q)) :
    m * 2 ^ q + i.val < (m + 1) * 2 ^ q := by
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left i.isLt _

/-- Hamming weight of the `b`-th aligned block of length `2 ^ ℓ` inside `x : BitString (2 ^ q)`. -/
@[expose] def blockWeight (x : BitString (2 ^ q)) (ℓ b : ℕ) : ℕ :=
  #{k : Fin (2 ^ ℓ) | if h : b * 2 ^ ℓ + k.val < 2 ^ q then x ⟨b * 2 ^ ℓ + k.val, h⟩ else false}

private theorem blockWeight_le (x : BitString (2 ^ q)) (ℓ b : ℕ) :
    blockWeight x ℓ b ≤ 2 ^ ℓ :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- At level `0`, `blockWeight x 0 b` is the single bit `x b` as a natural number. -/
theorem blockWeight_zero (x : BitString (2 ^ q)) (b : Fin (2 ^ q)) :
    blockWeight x 0 b.val = (x b).toNat := by
  unfold blockWeight
  cases hxb : x b <;> simp [hxb]

/-- At the root level `q`, `blockWeight x q 0` is the total Hamming weight of `x`. -/
theorem blockWeight_full (x : BitString (2 ^ q)) :
    blockWeight x q 0 = weight x := by
  unfold blockWeight weight
  congr 1
  ext k
  simp

private theorem blockWeight_succ {ℓ : ℕ} (h : ℓ < q) (x : BitString (2 ^ q))
    (b : ℕ) (hb : b < 2 ^ (q - 1 - ℓ)) :
    blockWeight x (ℓ + 1) b = blockWeight x ℓ (2 * b) + blockWeight x ℓ (2 * b + 1) := by
  have hps := pow_split h
  have htot : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ q :=
    (Nat.mul_le_mul_right _ hb).trans_eq hps
  have h2 : ∀ k : Fin (2 ^ ℓ), (2 * b) * 2 ^ ℓ + k.val < 2 ^ q := fun k => by
    have : (2 * b) * 2 ^ ℓ = b * 2 ^ (ℓ + 1) := by
      rw [pow_succ]
      ring
    have : 2 ^ ℓ ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ ℓ)
    have : b * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) = (b + 1) * 2 ^ (ℓ + 1) := by ring
    omega
  have h3 : ∀ k : Fin (2 ^ ℓ), (2 * b + 1) * 2 ^ ℓ + k.val < 2 ^ q := fun k => by
    have : (2 * b + 1) * 2 ^ ℓ + 2 ^ ℓ = (b + 1) * 2 ^ (ℓ + 1) := by
      rw [pow_succ]
      ring
    omega
  unfold blockWeight
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  let e : Fin (2 ^ ℓ + 2 ^ ℓ) ≃ Fin (2 ^ (ℓ + 1)) :=
    finCongr (by rw [pow_succ, Nat.mul_two])
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hi : b * 2 ^ (ℓ + 1) + k.val = (2 * b) * 2 ^ ℓ + k.val := by
      rw [pow_succ]
      ring
    have hk : b * 2 ^ (ℓ + 1) + k.val < 2 ^ q := hi ▸ h2 k
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, hk, h2, ↓reduceDIte]
    have hf : (⟨b * 2 ^ (ℓ + 1) + k.val, hk⟩ : Fin (2 ^ q)) = ⟨(2 * b) * 2 ^ ℓ + k.val, h2 k⟩ :=
      Fin.ext hi
    rw [hf]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hi : b * 2 ^ (ℓ + 1) + (2 ^ ℓ + k.val) = (2 * b + 1) * 2 ^ ℓ + k.val := by
      rw [pow_succ]
      ring
    have hk : b * 2 ^ (ℓ + 1) + (2 ^ ℓ + k.val) < 2 ^ q := hi ▸ h3 k
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, hk, h3, ↓reduceDIte]
    have hf : (⟨b * 2 ^ (ℓ + 1) + (2 ^ ℓ + k.val), hk⟩ : Fin (2 ^ q)) =
        ⟨(2 * b + 1) * 2 ^ ℓ + k.val, h3 k⟩ := Fin.ext hi
    rw [hf]

/-- Invariant asserting that every aligned block of length `2 ^ ℓ` in `y` is sorted in descending
order with the same Hamming weight as the corresponding block of `x`. -/
@[expose] def LevelSorted (x y : BitString (2 ^ q)) (ℓ : ℕ) : Prop :=
  ∀ (b : ℕ) (k : Fin (2 ^ ℓ)) (h : b * 2 ^ ℓ + k.val < 2 ^ q),
    y ⟨b * 2 ^ ℓ + k.val, h⟩ = decide (k.val < blockWeight x ℓ b)

/-- Invariant asserting that every aligned block of length `2 ^ ℓ` in `z` is sorted in descending
order with the complement weight `2 ^ ℓ - blockWeight x ℓ b`. -/
@[expose] def CompSorted (x z : BitString (2 ^ q)) (ℓ : ℕ) : Prop :=
  ∀ (b : ℕ) (k : Fin (2 ^ ℓ)) (h : b * 2 ^ ℓ + k.val < 2 ^ q),
    z ⟨b * 2 ^ ℓ + k.val, h⟩ = decide (k.val < 2 ^ ℓ - blockWeight x ℓ b)

end BlockWeights

private def sortStep (q ℓ : ℕ) (h : ℓ < q) : Circuit signature (2 ^ q) (2 ^ q) :=
  (Circuit.wiring signature (Fin.cast (pow_split h).symm)).comp
    (((oeMerge ℓ).replicate (2 ^ (q - 1 - ℓ))).comp
      (Circuit.wiring signature (Fin.cast (pow_split_sum h))))

private structure SortStepSpec {q ℓ : ℕ} (h : ℓ < q) (c : Circuit signature (2 ^ q) (2 ^ q)) :
    Prop where
  size_eq : c.size = ℓ * 2 ^ q + 2 ^ (q - ℓ)
  binaryCost_eq : c.program.cost binaryCost = ℓ * 2 ^ q + 2 ^ (q - ℓ)
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ ℓ + 1
  eval_levelSorted : ∀ x y : BitString (2 ^ q),
    LevelSorted x y ℓ → LevelSorted x (c.eval interpretation y) (ℓ + 1)

private theorem sortStep_spec {q ℓ : ℕ} (h : ℓ < q) :
    SortStepSpec h (sortStep q ℓ h) := by
  have hM := oeMerge_spec ℓ
  have hmul : 2 ^ (q - 1 - ℓ) * (2 * (ℓ * 2 ^ ℓ + 1)) = ℓ * 2 ^ q + 2 ^ (q - ℓ) := by
    have hps := pow_split h
    have h1 : 2 ^ (q - 1 - ℓ) * 2 = 2 ^ (q - ℓ) := by
      rw [← pow_succ]
      congr 1
      omega
    calc 2 ^ (q - 1 - ℓ) * (2 * (ℓ * 2 ^ ℓ + 1))
        = ℓ * (2 ^ (q - 1 - ℓ) * 2 ^ (ℓ + 1)) + 2 ^ (q - 1 - ℓ) * 2 := by
            rw [pow_succ]
            ring
      _ = ℓ * 2 ^ q + 2 ^ (q - ℓ) := by rw [hps, h1]
  refine
    { size_eq := by simp [sortStep, hM.size_eq, hmul]
      binaryCost_eq := by rw [sortStep, cost_wiring_replicate_wiring, hM.binaryCost_eq, hmul]
      notCost_eq := by rw [sortStep, cost_wiring_replicate_wiring, hM.notCost_eq, Nat.mul_zero]
      depth_le := (depth_wiring_replicate_wiring_le _ _ _).trans hM.depth_le
      eval_levelSorted := ?_ }
  -- Verify that block `b` at level `ℓ + 1` merges child blocks `2 * b` and `2 * b + 1`
  intro x y hy b k hbk
  have hps := pow_split h
  have hb_lt : b < 2 ^ (q - 1 - ℓ) := by
    by_contra hge
    have := Nat.mul_le_mul_right (2 ^ (ℓ + 1)) (show 2 ^ (q - 1 - ℓ) ≤ b by omega)
    omega
  have hidx : Fin.cast (pow_split h).symm ⟨b * 2 ^ (ℓ + 1) + k.val, hbk⟩ =
      finProdFinEquiv (⟨b, hb_lt⟩, k) := by
    apply Fin.ext
    simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  simp only [sortStep, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, hidx,
    Circuit.eval_replicate_apply]
  have htot : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ q := (Nat.mul_le_mul_right _ hb_lt).trans_eq hps
  have h2pow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ, Nat.mul_comm]
  let aL : BitString (2 ^ ℓ) := fun i => y ⟨(2 * b) * 2 ^ ℓ + i.val, by nlinarith [i.isLt]⟩
  let aR : BitString (2 ^ ℓ) := fun i => y ⟨(2 * b + 1) * 2 ^ ℓ + i.val, by nlinarith [i.isLt]⟩
  have hblk : BitString.block (y ∘ Fin.cast (pow_split_sum h)) ⟨b, hb_lt⟩ =
      Fin.append aL aR := by
    funext i
    cases i using Fin.addCases with
    | left i =>
      simp only [BitString.block_apply, Function.comp_apply, Fin.append_left, aL]
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_castAdd]
      ring
    | right i =>
      simp only [BitString.block_apply, Function.comp_apply, Fin.append_right, aR]
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_natAdd]
      ring
  rw [hblk, hM.eval_isDesc aL aR (blockWeight x ℓ (2 * b)) (blockWeight x ℓ (2 * b + 1))
    (blockWeight_le x ℓ (2 * b)) (blockWeight_le x ℓ (2 * b + 1))
    (fun i => hy (2 * b) i _) (fun i => hy (2 * b + 1) i _) k,
    blockWeight_succ h x b hb_lt]

/-- Outputs all `m + 1` sorted levels `0, …, m` concatenated (`(m + 1) * 2 ^ q` wires). -/
def sortLevels (q : ℕ) : (m : ℕ) → m ≤ q → Circuit signature (2 ^ q) ((m + 1) * 2 ^ q)
  | 0, _ => Circuit.wiring signature (Fin.cast (Nat.one_mul (2 ^ q)))
  | m + 1, hm =>
      let prev := sortLevels q m (by omega)
      let takeLast : Circuit signature ((m + 1) * 2 ^ q) (2 ^ q) :=
        Circuit.wiring signature fun i : Fin (2 ^ q) =>
          ⟨m * 2 ^ q + i.val, level_slice_lt i⟩
      let extend : Circuit signature ((m + 1) * 2 ^ q) ((m + 1) * 2 ^ q + 2 ^ q) :=
        (Circuit.id signature ((m + 1) * 2 ^ q)).append
          ((sortStep q m (by omega)).comp takeLast)
      (Circuit.wiring signature (Fin.cast (Nat.succ_mul (m + 1) (2 ^ q)))).comp (extend.comp prev)

/-- Specification of the all-levels Batcher sorting circuit `sortLevels q m hm`. -/
structure SortLevelsSpec (q m : ℕ) (c : Circuit signature (2 ^ q) ((m + 1) * 2 ^ q)) : Prop where
  /-- Exact gate count summed across merge levels `0, …, m - 1`. -/
  size_eq : c.size = ∑ ℓ ∈ Finset.range m, (ℓ * 2 ^ q + 2 ^ (q - ℓ))
  /-- Exact binary-gate count (all gates are binary). -/
  binaryCost_eq : c.program.cost binaryCost = ∑ ℓ ∈ Finset.range m, (ℓ * 2 ^ q + 2 ^ (q - ℓ))
  /-- Uses zero `NOT` gates. -/
  notCost_eq : c.program.cost notCost = 0
  /-- Depth bound `∑ ℓ < m, (ℓ + 1)`. -/
  depth_le : c.depth ≤ ∑ ℓ ∈ Finset.range m, (ℓ + 1)
  /-- Slice `ℓ` of the output is `LevelSorted` with respect to `x` for every `ℓ ≤ m`. -/
  eval_levelSorted : ∀ (x : BitString (2 ^ q)) (ℓ : ℕ) (hℓ : ℓ ≤ m),
    LevelSorted x (fun i : Fin (2 ^ q) =>
      c.eval interpretation x ⟨ℓ * 2 ^ q + i.val, by
        have : (ℓ + 1) * 2 ^ q ≤ (m + 1) * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        omega⟩) ℓ

/-- Full specification of `sortLevels q m hm`. -/
theorem sortLevels_spec (q m : ℕ) (hm : m ≤ q) :
    SortLevelsSpec q m (sortLevels q m hm) := by
  induction m with
  | zero =>
    refine
      { size_eq := by simp [sortLevels]
        binaryCost_eq := by
          simp only [sortLevels, circuit_simps, Finset.range_zero, Finset.sum_empty]
        notCost_eq := by simp only [sortLevels, circuit_simps]
        depth_le := by simp [sortLevels]
        eval_levelSorted := fun x ℓ hℓ b k hbk => ?_ }
    obtain rfl : ℓ = 0 := by omega
    obtain rfl : k = 0 := Fin.ext (by
      have hk := k.isLt
      simp only [pow_zero] at hk
      omega)
    simp only [sortLevels, Circuit.eval_wiring, Function.comp_apply, Fin.val_zero, Nat.zero_mul,
      Nat.zero_add, Nat.add_zero]
    have hb : b < 2 ^ q := by simpa using hbk
    rw [blockWeight_zero x ⟨b, hb⟩]
    cases hx : x ⟨b, hb⟩ <;> simp [hx]
  | succ m ih =>
    -- Append level `m + 1` produced by `sortStep q m` onto levels `0, …, m`
    obtain ⟨hs, hb, hn, hd, he⟩ := ih (by omega)
    obtain ⟨hsS, hbS, hnS, hdS, heS⟩ := sortStep_spec (q := q) (ℓ := m) (by omega)
    refine
      { size_eq := by simp [sortLevels, Circuit.id, hs, hsS, Finset.sum_range_succ]
        binaryCost_eq := by
          simp only [sortLevels, Circuit.id, circuit_simps, hb, hbS, Finset.sum_range_succ,
            Nat.zero_add, Nat.add_zero]
        notCost_eq := by
          simp only [sortLevels, Circuit.id, circuit_simps, hn, hnS, Nat.zero_add]
        depth_le := by
          rw [Finset.sum_range_succ]
          circuit_bound [sortLevels, Circuit.id]
        eval_levelSorted := ?_ }
    intro x ℓ hℓ
    by_cases hlt : ℓ ≤ m
    · -- Earlier levels `ℓ ≤ m` pass through unchanged
      have hprev := he x ℓ hlt
      intro b k hbk
      have hidx : ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val) < (m + 1) * 2 ^ q := by
        have hm1 := Nat.mul_le_mul_right (2 ^ q) (show ℓ + 1 ≤ m + 1 by omega)
        rw [Nat.succ_mul] at hm1
        omega
      have hidx2 : ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val) < (m + 1 + 1) * 2 ^ q :=
        lt_of_lt_of_le hidx (Nat.mul_le_mul_right _ (Nat.le_succ _))
      have heq : (sortLevels q (m + 1) hm).eval interpretation x
          ⟨ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), hidx2⟩ =
          (sortLevels q m (by omega)).eval interpretation x
            ⟨ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), hidx⟩ := by
        simp only [sortLevels, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
          Circuit.id, Function.comp_apply]
        have hc : Fin.cast (Nat.succ_mul (m + 1) (2 ^ q))
            ⟨ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), hidx2⟩ =
            Fin.castAdd (2 ^ q) ⟨ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), hidx⟩ := Fin.ext rfl
        rw [hc, Fin.append_left]
        rfl
      dsimp only
      rw [heq]
      exact hprev b k hbk
    · -- New top level `ℓ = m + 1` comes from `sortStep q m` applied to level `m`
      obtain rfl : ℓ = m + 1 := by omega
      have hstep := heS x _ (he x m le_rfl)
      intro b k hbk
      have hidxm : (m + 1) * 2 ^ q + (b * 2 ^ (m + 1) + k.val) < (m + 1 + 1) * 2 ^ q :=
        level_slice_lt ⟨b * 2 ^ (m + 1) + k.val, hbk⟩
      have heq : (sortLevels q (m + 1) hm).eval interpretation x
          ⟨(m + 1) * 2 ^ q + (b * 2 ^ (m + 1) + k.val), hidxm⟩ =
          (sortStep q m (by omega)).eval interpretation
            (fun i : Fin (2 ^ q) => (sortLevels q m (by omega)).eval interpretation x
              ⟨m * 2 ^ q + i.val, level_slice_lt i⟩)
            ⟨b * 2 ^ (m + 1) + k.val, hbk⟩ := by
        simp only [sortLevels, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
          Function.comp_apply]
        have hc : Fin.cast (Nat.succ_mul (m + 1) (2 ^ q))
            ⟨(m + 1) * 2 ^ q + (b * 2 ^ (m + 1) + k.val), hidxm⟩ =
            Fin.natAdd ((m + 1) * 2 ^ q) ⟨b * 2 ^ (m + 1) + k.val, hbk⟩ := Fin.ext rfl
        rw [hc, Fin.append_right]
        rfl
      dsimp only
      rw [heq]
      exact hstep b k hbk

/-! ### Top-down complement propagation -/

private theorem shift_lt_pow_add_two {ℓ : ℕ} (i : Fin (2 ^ ℓ)) :
    2 ^ ℓ + i.val < 2 ^ (ℓ + 1 + 1) := by
  rw [pow_succ, pow_succ]
  omega

private def downStepCell (ℓ : ℕ) :
    Circuit signature (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)) (2 ^ ℓ + 2 ^ ℓ) :=
  let h := 2 ^ ℓ
  let mergeFrom (isRight : Bool) :
      Circuit signature (1 + (h + h) + 2 ^ (ℓ + 1)) h :=
    let feed : Circuit signature (1 + (h + h) + 2 ^ (ℓ + 1)) (2 ^ (ℓ + 1) + 2 ^ (ℓ + 1)) :=
      Circuit.wiring signature (Fin.addCases
        (fun i : Fin (2 ^ (ℓ + 1)) =>
          if hi : i.val < h then
            if isRight then ⟨1 + h + i.val, by omega⟩ else ⟨1 + i.val, by omega⟩
          else ⟨0, by omega⟩)
        (fun i : Fin (2 ^ (ℓ + 1)) => ⟨1 + (h + h) + i.val, by omega⟩))
    (Circuit.wiring signature fun i : Fin h =>
      ⟨h + i.val, shift_lt_pow_add_two i⟩).comp ((oeMerge (ℓ + 1)).comp feed)
  (mergeFrom true).append (mergeFrom false)

private structure DownStepCellSpec (ℓ : ℕ)
    (c : Circuit signature (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)) (2 ^ ℓ + 2 ^ ℓ)) : Prop where
  size_eq : c.size = 4 * ((ℓ + 1) * 2 ^ (ℓ + 1) + 1)
  binaryCost_eq : c.program.cost binaryCost = 4 * ((ℓ + 1) * 2 ^ (ℓ + 1) + 1)
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ ℓ + 2
  eval_left : ∀ (inp : BitString (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1))) (a b : ℕ),
    inp 0 = false → a ≤ 2 ^ ℓ → b ≤ 2 ^ ℓ →
    (∀ i : Fin (2 ^ ℓ), inp ⟨1 + i.val, by omega⟩ = decide (i.val < a)) →
    (∀ i : Fin (2 ^ ℓ), inp ⟨1 + 2 ^ ℓ + i.val, by omega⟩ = decide (i.val < b)) →
    (∀ i : Fin (2 ^ (ℓ + 1)),
      inp ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + i.val, by omega⟩ = decide (i.val < 2 ^ (ℓ + 1) - (a + b))) →
    ∀ i : Fin (2 ^ ℓ), c.eval interpretation inp (Fin.castAdd (2 ^ ℓ) i) =
      decide (i.val < 2 ^ ℓ - a)
  eval_right : ∀ (inp : BitString (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1))) (a b : ℕ),
    inp 0 = false → a ≤ 2 ^ ℓ → b ≤ 2 ^ ℓ →
    (∀ i : Fin (2 ^ ℓ), inp ⟨1 + i.val, by omega⟩ = decide (i.val < a)) →
    (∀ i : Fin (2 ^ ℓ), inp ⟨1 + 2 ^ ℓ + i.val, by omega⟩ = decide (i.val < b)) →
    (∀ i : Fin (2 ^ (ℓ + 1)),
      inp ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + i.val, by omega⟩ = decide (i.val < 2 ^ (ℓ + 1) - (a + b))) →
    ∀ i : Fin (2 ^ ℓ), c.eval interpretation inp (Fin.natAdd (2 ^ ℓ) i) =
      decide (i.val < 2 ^ ℓ - b)

private theorem downStepCell_branch_eval (ℓ : ℕ)
    (inp : BitString (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1))) (a b : ℕ)
    (hz : inp 0 = false) (ha : a ≤ 2 ^ ℓ) (hb : b ≤ 2 ^ ℓ)
    (hZ : ∀ i : Fin (2 ^ (ℓ + 1)),
      inp ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + i.val, by omega⟩ = decide (i.val < 2 ^ (ℓ + 1) - (a + b)))
    (isRight : Bool) (w : ℕ) (hw : w ≤ 2 ^ ℓ)
    (hW : ∀ i : Fin (2 ^ ℓ),
      inp (if isRight then ⟨1 + 2 ^ ℓ + i.val, by omega⟩ else ⟨1 + i.val, by omega⟩) =
        decide (i.val < w))
    (i : Fin (2 ^ ℓ)) :
    ((oeMerge (ℓ + 1)).eval interpretation
      (inp ∘ Fin.addCases
        (fun k : Fin (2 ^ (ℓ + 1)) =>
          if k.val < 2 ^ ℓ then
            if isRight then ⟨1 + 2 ^ ℓ + k.val, by omega⟩ else ⟨1 + k.val, by omega⟩
          else ⟨0, by omega⟩)
        (fun k : Fin (2 ^ (ℓ + 1)) => ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + k.val, by omega⟩)))
      ⟨2 ^ ℓ + i.val, shift_lt_pow_add_two i⟩ =
      decide (i.val < 2 ^ ℓ - (a + b - w)) := by
  have hM := oeMerge_spec (ℓ + 1)
  have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, Nat.mul_two]
  let pad : BitString (2 ^ (ℓ + 1)) := fun k =>
    if k.val < 2 ^ ℓ then
      inp (if isRight then ⟨1 + 2 ^ ℓ + k.val, by omega⟩ else ⟨1 + k.val, by omega⟩)
    else inp 0
  let zVec : BitString (2 ^ (ℓ + 1)) := fun k => inp ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + k.val, by omega⟩
  have hfeed : inp ∘ Fin.addCases
      (fun k : Fin (2 ^ (ℓ + 1)) =>
        if k.val < 2 ^ ℓ then
          if isRight then ⟨1 + 2 ^ ℓ + k.val, by omega⟩ else ⟨1 + k.val, by omega⟩
        else ⟨0, by omega⟩)
      (fun k : Fin (2 ^ (ℓ + 1)) => ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + k.val, by omega⟩) =
      Fin.append pad zVec := by
    funext k
    cases k using Fin.addCases with
    | left k =>
      simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, pad]
      split_ifs <;> rfl
    | right k =>
      simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, zVec]
  have hpad : IsDesc pad w := fun k => by
    dsimp only [pad]
    by_cases hk : k.val < 2 ^ ℓ
    · simp only [hk, ↓reduceIte]
      exact hW ⟨k.val, hk⟩
    · simp only [hk, ↓reduceIte, hz]
      exact Bool.eq_iff_iff.2 (by
        simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff, not_lt]
        omega)
  rw [hfeed, hM.eval_isDesc pad zVec w (2 ^ (ℓ + 1) - (a + b)) (by omega) (Nat.sub_le _ _) hpad hZ]
  refine decide_eq_decide.2 ?_
  dsimp only
  omega

private theorem downStepCell_spec (ℓ : ℕ) : DownStepCellSpec ℓ (downStepCell ℓ) := by
  obtain ⟨hs, hb, hn, hd, _⟩ := oeMerge_spec (ℓ + 1)
  refine
    { size_eq := by
        simp [downStepCell, hs]
        omega
      binaryCost_eq := by
        simp only [downStepCell, circuit_simps, hb, Nat.zero_add, Nat.add_zero]
        omega
      notCost_eq := by simp only [downStepCell, circuit_simps, hn, Nat.zero_add]
      depth_le := by circuit_bound [downStepCell]
      eval_left := fun inp a b hz ha hb _ hR hZ i => ?_
      eval_right := fun inp a b hz ha hb hL _ hZ i => ?_ }
  · simp only [downStepCell, Circuit.eval_append, Fin.append_left, Circuit.eval_comp,
      Circuit.eval_wiring, Function.comp_apply]
    simpa [Nat.add_sub_cancel] using
      downStepCell_branch_eval ℓ inp a b hz ha hb hZ true b hb hR i
  · simp only [downStepCell, Circuit.eval_append, Fin.append_right, Circuit.eval_comp,
      Circuit.eval_wiring, Function.comp_apply]
    simpa [Nat.add_sub_cancel_left] using
      downStepCell_branch_eval ℓ inp a b hz ha hb hZ false a ha hL i

private def downStepCellInput {q ℓ : ℕ} (h : ℓ < q) (inp : BitString (1 + 2 ^ q + 2 ^ q))
    {p : ℕ} (hp : p < 2 ^ (q - 1 - ℓ)) : BitString (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)) :=
  have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, Nat.mul_two]
  have hp_le := mul_pow_succ_add_le h hp
  fun j =>
    if hj0 : j.val = 0 then inp ⟨0, by omega⟩
    else if hjl : j.val < 1 + (2 ^ ℓ + 2 ^ ℓ) then
      inp ⟨1 + p * 2 ^ (ℓ + 1) + (j.val - 1), by omega⟩
    else
      inp ⟨1 + 2 ^ q + p * 2 ^ (ℓ + 1) + (j.val - (1 + (2 ^ ℓ + 2 ^ ℓ))), by omega⟩

private def downStep (q ℓ : ℕ) (h : ℓ < q) :
    Circuit signature (1 + 2 ^ q + 2 ^ q) (2 ^ q) :=
  let r := 2 ^ (q - 1 - ℓ)
  let hps := pow_split h
  let wCell := 1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)
  let gather : Circuit signature (1 + 2 ^ q + 2 ^ q) (r * wCell) :=
    Circuit.wiring signature fun idx : Fin (r * wCell) =>
      let ab := finProdFinEquiv.symm idx
      let b := ab.1.val
      let pos := ab.2.val
      if hpos0 : pos = 0 then ⟨0, by omega⟩
      else if hposl : pos < 1 + (2 ^ ℓ + 2 ^ ℓ) then
        ⟨1 + b * 2 ^ (ℓ + 1) + (pos - 1), by
          have : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ q := (Nat.mul_le_mul_right _ ab.1.isLt).trans_eq hps
          have : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, Nat.mul_two]
          have : b * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) = (b + 1) * 2 ^ (ℓ + 1) := by ring
          omega⟩
      else
        ⟨1 + 2 ^ q + b * 2 ^ (ℓ + 1) + (pos - (1 + (2 ^ ℓ + 2 ^ ℓ))), by
          have : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ q := (Nat.mul_le_mul_right _ ab.1.isLt).trans_eq hps
          have : b * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) = (b + 1) * 2 ^ (ℓ + 1) := by ring
          have : pos < wCell := ab.2.isLt
          dsimp [wCell] at this
          omega⟩
  (Circuit.wiring signature (Fin.cast (pow_split_sum h).symm)).comp
    (((downStepCell ℓ).replicate r).comp gather)

private theorem downStep_cell_index {q ℓ : ℕ} (h : ℓ < q) (inp : BitString (1 + 2 ^ q + 2 ^ q))
    {p : ℕ} (hp : p < 2 ^ (q - 1 - ℓ)) (pos : Fin (2 ^ ℓ + 2 ^ ℓ)) :
    (downStep q ℓ h).eval interpretation inp ⟨p * (2 ^ ℓ + 2 ^ ℓ) + pos.val, by
      have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, Nat.mul_two]
      have hp_le := mul_pow_succ_add_le h hp
      have : p * (2 ^ ℓ + 2 ^ ℓ) = p * 2 ^ (ℓ + 1) := by rw [h2]
      omega⟩ = (downStepCell ℓ).eval interpretation (downStepCellInput h inp hp) pos := by
  have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, Nat.mul_two]
  have hp_le := mul_pow_succ_add_le h hp
  have hpos_lt : p * (2 ^ ℓ + 2 ^ ℓ) + pos.val < 2 ^ q := by
    have : p * (2 ^ ℓ + 2 ^ ℓ) = p * 2 ^ (ℓ + 1) := by rw [h2]
    omega
  have hc : Fin.cast (pow_split_sum h).symm ⟨p * (2 ^ ℓ + 2 ^ ℓ) + pos.val, hpos_lt⟩ =
      finProdFinEquiv (⟨p, hp⟩, pos) := by
    apply Fin.ext
    simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  simp only [downStep, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, hc,
    Circuit.eval_replicate_apply]
  congr 1
  funext j
  simp only [downStepCellInput, BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply]
  split_ifs <;> rfl

private theorem downStep_eval {q ℓ : ℕ} (h : ℓ < q) (x lvl z : BitString (2 ^ q))
    (hlvl : LevelSorted x lvl ℓ) (hz : CompSorted x z (ℓ + 1)) :
    CompSorted x ((downStep q ℓ h).eval interpretation
      (Fin.append (Fin.append (fun _ => false) lvl) z)) ℓ := by
  have hCell := downStepCell_spec ℓ
  intro b k hbk
  have hps := pow_split h
  have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, Nat.mul_two]
  set p := b / 2
  have hp : p < 2 ^ (q - 1 - ℓ) := by
    by_contra hge
    have h1 := Nat.mul_le_mul_right (2 ^ (ℓ + 1)) (show 2 ^ (q - 1 - ℓ) ≤ p by omega)
    have h2' : p * 2 ^ (ℓ + 1) ≤ b * 2 ^ ℓ :=
      calc p * 2 ^ (ℓ + 1) = (2 * p) * 2 ^ ℓ := by
            rw [h2]
            ring
        _ ≤ b * 2 ^ ℓ := Nat.mul_le_mul_right _ (by omega)
    omega
  have hp_le := mul_pow_succ_add_le h hp
  let inp : BitString (1 + 2 ^ q + 2 ^ q) := Fin.append (Fin.append (fun _ => false) lvl) z
  let cellInp := downStepCellInput h inp hp
  -- Verify the three segments of `cellInp`: constant `false`, sibling sorted blocks, parent `z`
  have hcell0 : cellInp 0 = false := by
    simp only [cellInp, downStepCellInput, Fin.val_zero, ↓reduceDIte]
    have h0 : (⟨0, by omega⟩ : Fin (1 + 2 ^ q + 2 ^ q)) =
        Fin.castAdd (2 ^ q) (Fin.castAdd (2 ^ q) 0) := Fin.ext rfl
    rw [h0]
    simp only [inp, Fin.append_left]
  have hlvl_side (r : ℕ) (hr : r ≤ 1) (i : Fin (2 ^ ℓ)) :
      cellInp ⟨1 + r * 2 ^ ℓ + i.val, by
        have := i.isLt
        have : r * 2 ^ ℓ ≤ 2 ^ ℓ := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl <;> simp
        omega⟩ = decide (i.val < blockWeight x ℓ (2 * p + r)) := by
    have hi_lt := i.isLt
    have hr2 : r * 2 ^ ℓ ≤ 2 ^ ℓ := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl <;> simp
    have hlt : (2 * p + r) * 2 ^ ℓ + i.val < 2 ^ q := by
      have : (2 * p + r) * 2 ^ ℓ = p * 2 ^ (ℓ + 1) + r * 2 ^ ℓ := by
        rw [h2]
        ring
      omega
    have hne0 : 1 + r * 2 ^ ℓ + i.val ≠ 0 := by omega
    have hlt_cell : 1 + r * 2 ^ ℓ + i.val < 1 + (2 ^ ℓ + 2 ^ ℓ) := by omega
    dsimp only [cellInp, downStepCellInput]
    simp only [hne0, hlt_cell, ↓reduceDIte]
    have hi : (⟨1 + p * 2 ^ (ℓ + 1) + (1 + r * 2 ^ ℓ + i.val - 1), by omega⟩ :
        Fin (1 + 2 ^ q + 2 ^ q)) =
        Fin.castAdd (2 ^ q) (Fin.natAdd 1 ⟨(2 * p + r) * 2 ^ ℓ + i.val, hlt⟩) := by
      apply Fin.ext
      simp only [Fin.val_castAdd, Fin.val_natAdd, h2]
      rw [Nat.add_assoc 1 (r * 2 ^ ℓ) i.val, Nat.add_sub_cancel_left]
      ring
    rw [hi]
    dsimp only [inp]
    rw [Fin.append_left, Fin.append_right]
    exact hlvl (2 * p + r) i hlt
  have hcellZ (i : Fin (2 ^ (ℓ + 1))) :
      cellInp ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + i.val, by omega⟩ =
        decide (i.val < 2 ^ (ℓ + 1) - (blockWeight x ℓ (2 * p) + blockWeight x ℓ (2 * p + 1))) := by
    have hne0 : 1 + (2 ^ ℓ + 2 ^ ℓ) + i.val ≠ 0 := by omega
    have hge_cell : ¬(1 + (2 ^ ℓ + 2 ^ ℓ) + i.val < 1 + (2 ^ ℓ + 2 ^ ℓ)) := by omega
    dsimp only [cellInp, downStepCellInput]
    simp only [hne0, hge_cell, ↓reduceDIte]
    have hlt3 : p * 2 ^ (ℓ + 1) + i.val < 2 ^ q := by omega
    have hi : (⟨1 + 2 ^ q + p * 2 ^ (ℓ + 1) +
        (1 + (2 ^ ℓ + 2 ^ ℓ) + i.val - (1 + (2 ^ ℓ + 2 ^ ℓ))), by omega⟩ :
        Fin (1 + 2 ^ q + 2 ^ q)) =
        Fin.natAdd (1 + 2 ^ q) ⟨p * 2 ^ (ℓ + 1) + i.val, hlt3⟩ := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    rw [hi]
    dsimp only [inp]
    rw [Fin.append_right, hz p i hlt3, blockWeight_succ h x p hp]
  -- Dispatch left (`b = 2 * p`) vs right (`b = 2 * p + 1`) child of cell `p`
  by_cases hpar : b % 2 = 0
  · have hb_eq : b = 2 * p := by omega
    have hval : b * 2 ^ ℓ + k.val = p * (2 ^ ℓ + 2 ^ ℓ) + (Fin.castAdd (2 ^ ℓ) k).val := by
      simp only [Fin.val_castAdd, hb_eq]
      ring
    have hfin : (⟨b * 2 ^ ℓ + k.val, hbk⟩ : Fin (2 ^ q)) =
        ⟨p * (2 ^ ℓ + 2 ^ ℓ) + (Fin.castAdd (2 ^ ℓ) k).val, hval ▸ hbk⟩ := Fin.ext hval
    rw [hfin, downStep_cell_index h inp hp (Fin.castAdd (2 ^ ℓ) k), hb_eq]
    exact hCell.eval_left cellInp (blockWeight x ℓ (2 * p)) (blockWeight x ℓ (2 * p + 1))
      hcell0 (blockWeight_le x ℓ _) (blockWeight_le x ℓ _)
      (fun i => by simpa using hlvl_side 0 (by omega) i)
      (fun i => by simpa using hlvl_side 1 le_rfl i) hcellZ k
  · have hb_eq : b = 2 * p + 1 := by omega
    have hval : b * 2 ^ ℓ + k.val = p * (2 ^ ℓ + 2 ^ ℓ) + (Fin.natAdd (2 ^ ℓ) k).val := by
      simp only [Fin.val_natAdd, hb_eq]
      ring
    have hfin : (⟨b * 2 ^ ℓ + k.val, hbk⟩ : Fin (2 ^ q)) =
        ⟨p * (2 ^ ℓ + 2 ^ ℓ) + (Fin.natAdd (2 ^ ℓ) k).val, hval ▸ hbk⟩ := Fin.ext hval
    rw [hfin, downStep_cell_index h inp hp (Fin.natAdd (2 ^ ℓ) k), hb_eq]
    exact hCell.eval_right cellInp (blockWeight x ℓ (2 * p)) (blockWeight x ℓ (2 * p + 1))
      hcell0 (blockWeight_le x ℓ _) (blockWeight_le x ℓ _)
      (fun i => by simpa using hlvl_side 0 (by omega) i)
      (fun i => by simpa using hlvl_side 1 le_rfl i) hcellZ k

private structure DownStepSpec {q ℓ : ℕ} (h : ℓ < q)
    (c : Circuit signature (1 + 2 ^ q + 2 ^ q) (2 ^ q)) : Prop where
  size_eq : c.size = 4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ)
  binaryCost_eq : c.program.cost binaryCost = 4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ)
  notCost_eq : c.program.cost notCost = 0
  depth_le : c.depth ≤ ℓ + 2
  eval_compSorted : ∀ (x lvl z : BitString (2 ^ q)),
    LevelSorted x lvl ℓ → CompSorted x z (ℓ + 1) →
    CompSorted x (c.eval interpretation (Fin.append (Fin.append (fun _ => false) lvl) z)) ℓ

private theorem downStep_spec {q ℓ : ℕ} (h : ℓ < q) :
    DownStepSpec h (downStep q ℓ h) := by
  have hCell := downStepCell_spec ℓ
  have hmul : 2 ^ (q - 1 - ℓ) * (4 * ((ℓ + 1) * 2 ^ (ℓ + 1) + 1)) =
      4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ) := by
    have hps := pow_split h
    have h1 : 2 ^ (q - 1 - ℓ) * 2 = 2 ^ (q - ℓ) := by
      rw [← pow_succ]
      congr 1
      omega
    calc 2 ^ (q - 1 - ℓ) * (4 * ((ℓ + 1) * 2 ^ (ℓ + 1) + 1))
        = 4 * (ℓ + 1) * (2 ^ (q - 1 - ℓ) * 2 ^ (ℓ + 1)) + 2 * (2 ^ (q - 1 - ℓ) * 2) := by ring
      _ = 4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ) := by rw [hps, h1]
  exact
    { size_eq := by simp [downStep, hCell.size_eq, hmul]
      binaryCost_eq := by rw [downStep, cost_wiring_replicate_wiring, hCell.binaryCost_eq, hmul]
      notCost_eq := by rw [downStep, cost_wiring_replicate_wiring, hCell.notCost_eq, Nat.mul_zero]
      depth_le := (depth_wiring_replicate_wiring_le _ _ _).trans hCell.depth_le
      eval_compSorted := downStep_eval h }

/-- Top-down single-slice inversion reading `(zero, levels_{0..m-1}, z_m)` and outputting `z_0`. -/
def topDownInvert (q : ℕ) : (m : ℕ) → m ≤ q →
    Circuit signature (1 + m * 2 ^ q + 2 ^ q) (2 ^ q)
  | 0, _ => Circuit.wiring signature fun i => Fin.natAdd (1 + 0 * 2 ^ q) i
  | m + 1, hm =>
      let keep : Circuit signature (1 + (m + 1) * 2 ^ q + 2 ^ q) (1 + m * 2 ^ q) :=
        Circuit.wiring signature fun i : Fin (1 + m * 2 ^ q) =>
          ⟨i.val, lt_of_lt_of_le i.isLt (by
            rw [Nat.succ_mul]
            exact (Nat.add_le_add_left (Nat.le_add_right _ _) 1).trans (Nat.le_add_right _ _))⟩
      let feedStep : Circuit signature (1 + (m + 1) * 2 ^ q + 2 ^ q) (1 + 2 ^ q + 2 ^ q) :=
        Circuit.wiring signature (Fin.addCases
          (Fin.addCases
            (fun _ => ⟨0, by positivity⟩)
            (fun i => ⟨1 + m * 2 ^ q + i.val, by
              have := level_slice_lt (m := m) i
              omega⟩))
          (fun i => ⟨1 + (m + 1) * 2 ^ q + i.val, by omega⟩))
      (topDownInvert q m (by omega)).comp
        (keep.append ((downStep q m (by omega)).comp feedStep))

/-- Specification of the top-down complement-propagation circuit `topDownInvert q m hm`. -/
structure TopDownInvertSpec (q m : ℕ)
    (c : Circuit signature (1 + m * 2 ^ q + 2 ^ q) (2 ^ q)) : Prop where
  /-- Exact gate count summed across levels `0, …, m - 1`. -/
  size_eq : c.size = ∑ ℓ ∈ Finset.range m, (4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ))
  /-- Exact binary-gate count (all gates are binary). -/
  binaryCost_eq : c.program.cost binaryCost =
    ∑ ℓ ∈ Finset.range m, (4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ))
  /-- Uses zero `NOT` gates. -/
  notCost_eq : c.program.cost notCost = 0
  /-- Depth bound `∑ ℓ < m, (ℓ + 2)`. -/
  depth_le : c.depth ≤ ∑ ℓ ∈ Finset.range m, (ℓ + 2)
  /-- Propagates `CompSorted` from level `m` down to level `0` given sorted levels `0, …, m - 1`. -/
  eval_compSorted : ∀ (x : BitString (2 ^ q)) (inp : BitString (1 + m * 2 ^ q + 2 ^ q)),
    inp ⟨0, by positivity⟩ = false →
    (∀ (ℓ : ℕ) (hℓ : ℓ < m),
      LevelSorted x (fun i : Fin (2 ^ q) => inp ⟨1 + ℓ * 2 ^ q + i.val, by
        have := Nat.mul_le_mul_right (2 ^ q) hℓ
        rw [Nat.succ_mul] at this
        omega⟩) ℓ) →
    CompSorted x (fun i : Fin (2 ^ q) => inp ⟨1 + m * 2 ^ q + i.val, by omega⟩) m →
    CompSorted x (c.eval interpretation inp) 0

/-- Full specification of `topDownInvert q m hm`. -/
theorem topDownInvert_spec (q m : ℕ) (hm : m ≤ q) :
    TopDownInvertSpec q m (topDownInvert q m hm) := by
  induction m with
  | zero =>
    refine
      { size_eq := by simp [topDownInvert]
        binaryCost_eq := by
          simp only [topDownInvert, circuit_simps, Finset.range_zero, Finset.sum_empty]
        notCost_eq := by simp only [topDownInvert, circuit_simps]
        depth_le := by simp [topDownInvert]
        eval_compSorted := fun x inp _ _ hz => hz }
  | succ m ih =>
    -- Run one `downStep q m` to produce `z_m`, then recurse on levels `0, …, m - 1`
    obtain ⟨hs, hb, hn, hd, he⟩ := ih (by omega)
    obtain ⟨hsS, hbS, hnS, hdS, heS⟩ := downStep_spec (q := q) (ℓ := m) (by omega)
    refine
      { size_eq := by
          simp [topDownInvert, hs, hsS, Finset.sum_range_succ]
          omega
        binaryCost_eq := by
          simp only [topDownInvert, circuit_simps, hb, hbS, Finset.sum_range_succ, Nat.zero_add]
          omega
        notCost_eq := by
          simp only [topDownInvert, circuit_simps, hn, hnS, Nat.zero_add]
        depth_le := by
          rw [Finset.sum_range_succ]
          circuit_bound [topDownInvert]
        eval_compSorted := ?_ }
    intro x inp hz hlvls hzm
    simp only [topDownInvert, Circuit.eval_comp]
    apply he x
    · simp only [Circuit.eval_append]
      have h0 : (⟨0, by positivity⟩ : Fin (1 + m * 2 ^ q + 2 ^ q)) =
          Fin.castAdd (2 ^ q) ⟨0, by positivity⟩ := Fin.ext rfl
      rw [h0, Fin.append_left]
      exact hz
    · intro ℓ hℓ b k hbk
      have hlt : 1 + ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val) < 1 + m * 2 ^ q := by
        have := Nat.mul_le_mul_right (2 ^ q) hℓ
        rw [Nat.succ_mul] at this
        omega
      have hi : (⟨1 + ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), _⟩ : Fin (1 + m * 2 ^ q + 2 ^ q)) =
          Fin.castAdd (2 ^ q) ⟨1 + ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), hlt⟩ := Fin.ext rfl
      simp only [Circuit.eval_append, hi, Fin.append_left, Circuit.eval_wiring,
        Function.comp_apply]
      exact hlvls ℓ (by omega) b k hbk
    · have hfeed : inp ∘ Fin.addCases
          (Fin.addCases (fun _ : Fin 1 => (⟨0, by positivity⟩ : Fin _))
            (fun i : Fin (2 ^ q) => ⟨1 + m * 2 ^ q + i.val, by
              have := level_slice_lt (m := m) i
              omega⟩))
          (fun i : Fin (2 ^ q) => ⟨1 + (m + 1) * 2 ^ q + i.val, by omega⟩) =
          Fin.append (Fin.append (fun _ => false)
            (fun i : Fin (2 ^ q) => inp ⟨1 + m * 2 ^ q + i.val, by
              have := level_slice_lt (m := m) i
              omega⟩))
            (fun i : Fin (2 ^ q) => inp ⟨1 + (m + 1) * 2 ^ q + i.val, by omega⟩) := by
        funext i
        cases i using Fin.addCases with
        | left i =>
          cases i using Fin.addCases with
          | left _ =>
            simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
            exact hz
          | right _ =>
            simp only [Function.comp_apply, Fin.addCases_left, Fin.addCases_right,
              Fin.append_left, Fin.append_right]
        | right _ =>
          simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
      intro b k hbk
      have hi : (⟨1 + m * 2 ^ q + (b * 2 ^ m + k.val), _⟩ : Fin (1 + m * 2 ^ q + 2 ^ q)) =
          Fin.natAdd (1 + m * 2 ^ q) ⟨b * 2 ^ m + k.val, hbk⟩ := Fin.ext rfl
      simp only [Circuit.eval_append, hi, Fin.append_right, Circuit.eval_comp,
        Circuit.eval_wiring, hfeed]
      exact heS x _ _ (hlvls m (Nat.lt_succ_self m)) hzm b k hbk

/-! ### Arithmetic bounds for the Batcher stages -/

section ArithmeticBounds

variable (q : ℕ)

private theorem sum_pow_sub_le :
    ∑ ℓ ∈ Finset.range q, 2 ^ (q - ℓ) ≤ 2 * 2 ^ q := by
  suffices h : ∑ ℓ ∈ Finset.range q, 2 ^ (q - ℓ) + 2 = 2 * 2 ^ q by omega
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ]
    have hs : ∑ ℓ ∈ Finset.range q, 2 ^ (q + 1 - ℓ) =
        2 * ∑ ℓ ∈ Finset.range q, 2 ^ (q - ℓ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Finset.mem_range] at hℓ
      rw [Nat.succ_sub (Nat.le_of_lt hℓ), pow_succ, Nat.mul_comm]
    rw [hs, Nat.add_sub_cancel_left, pow_one, pow_succ]
    omega

/-- Combined binary-gate bound for `sortLevels q q` and `topDownInvert q q`. -/
theorem batcher_size_sum_le :
    (∑ ℓ ∈ Finset.range q, (ℓ * 2 ^ q + 2 ^ (q - ℓ))) +
      (∑ ℓ ∈ Finset.range q, (4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ))) ≤
    (5 * 2 ^ q * q ^ 2 + 3 * 2 ^ q * q) / 2 + 6 * 2 ^ q := by
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have h1 : (∑ ℓ ∈ Finset.range q, ℓ) * 2 = q * (q - 1) := Finset.sum_range_id_mul_two q
  have h2 : (∑ ℓ ∈ Finset.range q, (ℓ + 1)) * 2 = (q + 1) * q := by
    simpa only [Finset.sum_range_succ', Nat.add_zero, Nat.add_sub_cancel] using
      Finset.sum_range_id_mul_two (q + 1)
  have h3 := sum_pow_sub_le q
  have hlin : 2 * ((∑ ℓ ∈ Finset.range q, ℓ) * 2 ^ q +
      4 * (∑ ℓ ∈ Finset.range q, (ℓ + 1)) * 2 ^ q) ≤
      5 * 2 ^ q * q ^ 2 + 3 * 2 ^ q * q := by
    have ha : 2 * ((∑ ℓ ∈ Finset.range q, ℓ) * 2 ^ q) = q * (q - 1) * 2 ^ q := by
      calc _ = ((∑ ℓ ∈ Finset.range q, ℓ) * 2) * 2 ^ q := by ring
        _ = q * (q - 1) * 2 ^ q := by rw [h1]
    have hb : 2 * (4 * (∑ ℓ ∈ Finset.range q, (ℓ + 1)) * 2 ^ q) = 4 * ((q + 1) * q) * 2 ^ q := by
      calc _ = 4 * ((∑ ℓ ∈ Finset.range q, (ℓ + 1)) * 2) * 2 ^ q := by ring
        _ = 4 * ((q + 1) * q) * 2 ^ q := by rw [h2]
    rw [Nat.mul_add, ha, hb]
    cases q with
    | zero => simp
    | succ q =>
      simp only [Nat.add_sub_cancel]
      exact le_of_eq (by ring)
  omega

/-- Combined depth sum for `sortLevels q q` and `topDownInvert q q`. -/
theorem batcher_depth_sum_le :
    (∑ ℓ ∈ Finset.range q, (ℓ + 1)) + (∑ ℓ ∈ Finset.range q, (ℓ + 2)) = q ^ 2 + 2 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

end ArithmeticBounds

end Cslib.Circuits.Boolean.MarkovFischer.WindowedInverter
