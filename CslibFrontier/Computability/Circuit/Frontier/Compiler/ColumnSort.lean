/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Compiler.GraphBudget
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import CslibFrontier.Foundations.Combinatorics.ColumnSort

/-!
# Lifting sorting graph networks through column sort

An exact graph network for sorting one column can be used in four passes to sort a larger
table. Each pass can use a joint network shared over an entire batch. The fixed permutations
between passes are handled by relabeling exterior bits and have zero additional size cost.

This is the column-lift step of the many-lists reduction in
[the Lean companion](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Tagged/ColumnNetwork.lean#L406-L467)
to [OpenAI2026MatrixExponentNineFourths].
-/

namespace Cslib.Circuits.Frontier.Compiler

open Cslib.ColumnSort

/-- Sort a tuple of fixed-width binary records using the given linear order on the records. -/
@[expose] public noncomputable def sortRecordBits {n k : ℕ} [LinearOrder (Cslib.BitString k)]
    (x : Fin n × Fin k → Bool) : Fin n × Fin k → Bool :=
  let rows (i : Fin n) : Cslib.BitString k := fun b => x (i, b)
  fun p => rows (Tuple.sort rows p.1) p.2

/-- Sort the lists of fixed-width binary records within a batch. -/
@[expose] public noncomputable def batchSortRecordBits {B : Type} {n k : ℕ}
    [LinearOrder (Cslib.BitString k)] (x : B × (Fin n × Fin k) → Bool) :
    B × (Fin n × Fin k) → Bool :=
  fun p => sortRecordBits (fun q => x (p.1, q)) p.2

/-- Sort every column of every table in the batch, leaving the batch and column indices fixed. -/
@[expose] public noncomputable def columnPassRecordBits {B : Type} {c n k : ℕ}
    [LinearOrder (Cslib.BitString k)] (x : B × (Grid c n × Fin k) → Bool) :
    B × (Grid c n × Fin k) → Bool :=
  fun (b, pos, bit) => pass (fun row j => x (b, row, j)) pos bit

/-- A graph network for the joint column pass gives a graph network sorting each entire
table, with four times the original size budget. The input network may share work across
columns or across tables. -/
public theorem HasGraphNetwork.columnSort_lift {R : Type*} [CommSemiring R] {B : Type} [Finite B]
    {c n r k s : ℕ} [LinearOrder (Cslib.BitString k)] (hc : c ≤ r) (hn : n = 2 * r * c)
    (hp : HasGraphNetwork R (columnPassRecordBits (B := B) (c := c) (n := n) (k := k)) s) :
    HasGraphNetwork R (batchSortRecordBits (B := B) (n := c * n) (k := k)) (4 * s) := by
  obtain ⟨D, A, S, hfactor⟩ := factor (α := Cslib.BitString k) hc hn
  let ports (e : Equiv.Perm (Grid c n)) :=
    (Equiv.refl B).prodCongr (e.prodCongr (Equiv.refl (Fin k)))
  have hD := hp.reindex (ports D).symm (Equiv.refl _)
  have hA := hp.reindex (ports A).symm (Equiv.refl _)
  have hLast := hp.reindex (ports S) (ports S)
  let flat := (Equiv.refl B).prodCongr ((@finProdFinEquiv c n).prodCongr (Equiv.refl (Fin k)))
  have H := (((hp.comp hD).comp hA).comp hLast).reindex flat.symm flat.symm
  have HB := H.mono (show _ ≤ 4 * s by omega)
  convert HB using 1
  funext x ⟨b, p⟩
  have eq := congrFun (congrFun (hfactor (fun i j => x (b, i, j)))
    (finProdFinEquiv.symm p.1)) p.2
  simpa only [Function.comp_def, batchSortRecordBits, sortRecordBits, columnPassRecordBits, ports,
    flat, Equiv.symm_symm, Equiv.refl_apply, Equiv.refl_symm, Equiv.prodCongr_apply,
    Equiv.prodCongr_symm, Prod.map_apply', Equiv.coe_refl, id_eq, finProdFinEquiv.apply_symm_apply]
    using eq.symm

/-- Regroup a batch of short lists into tables and sort each table in four joint column passes.
Each group of `2^v` lists of length `2^w` becomes one list of length `2^(w+v)`. -/
public theorem HasGraphNetwork.columnSort_lift_pow {R : Type*} [CommSemiring R]
    {B : Type} [Finite B] {v w k s : ℕ} [LinearOrder (Cslib.BitString k)]
    (hw : 2 * v + 1 ≤ w)
    (hs : HasGraphNetwork R (batchSortRecordBits (B := B × Fin (2 ^ v)) (n := 2 ^ w) (k := k)) s) :
    HasGraphNetwork R (batchSortRecordBits (B := B) (n := 2 ^ (w + v)) (k := k)) (4 * s) := by
  have hc : 2 ^ v ≤ 2 ^ (w - v - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 2 ^ w = 2 * 2 ^ (w - v - 1) * 2 ^ v := by
    rw [← pow_succ', ← pow_add, show w - v - 1 + 1 + v = w by omega]
  let e := (Equiv.refl B).prodCongr (Equiv.prodAssoc (Fin (2 ^ v)) (Fin (2 ^ w)) (Fin k))
    |>.trans (Equiv.prodAssoc B (Fin (2 ^ v)) (Fin (2 ^ w) × Fin k)).symm
  have hp : HasGraphNetwork R
      (columnPassRecordBits (B := B) (c := 2 ^ v) (n := 2 ^ w) (k := k)) s :=
    hs.reindex e e
  rw [pow_add, mul_comm (2 ^ w)]
  exact hp.columnSort_lift hc hn

/-- Two joint column lifts suffice for a batch blowup of `2^v` with `v ≤ w + 1` when the
short lists have length `2^w` and `w ≥ 11`. The two lifts multiply the budget by sixteen. -/
public theorem HasGraphNetwork.columnSort_lift_pow_two {R : Type*} [CommSemiring R]
    {B : Type} [Finite B] {v w k s : ℕ} [LinearOrder (Cslib.BitString k)]
    (hw : 11 ≤ w) (hv : v ≤ w + 1)
    (hs : HasGraphNetwork R (batchSortRecordBits (B := B × Fin (2 ^ v)) (n := 2 ^ w) (k := k)) s) :
    HasGraphNetwork R (batchSortRecordBits (B := B) (n := 2 ^ (w + v)) (k := k)) (16 * s) := by
  -- The largest feasible first lift leaves the fewest columns for the second lift.
  let d := min v ((w - 1) / 2)
  have hfirst : 2 * d + 1 ≤ w := by
    dsimp [d]
    omega
  have hsecond : 2 * (v - d) + 1 ≤ w + d := by
    dsimp [d]
    omega
  have hsplit : v - d + d = v := Nat.sub_add_cancel (min_le_left ..)
  let batch : (B × Fin (2 ^ (v - d))) × Fin (2 ^ d) ≃ B × Fin (2 ^ v) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl B).prodCongr
      (finProdFinEquiv.trans (finCongr (by rw [← pow_add, hsplit]))))
  let e := batch.prodCongr (Equiv.refl (Fin (2 ^ w) × Fin k))
  have hp : HasGraphNetwork R
      (batchSortRecordBits (B := (B × Fin (2 ^ (v - d))) × Fin (2 ^ d))
        (n := 2 ^ w) (k := k)) s := by
    unfold batchSortRecordBits
    simpa only [batchSortRecordBits, Function.comp_def, e, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map_apply', Equiv.refl_apply, Equiv.refl_symm, Equiv.coe_refl,
      Equiv.symm_apply_apply, id_eq] using hs.reindex e e
  have h := (hp.columnSort_lift_pow hfirst).columnSort_lift_pow hsecond
  rwa [show w + d + (v - d) = w + v by omega, ← Nat.mul_assoc] at h

end Cslib.Circuits.Frontier.Compiler
