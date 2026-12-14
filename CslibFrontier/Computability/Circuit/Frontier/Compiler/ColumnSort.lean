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
[the Lean companion](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Tagged/ColumnNetwork.lean#L406-L435)
to [OpenAI2026MatrixExponentNineFourths].
-/

namespace Cslib.Circuits.Frontier.Compiler

open Cslib.ColumnSort

/-- Sort a tuple of fixed-width binary records using the given linear order on the records. -/
@[expose] public noncomputable def sortRecordBits {n k : ℕ} [LinearOrder (Cslib.BitString k)]
    (x : Fin n × Fin k → Bool) : Fin n × Fin k → Bool :=
  let rows (i : Fin n) : Cslib.BitString k := fun b => x (i, b)
  fun p => rows (Tuple.sort rows p.1) p.2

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
    HasGraphNetwork R (fun (x : B × (Fin (c * n) × Fin k) → Bool) (b, p) =>
      sortRecordBits (fun q => x (b, q)) p) (4 * s) := by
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
  simpa only [Function.comp_def, sortRecordBits, columnPassRecordBits, ports, flat,
    Equiv.symm_symm, Equiv.refl_apply, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.prodCongr_symm,
    Prod.map_apply', Equiv.coe_refl, id_eq, finProdFinEquiv.apply_symm_apply]
    using eq.symm

end Cslib.Circuits.Frontier.Compiler
