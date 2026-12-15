/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.Operations
import Mathlib.Algebra.BigOperators.Fin

/-!
# Concatenation law for `BitString.listXor`

Splitting a list of bit-strings at `++` computes the two-word `BitString.listXor` of the two halves
(`Cslib.BitString.listXor_append`).

## Main results

* `Cslib.BitString.listXor_append`: `BitString.listXor` distributes over list concatenation `++`.
-/

public section

namespace Cslib.BitString

/-- `BitString.listXor` distributes over list concatenation `++` as a two-word XOR. -/
theorem listXor_append (m : ℕ) (xs ys : List (List Bool)) :
    listXor m (xs ++ ys) = listXor m [listXor m xs, listXor m ys] := by
  have hsum (zs : List (List Bool)) :
      listXor m zs = List.ofFn (zs.map (ofList m)).sum := by
    have h1 := listXor_eq_ofFn_sum m (fun i : Fin zs.length => zs[i.val])
    rw [List.ofFn_getElem, ← List.sum_ofFn] at h1
    simpa [List.ofFn_getElem_eq_map] using h1
  rw [hsum (xs ++ ys), listXor_pair, List.map_append, List.sum_append, hsum xs, hsum ys,
    ofList_ofFn, ofList_ofFn]

end Cslib.BitString
