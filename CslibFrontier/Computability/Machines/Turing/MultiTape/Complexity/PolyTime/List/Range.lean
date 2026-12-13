/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Ranges with binary entries

`List.range n` for a unary `n`, with its entries written in binary: the unary range
`Turing.MultiTapeTM.ComputableInPolyTime.range` followed by the unary-to-binary conversion of each
entry. It sits beside the list API, rather than in it, so that only its clients import it.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.range_binary`: `List.range` from `encUnary` to
  `encList encNat`.
* `Turing.MultiTapeTM.ComputableInPolyTime.range_binary'`: composition rule for `List.range (n x)`
  from a computed unary count.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- A unary-funded range can be enumerated with binary-encoded entries in polynomial time. -/
theorem range_binary : ComputableInPolyTime List.range encUnary (encList encNat) := by
  simpa [Function.comp_def] using
    (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp ComputableInPolyTime.range

/-- Enumerating `List.range (n x)` with binary-encoded entries from a computed unary count is
polynomial-time. Kept off global `@[fun_prop]` so unary `List.range` callers incur no extra
`fun_prop` search branch. -/
theorem range_binary' {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => List.range (n x)) enc (encList encNat) := by
  simpa only [Function.comp_def] using range_binary.comp hn

end Turing.MultiTapeTM.ComputableInPolyTime
