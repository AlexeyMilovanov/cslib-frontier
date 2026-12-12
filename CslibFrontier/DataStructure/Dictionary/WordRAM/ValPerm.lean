/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Cycle
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Realize
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Packed
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Merge

/-!
# Two-Pass In-Place Value Permutation and Sorted-Merge Pointer Builder

Implements and certifies a generic higher-order two-pass in-place value permutation routine
(`twoPassValPermProg`) via `SlotRelocSpec`, its concrete bit-packed specialization
(`permutePackedProg`), and a sorted two-pointer merge that constructs bit-packed `next`/`prev`
partial-bijection arrays (`buildNextPrevMergeProg`).

This umbrella module re-exports the focused submodules under `ValPerm`:

* `ValPerm.Basic`: array layouts (`ValPermArrays`), partial-bijection graph predicates
  (`EncPtrs`, `ValPermGraph`, `ValPermArraysValid`), relocation interface (`SlotRelocSpec`),
  the two-pass program (`twoPassValPermProg`), its precondition (`TwoPassValPermPre`), and
  shared `done`-bitmap helpers.
* `ValPerm.OpenPath`: Pass 1 correctness and cost proof for open-path chains.
* `ValPerm.Cycle`: Pass 2 cycle rotation proof and top-level framed correctness triple
  (`twoPassValPermProg_framedTriple`).
* `ValPerm.Realize`: exact-basis Word-RAM realization (`realizes_twoPassValPermProg`).
* `ValPerm.Packed`: concrete bit-packed value-array specialization (`permutePackedProg`,
  `permutePackedProg_framedTriple`, `realizes_permutePackedProg`).
* `ValPerm.Merge`: sorted two-pointer merge constructing the `next`/`prev` partial-bijection
  arrays (`buildNextPrevMergeProg`, `buildNextPrevMergeProg_framedTriple`,
  `realizes_buildNextPrevMergeProg`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ValPermArrays`,
  `Cslib.DataStructure.Dictionary.WordRAM.PackedPermEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.NextPrevMergeEnv`: Word-RAM environment structures.
* `Cslib.DataStructure.Dictionary.WordRAM.EncPtrs`: bit-packed optional pointer encoding.
* `Cslib.DataStructure.Dictionary.WordRAM.ValPermGraph`,
  `Cslib.DataStructure.Dictionary.WordRAM.ValPermArraysValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.SlotRelocSpec`,
  `Cslib.DataStructure.Dictionary.WordRAM.TwoPassValPermPre`,
  `Cslib.DataStructure.Dictionary.WordRAM.NextPrevMergeValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.BuildNextPrevMergePre`: graph, relocation, and merge
  specifications.
* `Cslib.DataStructure.Dictionary.WordRAM.twoPassValPermProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.permutePackedProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.buildNextPrevMergeProg`: `Memory.Prog` algorithms.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.twoPassValPermProg_framedTriple`,
  `Cslib.DataStructure.Dictionary.WordRAM.realizes_twoPassValPermProg`: framed triple and exact
  realization for `twoPassValPermProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.permutePackedProg_framedTriple`,
  `Cslib.DataStructure.Dictionary.WordRAM.realizes_permutePackedProg`: framed triple and exact
  realization for `permutePackedProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.buildNextPrevMergeProg_framedTriple`,
  `Cslib.DataStructure.Dictionary.WordRAM.realizes_buildNextPrevMergeProg`: framed triple and
  exact realization for `buildNextPrevMergeProg`.

## Implementation notes

The two-pass algorithm decomposes any partial bijection on `Fin len` into maximal open paths
(handled in Pass 1 by scanning sinks `next[k] = none` and walking backwards via `prev`) and
disjoint directed cycles (handled in Pass 2 by saving the cycle entry's payload, shifting along
`prev`, and closing the cycle). Keeping the open-path, cycle, realization, packed-array, and
sorted-merge proofs in separate submodules keeps each file self-contained and allows the
realization and merge proofs to compile in parallel with the Hoare-logic proofs.
-/
