/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Query

/-!
# Generic Precomputed Four-Russians Word-RAM Lookup Tables (`FourRussiansProg`)

This umbrella module re-exports the precomputed Four-Russians bit-block lookup tables (`popcount`,
`select1`, and nibble-packed `findKick`) in contiguous `BitPackedArray`s over `Memory.Prog`,
refining `Cslib.DataStructure.Dictionary.KickTree.FourRussians` with zero `KickTree`-specific
key/hash dependencies.

## Submodules

* `FourRussiansProg.Basic`: pure lookup entries (`popcountEntry`, `select1Entry`,
  `firstZeroSliceEntry`, `nibbleSize`, `extractSubChunkEntry`, `findKickPred`, `findKickPure`),
  the 8-word layout descriptor `FRTablesParams`, regions, `FRTablesParams.Valid`, and `FRTablesRep`.
* `FourRussiansProg.Init`: three-pass initialization subroutine `initFRTablesGenProg`,
  `FRTablesInitPost`, `realizesBounded_initFRTablesGen`, and `framedTriple_initFRTablesGen`.
* `FourRussiansProg.Query`: `O(1)` lookup queries (`lookupPopcountProg`, `lookupSelect1Prog`,
  `lookupFirstZeroSliceProg`, `lookupFindKickProg`, `nibbleSizeGenProg`), `FRQuerySpec`, and their
  realization and correctness specifications.

## Main definitions

* `FRTablesParams`, `frTablesParamsWords`, `FRTablesParams.Valid`: 8-word table layout descriptor
  and disjointness/fit validity predicate.
* `FRTablesRep`, `FRTablesInitPost`, `FRQuerySpec`: representation invariant and named
  initialization/query postcondition records.
* `nibbleSize`, `nibbleSizeGenProg`: nibble length `v ↦ 0` or `Nat.log 2 v / 4 + 1`.
* `initFRTablesGenProg`, `lookupPopcountProg`, `lookupSelect1Prog`, `lookupFirstZeroSliceProg`,
  `lookupFindKickProg`: table initialization and `O(1)` lookup programs.

## Main results

* `realizesBounded_initFRTablesGen`, `framedTriple_initFRTablesGen`: initialization correctness
  (`¬ReadsWidth`) and framed heap specification for all `FourRussians` lookup tables.
* `nibbleSizeGenProg_spec`, `lookupPopcountProg_spec`, `lookupSelect1Prog_spec`,
  `lookupFirstZeroSliceProg_spec`, `lookupFindKickProg_spec`: exact pure specifications matching
  each lookup and initialization program.

## Implementation notes

* Splitting into `Basic`, `Init`, and `Query` keeps the pure representation and layout interface
  independent of `Memory.Prog` execution proofs while allowing `Init` and `Query` to elaborate in
  parallel against `Basic`.
-/
