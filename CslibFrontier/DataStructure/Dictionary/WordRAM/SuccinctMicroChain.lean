/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctMicroChain.Access
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctMicroChain.Chain
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctMicroChain.Ops
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctMicroChain.Search
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctSlabOps

/-!
# Per-Micro-Bucket Doubly-Linked Chains and Phase 1 Search in `Memory.Prog`

This umbrella module re-exports the `LocalMeta` doubly-linked list primitives, pure chain
invariants, `O(1)` chain mutation programs, and Phase 1 micro-chain search in `Memory.Prog`,
certified via the `realize` tactic.

## Submodules

* `SuccinctMicroChain.Access`: functional views (`lmHead`, `lmPrev`, `lmNext`), `O(1)` read/write
  accessors (`readLMHeadProg`, `writeLMHeadProg`, `readLMPrevProg`, `writeLMPrevProg`,
  `readLMNextProg`, `writeLMNextProg`), their `Realizes .exact` certificates, `LmFrame`, and
  disjoint-field frame lemmas.
* `SuccinctMicroChain.Chain`: pure doubly-linked chain invariants (`IsDLChainAux`, `IsDLChain`),
  structural bounds (`nodup`, `length_le`, pointer bounds), and pure preservation under prepend
  (`isDLChain_prepend`) and unlink (`isDLChain_unlink`).
* `SuccinctMicroChain.Ops`: `O(1)` `Memory.Prog` prepend (`lmPrependProg`) and unlink
  (`lmUnlinkProg`) with named precondition structures (`LMPrependPre`, `LMUnlinkPre`),
  `Realizes .exact` certificates, and pure state effects.
* `SuccinctMicroChain.Search`: Phase 1 micro-chain traversal (`microStepProg`, `microLoopProg`,
  `searchMicroChainProg`) with named precondition structures (`MicroStepPre`,
  `SearchMicroChainPre`), `O(1 + |L|)` `memoryCost`, and `Realizes .exact` certificates.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmHead`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmPrev`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmNext`: functional views of the 9 `LocalMeta`
  sub-arrays.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.LmFrame`: `LocalMeta`-only write frame.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.IsDLChainAux`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.IsDLChain`: doubly-linked list invariant for a
  per-micro-bucket chain `L : List ℕ`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmPrependProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmUnlinkProg`: `O(1)` `Memory.Prog` chain
  prepend and unlink operations.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.searchMicroChainProg`: `Memory.Prog` operation
  scanning micro-chain `(b, m)` for a target quotient `q_target`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.isDLChain_prepend`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.isDLChain_unlink`: pure preservation of
  `IsDLChain` under prepend and unlink.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmPrependProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_lmPrependGen`: effect and `Realizes`
  certificate for `lmPrependProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.lmUnlinkProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_lmUnlinkGen`: effect and `Realizes`
  certificate for `lmUnlinkProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.searchMicroChainProg_spec`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_searchMicroChainGen`: correctness,
  `O(1 + |L|)` `memoryCost`, and `Realizes` certificate for `searchMicroChainProg`.

## Implementation notes

* Splitting into `Access`, `Chain`, `Ops`, and `Search` decouples the pure doubly-linked chain
  invariant (`Chain`, depending only on `SuccinctBucket`) from `LocalMeta` bit-packed accessors
  (`Access`), `O(1)` mutations (`Ops`), and Phase 1 traversal (`Search`), while preserving the
  original import surface for downstream modules (`SuccinctChainOps`, `SuccinctSearch`).
-/
