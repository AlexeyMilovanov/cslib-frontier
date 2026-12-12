/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.Basic
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.Reduction

/-!
# Octahedral Tucker's Lemma in `PPA`

Umbrella module re-exporting the zero-promise circuit search problem
`Cslib.Complexity.OctahedralTucker` for the octahedral Tucker lemma
([FreundTodd1981]; [Matousek2004, Lemma 1]), its totality, and its polynomial-time search reduction
placing it in `PPA` ([Papadimitriou1994PPAD]; [AisenbergBonetBuss2020]).

## Submodules

* `CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.Basic`:
  instances (`OctahedralTuckerInstance`), canonical encoding (`encOctahedralTucker`), sign-vector
  encoding (`encodeSignVec`, `decodeSignVec`), unconditional antipodal labeling
  (`OctahedralTuckerInstance.label`), `OctahedralTucker`, and `OctahedralTucker_isTotalSearch`.
* `CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.OctahedralTucker.Reduction`:
  membership in `FNP`, `PPA`, and `TFNP` (`OctahedralTucker_mem_FNP`, `OctahedralTucker_mem_PPA`,
  `OctahedralTucker_searchReducible_Leaf`, `OctahedralTucker_mem_TFNP`), proved privately via the
  internal submodules `AltSeq`, `FlagGraph`, `VertexEncoding`, and `VertexMoves`.

## Scope

This module family formalizes the zero-promise circuit search problem `OctahedralTucker`, its
totality, and the polynomial-time search reduction proving `OctahedralTucker ∈ PPA`.
`PPA`-hardness and `PPA`-completeness of `OctahedralTucker` are outside the scope of this module.

## References

* [J. Aisenberg, M. L. Bonet, and S. Buss, *2-D Tucker is PPA complete*][AisenbergBonetBuss2020].
* [R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial
  lemma*][FreundTodd1981].
* [J. Matoušek, *A Combinatorial Proof of Kneser's Conjecture*][Matousek2004], Lemma 1.
* [C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient proofs
  of existence*][Papadimitriou1994PPAD].
-/
