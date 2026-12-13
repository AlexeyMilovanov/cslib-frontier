/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.UrXorUpperBound
public import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.Multiplexor
public import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.HalfDuplex
public import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.XORKRW
public import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.UrXorLowerBound

/-!
# Multiplexor Relation, Half-Duplex KW Games, and XOR-KRW Reductions to `P ⊄ NC¹`

Umbrella module re-exporting three relaxations, structural reductions, and unconditional
communication lower bounds in the Karchmer–Raz–Wigderson (KRW) program for separating `P` from
`NC¹`:

* `CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.UrXorUpperBound`:
  a deterministic `(3/2)n + O(log n)` upper bound for vector XOR composition with
  the universal relation, including the private-table game with explicit rejection.
* `CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.Multiplexor`: Or Meir's
  multiplexor relation `MuxRel n`, shared-table composition `KWMuxCompose f n`, tight upper and
  Shannon lower bounds, and completeness reduction `WeakMuxKRWConjecture → P ⊄ NC¹` [Meir2020].
* `CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.HalfDuplex`: silent
  half-duplex communication games `hdSilentComplexity`, the exact factor-3 classical simulation
  sandwich, conditional separation `WeakHDSilentKRWConjecture → P ⊄ NC¹`, the exact `2 * r`-round
  ternary parity protocol [HooverImpagliazzoMihajlinSmal2018], and the unconditional `c ≥ 1`
  additive slack witness for `KRWConjecture`.
* `CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.XORKRW`: Mihajlin–Smal's
  unshared blockwise XOR-KRW composition (`xorBlockCompose`, `xorComposeFn`, `xorKWCompose`),
  XOR-shift depth invariance, polynomial-time iterated language `iterXorKrwLang ∈ P encBits`,
  conditional separation `WeakXORKRWConjecture → P ⊄ NC¹`, and the zero-overhead embedding
  `U_n ⊞ KW_g ≤ U_n ⋄_{KRW} KW_G` [MihajlinSmal2021].
* `CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.UrXorLowerBound`: the
  unconditional `(3 / 2) n - O(log n)` communication lower bound of [MihajlinSmal2021] for
  `U_n ⊞ KW_g` (`exists_urXorFuncCompose_ecomplexity_ge`) and its transfer to `U_n ⋄_{KRW} KW_G`
  (`exists_krwURFuncCompose_ecomplexity_ge`), proved by adapting the dense-restriction
  auxiliary-formula method of [ChukhinKulikovMihajlinSmal2026].

## Scope

The conjectures `WeakMuxKRWConjecture`, `WeakHDSilentKRWConjecture`, and `WeakXORKRWConjecture`
remain open and are stated as hypotheses, not axioms.

## References

* [N. Chukhin, A. S. Kulikov, I. Mihajlin, and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026]
* [K. Hoover, R. Impagliazzo, I. Mihajlin, and A. V. Smal, *Half-Duplex Communication
  Complexity*][HooverImpagliazzoMihajlinSmal2018]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [O. Meir, *Toward Better Depth Lower Bounds: Two Results on the Multiplexor Relation*][Meir2020]
* [I. Mihajlin and A. V. Smal, *Toward Better Depth Lower Bounds: The XOR-KRW
  Conjecture*][MihajlinSmal2021]
-/
