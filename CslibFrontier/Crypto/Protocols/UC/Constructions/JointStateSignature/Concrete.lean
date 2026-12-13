/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Defs
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature

/-!
# Concrete Zero-Error Security Bounds for Joint-State Signatures

Packages the exact distributional identity `eval_exec_jucSig_eq` (and its arbitrary-adversary
lift via `exec_eq_exec_dummy` and `exec_compSim`) for Canetti–Rabin joint-state signatures
(`jucSigProtocol m` vs `(fsig.multiSession (Fin m)).toProtocol`, [CanettiRabin2003]) into
`Game.IndistinguishableWithin` statements over arbitrary concrete resource predicates and auxiliary
samplers `draw`.

## Model scope

The theorems live in `cslib-frontier`'s pull-based, fixed-session-count (`m`), static-corruption
UC model (#8377, #5293), not the interactive Turing-machine UC model of [Canetti2020], Section 3.2.
No hardness assumption is used: real and ideal executions agree identically (`ε = 0`) for every
session count `m`, corruption set `C`, adversary `A`, environment `Z`, and auxiliary sampler `draw`.

## Main results

* `Cslib.Crypto.Protocols.UC.jucSig_dummy_indistinguishableWithin`: zero-error concrete
  `Game.IndistinguishableWithin` bound against the dummy adversary and `jucSigSim m` over any
  resource predicate.
* `Cslib.Crypto.Protocols.UC.jucSig_indistinguishableWithin`: zero-error concrete
  `Game.IndistinguishableWithin` bound for an arbitrary adversary `A` and `compSim (jucSigSim m) A`
  over any resource predicate.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-- Original library theorem in `cslib-frontier`'s fixed-session, static-corruption, pull-based UC
model (#8377, #5293; not [Canetti2020] ITM UC): zero-error concrete `Game.IndistinguishableWithin`
bound for `jucSigProtocol m` with the dummy adversary against
`(fsig.multiSession (Fin m)).toProtocol` with simulator `jucSigSim m`, holding for every session
count `m`, static corruption set `C`, auxiliary-input sampler `draw`, and arbitrary environment
resource predicate `Within` without any hardness assumption. -/
theorem jucSig_dummy_indistinguishableWithin (m : ℕ) (C : Finset (Fin 2))
    (draw : Computational.Sampler) {Resource : Type*}
    (Within : ℕ → Resource →
      Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled
        (exec (jucSigProtocol m) (dummyAdversary 2 _ _) C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) C Z) draw κ)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  simp only [Computational.sampled, eval_exec_jucSig_eq, Game.advantage_self, le_rfl]

/-- Original library theorem in `cslib-frontier`'s fixed-session, static-corruption, pull-based UC
model (#8377, #5293; not [Canetti2020] ITM UC): zero-error concrete `Game.IndistinguishableWithin`
bound for `jucSigProtocol m` with an arbitrary adversary `A` against
`(fsig.multiSession (Fin m)).toProtocol` with simulator `compSim (jucSigSim m) A`, holding for
every session count `m`, static corruption set `C`, sampler `draw`, and resource predicate `Within`
without any hardness assumption. -/
theorem jucSig_indistinguishableWithin (m : ℕ) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R)
    (C : Finset (Fin 2)) (draw : Computational.Sampler) {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R →
      Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (jucSigProtocol m) A C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) C Z) draw κ)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  have h : (fun z => (exec (jucSigProtocol m) A C Z κ z).eval) = fun z =>
      (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) C Z κ z).eval :=
    funext fun z => by rw [exec_eq_exec_dummy, exec_compSim, eval_exec_jucSig_eq]
  simp only [Computational.sampled, h, Game.advantage_self, le_rfl]

end Cslib.Crypto.Protocols.UC
