/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
import CslibFrontier.Computability.Probabilistic.Finite

/-!
# Uniform dispatch on the static corruption set

`DepQPTCertificate.dispatch` combines a family of controllers with common wire positions and
interfaces. Each controller may have its own state space and codec. The controller can still
depend on the security parameter. The set of corruption choices is fixed and finite.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

variable {n : ℕ} {O : ℕ → Type} {ιI ιE : ℕ → Type}
  {LI I : (k : ℕ) → ιI k → Type} {LE E : (k : ℕ) → ιE k → Type}
  {ci : ∀ k, ιI k → ℕ} {ce : ∀ k, ιE k → ℕ}
  {li : ∀ k i, LI k i ≃ Fin (ci k i)} {le : ∀ k q, LE k q ≃ Fin (ce k q)}
  {iI : DepWordInterface I} {iE : DepWordInterface E}

/-- Use the certified controller for the selected corruption set on a common register. -/
def DepQPTCertificate.dispatch
    (B : Finset (Fin n) → (k : ℕ) → QMachine (O k) (LI k) (I k) (LE k) (E k))
    (a : ∀ C, DepQPTCertificate (fun k (_ : Finset (Fin n)) => B C k) iI iE li le)
    (pos : ∀ k, WirePos (O k)) (hp : ∀ C, (a C).own = pos) :
    DepQPTCertificate (fun k C => B C k) iI iE li le :=
  let tag := encFinite (Finset (Fin n))
  have htag : ComputableInPolyTime PPTParam.corrupted (encPPTParam n) tag := by fun_prop
  have hgrowth : PolyBounded
      (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => ∑ C : Finset (Fin n), (a C).growth x.1 x.2) :=
    PolyBounded.sum Finset.univ (fun C _ => (a C).growth_poly)
  {
    codec := fun k C => (a C).codec k C
    own := pos
    init := IsPPTOn.finite_cases
      (branch := fun C (p : PPTParam n) => ((a C).codec p.secParam p.corrupted).enc <$>
        (B C p.secParam).init) htag (fun C => (a C).init)
    handle := IsOraclePPTOn.finite_cases
      (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.1.corrupted)
      (tagEncoding := tag)
      (branch := fun C x => qWordHandleDep (fun k _ => B C k) iI iE li le pos (a C).codec
        x.1 x.2.1 x.2.2) (htag.comp (fst _ _)) (fun C => by
          rw [← hp C]
          exact (a C).handle)
    normalize := finite_cases
      (tag := fun x : PPTParam n × List Bool => x.1.corrupted) (tagEncoding := tag)
      (branch := fun C x => ((a C).codec x.1.secParam x.1.corrupted).enc
        (((a C).codec x.1.secParam x.1.corrupted).decode x.2))
      (htag.comp (fst _ _)) (fun C => (a C).normalize)
    lendCard := (a ∅).lendCard
    growth := fun p w => (a p.corrupted).growth p w
    growth_poly := hgrowth.mono fun x =>
      Finset.single_le_sum (f := fun C => (a C).growth x.1 x.2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.1.corrupted)
    preserve := by
      intro p r s y hy
      let C := p.corrupted
      change y ∈ OracleComp.support (qWordHandleDep (fun k _ => B C k) iI iE li le pos
        (a C).codec p r (((a C).codec p.secParam p.corrupted).enc s)) at hy
      rw [← hp C] at hy
      exact (a C).preserve p r s y hy
    elementary := fun k C q s => (a C).elementary k C q s }

/-- Dispatch keeps the common placement of all branches. -/
@[simp] theorem DepQPTCertificate.dispatch_own
    (B : Finset (Fin n) → (k : ℕ) → QMachine (O k) (LI k) (I k) (LE k) (E k))
    (a : ∀ C, DepQPTCertificate (fun k (_ : Finset (Fin n)) => B C k) iI iE li le)
    (pos : ∀ k, WirePos (O k)) (hp : ∀ C, (a C).own = pos) :
    (DepQPTCertificate.dispatch B a pos hp).own = pos := by
  rfl

end Cslib.Crypto.Protocols.UC.Quantum
