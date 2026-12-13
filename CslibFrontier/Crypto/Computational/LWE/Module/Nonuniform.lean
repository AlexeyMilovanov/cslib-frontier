/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
import CslibFrontier.Tactic.UniformRelabel

/-!
# Decision Module-LWE against adversaries with advice

`DecisionModuleLWEWith` is equivalent to `ComputationallyIndistinguishable` between the encoded
real and uniform ensembles `ModuleLWE.realEnsemble` and `ModuleLWE.uniformEnsemble`
(`decisionModuleLWEWith_iff_encoded`). `NonuniformDecisionModuleLWEWith` and
`NonuniformDecisionModuleLWE` ask the same pairs to be `NonuniformlyIndistinguishable`:
distinguishers may read a polynomially bounded advice word. They imply `DecisionModuleLWEWith` and
`DecisionModuleLWE` (`NonuniformDecisionModuleLWEWith.toDecisionModuleLWEWith`,
`NonuniformDecisionModuleLWE.toDecisionModuleLWE`).

This is a definition, not an assertion that the assumption holds.

## Main definitions

* `Cslib.Crypto.NonuniformDecisionModuleLWEWith`: decision Module-LWE with arbitrary secret and
  error laws against distinguishers with polynomial advice.
* `Cslib.Crypto.NonuniformDecisionModuleLWE`: decision Module-LWE with a uniform secret and
  independent polynomial errors against distinguishers with polynomial advice.

## Main results

* `Cslib.Crypto.NonuniformDecisionModuleLWEWith.toDecisionModuleLWEWith`,
  `Cslib.Crypto.NonuniformDecisionModuleLWE.toDecisionModuleLWE`: nonuniform decision Module-LWE
  implies its uniform counterpart.

## References

* [L. Ducas, E. Kiltz, T. Lepoint, V. Lyubashevsky, P. Schwabe, G. Seiler, D. Stehlé,
  *CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme*][DucasEtAl2018], Section 4.1,
  p. 249.
* [R. Avanzi et al., *CRYSTALS-Kyber Algorithm Specifications And Supporting
  Documentation*][AvanziEtAl2021], Section 4.3, p. 19.
* [S. Bai et al., *CRYSTALS-Dilithium Algorithm Specifications And Supporting
  Documentation*][BaiEtAl2021Dilithium], Section 6.1, p. 23.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability

/-- **Nonuniform decision Module-LWE with general secret and error laws**, novel to this library:
the encoded real sample `(A, A · s + e)` over `ℤ_{q κ}[X] / (X^{n κ} + 1)`, with secret law
`secret κ` and error law `error κ`, is `NonuniformlyIndistinguishable` from a uniform pair of the
same shape. [AvanziEtAl2021], Section 4.3, p. 19, and [BaiEtAl2021Dilithium], Section 6.1, p. 23,
are the closest sources: this is `DecisionModuleLWEWith` (through
`decisionModuleLWEWith_iff_encoded`, with all of its deviations from the sources) strengthened to
distinguishers that also read a polynomially bounded advice word. Admitting these distinguishers
strengthens `DecisionModuleLWEWith`, which it implies
(`NonuniformDecisionModuleLWEWith.toDecisionModuleLWEWith`); the converse is not claimed.
Plausible: no nonuniform algorithm is known to beat uniform ones on standard Module-LWE parameter
families, and like `DecisionModuleLWEWith` the assumption holds trivially for uniform errors and
fails for zero noise. -/
def NonuniformDecisionModuleLWEWith (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    (error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))) : Prop :=
  NonuniformlyIndistinguishable (ModuleLWE.realEnsemble m d n q secret error)
    (ModuleLWE.uniformEnsemble m d n q)

/-- **Nonuniform decision Module-LWE**, novel to this library: `NonuniformDecisionModuleLWEWith`
with a uniform secret and independent polynomial errors drawn from `noise κ`. [DucasEtAl2018],
Section 4.1, p. 249, is the closest source: this is `DecisionModuleLWE` (with all of its
deviations from the source) strengthened to distinguishers that also read a polynomially bounded
advice word. Admitting these distinguishers strengthens `DecisionModuleLWE`, which it implies
(`NonuniformDecisionModuleLWE.toDecisionModuleLWE`); the converse is not claimed. Plausible for
the same reasons as `NonuniformDecisionModuleLWEWith`. -/
def NonuniformDecisionModuleLWE (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))) : Prop :=
  NonuniformDecisionModuleLWEWith m d n q
    (fun κ => PMF.uniformOfFintype (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    fun κ => PMF.pi fun _ : Fin (m κ) => noise κ

/-- Nonuniform decision Module-LWE with general secret and error laws implies
`DecisionModuleLWEWith`: a uniform distinguisher ignores empty advice. -/
theorem NonuniformDecisionModuleLWEWith.toDecisionModuleLWEWith
    {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    (h : NonuniformDecisionModuleLWEWith m d n q secret error) :
    DecisionModuleLWEWith m d n q secret error :=
  (decisionModuleLWEWith_iff_encoded m d n q secret error).mpr h.computationallyIndistinguishable

/-- Nonuniform decision Module-LWE implies `DecisionModuleLWE`: a uniform distinguisher ignores
empty advice. -/
theorem NonuniformDecisionModuleLWE.toDecisionModuleLWE
    {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))}
    (h : NonuniformDecisionModuleLWE m d n q noise) :
    DecisionModuleLWE m d n q noise :=
  NonuniformDecisionModuleLWEWith.toDecisionModuleLWEWith h

/- With uniform error vectors, `(A, A · s + e)` is uniform for any secret law and arbitrary
dimensions `m, d, n, q`, so `NonuniformDecisionModuleLWEWith` holds unconditionally. -/
private example (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))) :
    NonuniformDecisionModuleLWEWith m d n q secret
      fun κ => PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ)) := by
  have h : ModuleLWE.realEnsemble m d n q secret
      (fun κ => PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))) =
      ModuleLWE.uniformEnsemble m d n q := by
    funext κ
    apply congrArg (PMF.map _)
    unfold ModuleLWE.sampleLaw
    have hinner (s : Fin (d κ) → Fin (n κ) → ZMod (q κ)) :
        ((PMF.uniformOfFintype
            (Matrix (Fin (m κ)) (Fin (d κ)) (Fin (n κ) → ZMod (q κ)))).bind fun A =>
          (PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))).bind fun e =>
            PMF.pure (A, ModuleLWE.sample A s e)) =
          PMF.uniformOfFintype
            (Matrix (Fin (m κ)) (Fin (d κ)) (Fin (n κ) → ZMod (q κ)) ×
              (Fin (m κ) → Fin (n κ) → ZMod (q κ))) := by
      let E :
          Matrix (Fin (m κ)) (Fin (d κ)) (Fin (n κ) → ZMod (q κ)) ×
              (Fin (m κ) → Fin (n κ) → ZMod (q κ)) ≃
            Matrix (Fin (m κ)) (Fin (d κ)) (Fin (n κ) → ZMod (q κ)) ×
              (Fin (m κ) → Fin (n κ) → ZMod (q κ)) :=
        { toFun := fun x => (x.1, ModuleLWE.sample x.1 s x.2)
          invFun := fun x => (x.1, x.2 - moduleSISMap x.1 s)
          left_inv := fun ⟨A, e⟩ => by simp [ModuleLWE.sample]
          right_inv := fun ⟨A, b⟩ => by simp [ModuleLWE.sample] }
      relabel_uniform E
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hinner, PMF.bind_const]
  rw [NonuniformDecisionModuleLWEWith, h]
  exact NonuniformlyIndistinguishable.refl _

end Cslib.Crypto
