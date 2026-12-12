/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
import CslibFrontier.Tactic.UniformRelabel

/-!
# Decision LWE against adversaries with advice

`DecisionLWE` is equivalent to the computational indistinguishability of the encoded real and
uniform matrices `LWE.realEnsemble` and `LWE.uniformEnsemble` (`decisionLWE_iff_encoded`).
`NonuniformDecisionLWE` asks the same pair to be `NonuniformlyIndistinguishable`: distinguishers
may read a polynomially bounded advice word. It implies `DecisionLWE`
(`NonuniformDecisionLWE.toDecisionLWE`).

This is a definition, not an assertion that the assumption holds.

## Main definitions

* `Cslib.Crypto.NonuniformDecisionLWE`: decision LWE against distinguishers with polynomial
  advice.

## Main results

* `Cslib.Crypto.NonuniformDecisionLWE.toDecisionLWE`: nonuniform decision LWE implies
  `DecisionLWE`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], Sections 2 and 4.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability
open scoped _root_.Matrix

/-- **Nonuniform decision LWE**, novel to this library: the encoded real matrix `[B * t + e | B]`,
with a uniform secret and independent errors from `noise κ`, is `NonuniformlyIndistinguishable`
from a uniform matrix of the same shape, at modulus `2 ^ w κ` with `n κ` secret coordinates and
`m κ` samples. [Regev2009], Section 2, p. 15, and Section 4, Lemma 4.1, p. 30, is the closest
source; this is `DecisionLWE` (through `decisionLWE_iff_encoded`, with all of its deviations from
the source) with distinguishers that also read a polynomially bounded advice word. Admitting these
distinguishers strengthens `DecisionLWE`, which it implies (`NonuniformDecisionLWE.toDecisionLWE`);
the converse is not claimed. Plausible: no nonuniform algorithm is known to beat uniform ones on
the lattice problems behind Regev's worst-case hardness results, and like `DecisionLWE` the
assumption fails for zero noise. -/
def NonuniformDecisionLWE (n m w : ℕ → ℕ) (noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))) : Prop :=
  NonuniformlyIndistinguishable (LWE.realEnsemble n m w noise) (LWE.uniformEnsemble n m w)

/-- Nonuniform decision LWE implies `DecisionLWE`: a uniform distinguisher ignores empty
advice. -/
theorem NonuniformDecisionLWE.toDecisionLWE {n m w : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))} (h : NonuniformDecisionLWE n m w noise) :
    DecisionLWE n m w noise :=
  (decisionLWE_iff_encoded n m w noise).mpr h.computationallyIndistinguishable

/- With uniform noise, the real matrix `[B * t + e | B]` is uniform for arbitrary dimensions
`n, m, w` (including `m > 0`), so nonuniform decision LWE holds unconditionally. -/
private example (n m w : ℕ → ℕ) :
    NonuniformDecisionLWE n m w fun κ => PMF.uniformOfFintype (ZMod (2 ^ w κ)) := by
  have h : LWE.realEnsemble n m w (fun κ => PMF.uniformOfFintype (ZMod (2 ^ w κ))) =
      LWE.uniformEnsemble n m w := by
    funext κ
    apply congrArg (PMF.map _)
    unfold LWE.publicMatrixLaw
    have hinner (s : Fin (n κ) → ZMod (2 ^ w κ)) :
        ((PMF.uniformOfFintype (Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))).bind fun A =>
          (PMF.pi fun _ : Fin (m κ) => PMF.uniformOfFintype (ZMod (2 ^ w κ))).bind fun e =>
            PMF.pure (LWE.publicMatrix A s e)) =
          PMF.uniformOfFintype (Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (2 ^ w κ))) := by
      rw [Probability.PMF.pi_uniformOfFintype]
      let E : Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) × (Fin (m κ) → ZMod (2 ^ w κ)) ≃
          Matrix (Fin (m κ)) (Fin (n κ + 1)) (ZMod (2 ^ w κ)) :=
        { toFun := fun x => LWE.publicMatrix x.1 s x.2
          invFun := fun M =>
            (fun i j => M i j.succ, fun i => M i 0 - ((fun i j => M i j.succ) *ᵥ s) i)
          left_inv := fun x => by ext <;> simp [LWE.publicMatrix]
          right_inv := fun M => by
            funext i j
            refine Fin.cases ?_ (fun j => ?_) j <;> simp [LWE.publicMatrix] }
      relabel_uniform E
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hinner, PMF.bind_const]
  rw [NonuniformDecisionLWE, h]
  exact NonuniformlyIndistinguishable.refl _

end Cslib.Crypto
