/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Module

/-!
# Hermite normal form Module-SIS

The MSIS experiment in [DucasEtAl2018], Section 4.1, p. 249, and
[BaiEtAl2021Dilithium], Section 6.1, samples a uniform matrix `A` and asks for a short nonzero
integer vector in the kernel of `[I | A]`. The identity block consists of constant polynomials.
This representation uses the same integer solution predicate as the full-matrix Module-SIS
experiment.

## Main definitions

* `Cslib.Crypto.ModuleSIS.hermiteMatrix`: the systematic challenge matrix `[I | A]`.
* `Cslib.Crypto.ModuleSIS.hermiteExperiment`, `Cslib.Crypto.ModuleSIS.hermiteAdvantage`: the
  fixed-parameter Hermite normal form Module-SIS experiment and its success probability.
* `Cslib.Crypto.ModuleSISParams.HermiteSolver`, `Cslib.Crypto.ModuleSISParams.HermiteSolver.IsPPT`:
  asymptotic solvers and their uniform strict PPT predicate on encodings.
* `Cslib.Crypto.HermiteModuleSIS`: the asymptotic Hermite normal form Module-SIS hardness
  hypothesis.

## Main results

* `Cslib.Crypto.ModuleSIS.moduleSISMap_hermiteMatrix`: `(u, z) ↦ u + A z` in the negacyclic ring.

## References

* [L. Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature
  Scheme*][DucasEtAl2018]
* [S. Bai et al., *CRYSTALS-Dilithium: Algorithm Specifications and Supporting
  Documentation*, Version 3.1][BaiEtAl2021Dilithium]
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace ModuleSIS

variable {d k n q : ℕ}

/-- The challenge matrix `[I | A]` of Hermite normal form Module-SIS. -/
@[expose] def hermiteMatrix (A : Matrix (Fin d) (Fin k) (Fin n → ZMod q)) :
    Matrix (Fin d) (Fin (d + k)) (Fin n → ZMod q) :=
  fun i => Fin.append (fun j => if j = i then (1 : Negacyclic (ZMod q) n).coeffs else 0) (A i)

/-- The two blocks act by `(u,z) ↦ u + A z` in the negacyclic ring. -/
theorem moduleSISMap_hermiteMatrix (A : Matrix (Fin d) (Fin k) (Fin n → ZMod q))
    (u : Fin d → Fin n → ZMod q) (z : Fin k → Fin n → ZMod q) :
    moduleSISMap (hermiteMatrix A) (Fin.append u z) = u + moduleSISMap A z := by
  funext i
  simp only [moduleSISMap, hermiteMatrix, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Pi.add_apply, add_left_inj]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- The fixed-parameter experiment of §6.1. Sample the right block uniformly and test the
solver's integer vector against the full matrix `[I | A]`. -/
@[expose] noncomputable def hermiteExperiment [NeZero q] (β : ℕ)
    (solver : Matrix (Fin d) (Fin k) (Fin n → ZMod q) → ProbComp (Fin (d + k) → Fin n → ℤ)) :
    ProbComp Bool := do
  let A ← ProbComp.uniform (Matrix (Fin d) (Fin k) (Fin n → ZMod q))
  let y ← solver A
  return decide (IsSolution (hermiteMatrix A) β y)

/-- The Hermite normal form Module-SIS advantage of `solver`: its success probability in
`hermiteExperiment`. -/
@[expose] noncomputable def hermiteAdvantage [NeZero q] (β : ℕ)
    (solver : Matrix (Fin d) (Fin k) (Fin n → ZMod q) → ProbComp (Fin (d + k) → Fin n → ℤ)) :
    ℝ≥0 :=
  Game.succProbability (hermiteExperiment β solver).eval

end ModuleSIS

namespace ModuleSISParams

/-- A Hermite normal form Module-SIS solver for the family `M`: given the security parameter `κ`
and the right block `A` of `[I | A]`, it returns an integer polynomial vector of length
`M.d κ + M.k κ`. `HermiteSolver.IsPPT` states its efficiency on encodings. -/
abbrev HermiteSolver (M : ModuleSISParams) : Type :=
  (κ : ℕ) → Matrix (Fin (M.d κ)) (Fin (M.k κ)) (Fin (M.n κ) → ZMod (M.q κ)) →
    ProbComp (Fin (M.d κ + M.k κ) → Fin (M.n κ) → ℤ)

/-- A Hermite normal form Module-SIS solver is PPT when one uniform strict PPT machine reads
`M.encInput` and writes the encoding `ModuleSIS.encodeVec` of the solver's answer. -/
@[expose] def HermiteSolver.IsPPT {M : ModuleSISParams} (S : M.HermiteSolver) : Prop :=
  IsPPTOn M.encInput encBits fun x => ModuleSIS.encodeVec <$> S x.secParam x.matrix

end ModuleSISParams

/-- The Hermite normal form Module-SIS hardness hypothesis for a parameter family `M`: every
uniform classical strict PPT solver has negligible advantage in `ModuleSIS.hermiteExperiment`
at the parameters `M` assigns to each security parameter. This is a hypothesis against classical
adversaries, not a theorem of hardness.

*Source.* This is `MSIS_{m,k,γ}` of [DucasEtAl2018], Section 4.1, p. 249, over the ring
`R_q = ℤ_q[X]/(X^n + 1)` (Section 2.1, p. 242) with the `ℓ_∞` norm and systematic challenge
matrix `[I | A]` (`A` uniform); see also [BaiEtAl2021Dilithium], Section 6.1. This definition
differs from [DucasEtAl2018] as follows.
* The dimensions `(d, k)`, degree `n`, modulus `q` and bound `β` are arbitrary schedules of the
  security parameter `κ`, whereas [DucasEtAl2018] fixes `n = 256` and `q = 8380417`; for `n` not
  a power of two, `X^n + 1` is not cyclotomic.
* Solvers are uniform classical strict PPT programs (`ModuleSISParams.HermiteSolver.IsPPT`), and
  their success probability must be negligible in `κ`; meaningful only when parameters grow with
  `κ`.
* Compared to `ModuleSIS` (uniform full matrix), the two forms are equivalent up to the
  probability that a uniform square block over `R_q` is invertible, which is close to `1` for
  Dilithium's `q` but not for every `q` (for example `q = 2`). -/
@[expose] def HermiteModuleSIS (M : ModuleSISParams) : Prop :=
  ∀ S : M.HermiteSolver, S.IsPPT →
    Negligible fun κ => ModuleSIS.hermiteAdvantage (M.β κ) (S κ)

end Cslib.Crypto
