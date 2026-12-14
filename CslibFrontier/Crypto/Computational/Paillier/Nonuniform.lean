/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.CompositeResiduosity.Nonuniform
public import CslibFrontier.Crypto.Computational.Encryption.Nonuniform
public import CslibFrontier.Crypto.Computational.Paillier.Security
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Nonuniform IND-CPA security of Paillier encryption under DCR

Nonuniform counterpart of `CslibFrontier.Crypto.Computational.Paillier.Security`: lifts the
Paillier IND-CPA reduction (`advantage_gameOn_le_dcr_of_closeTo`) to polynomial-advice adversaries
under `NonuniformDCR`.

## Main results

Under `Cslib.Crypto.Paillier.NonuniformDCR`:

* `nonuniformINDCPAOn_of_closeTo`: nonuniform IND-CPA transfer for any key generator whose
  public-key marginal is negligibly `CloseTo` a balanced-modulus law `setup` under `NonuniformDCR`.
* `nonuniformINDCPAOn_paillier`: `NonuniformDCR` implies `NonuniformINDCPAOn validMessages encNat`
  for `(keyGen gen, encrypt)` when generated primes have at least `n` bits.
-/

public section

namespace Cslib.Crypto.Paillier

open Probability Turing.MultiTapeTM BalancedModulus Encryption
open scoped NNReal

attribute [local fun_prop] computableInPolyTime_powMod

namespace NonuniformDCR

/-- Nonuniform IND-CPA step via `CloseTo` from `NonuniformDCR`: if a key generator's public-key
marginal is within negligible statistical distance (`CloseTo`) of a balanced-modulus law `setup`
whose primes have at least `n` bits, and `NonuniformDCR setup` holds, then `(keyGen, encrypt)` is
`NonuniformINDCPAOn validMessages encNat`. -/
theorem nonuniformINDCPAOn_of_closeTo
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {setup : ℕ → PMF Desc} {ε : ℕ → ℝ≥0}
    (hclose : ∀ n, CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
      ((setup n).map fun d => encNat d.modulus) (ε n))
    (hneg : Negligible ε)
    (hsize : ∀ n, ∀ d ∈ (setup n).support, n ≤ d.p.size)
    (hDCR : Cslib.Crypto.NonuniformDCR setup) :
    NonuniformINDCPAOn validMessages encNat keyGen encrypt := by
  intro advice hadvice adversary hA
  have hD (bit : Bool) :
      Negligible (fun n => Game.advantage
        (dcrRealGame setup (dcrDistinguisher (adversary.withAdvice advice) bit) n)
        (dcrRandomGame setup (dcrDistinguisher (adversary.withAdvice advice) bit) n)) := by
    let D : (ℕ × List Bool) × (ℕ × ℕ) → ProbComp Bool := fun ⟨⟨n, a⟩, Ny⟩ =>
      dcrDistinguisher (adversary.withAdvice fun _ => a) bit n Ny
    have hD_ppt :
        IsPPTOn (encProd (encProd encUnary encBits) (encProd encNat encNat)) encBool D := by
      have hc := hA.choose
      have _ := hA.guess
      unfold encAdvisedInput encAdvisedInputWith at hc
      dsimp only [D]
      realize_ppt [dcrDistinguisher, validMessages, AdvisedAdversaryOf.withAdvice]
    have hDeq : (fun k Ny => D ((k, advice k), Ny)) =
        dcrDistinguisher (adversary.withAdvice advice) bit :=
      funext₂ fun _ _ => rfl
    simpa only [hDeq] using hDCR.negligible_advised hadvice hD_ppt
  have hfalse := hD false
  have htrue := hD true
  negligible using fun n =>
    advantage_gameOn_le_dcr_of_closeTo (hclose n)
      (fun d hd => ⟨hsize n d hd, d.property.size_eq ▸ hsize n d hd⟩)
      (adversary.withAdvice advice)

/-- Nonuniform IND-CPA security of Paillier encryption `(keyGen gen, encrypt)` under
`NonuniformDCR` whenever every balanced modulus drawn by `gen n` has primes of at least `n`
bits. -/
theorem nonuniformINDCPAOn_paillier {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size)
    (hDCR : Cslib.Crypto.NonuniformDCR fun n => ProbComp.eval (gen n)) :
    NonuniformINDCPAOn validMessages encNat (keyGen gen) encrypt :=
  nonuniformINDCPAOn_of_closeTo (fun n => by
    have hpk : (ProbComp.eval (keyGen gen n)).map Prod.fst =
        (ProbComp.eval (gen n)).map fun d => encNat d.modulus := by
      simp only [keyGen, pmf_norm]
      exact PMF.bind_pure_comp _ _
    rw [hpk]
    exact CloseTo.refl _) negligible_zero hsize hDCR

end NonuniformDCR

end Cslib.Crypto.Paillier
