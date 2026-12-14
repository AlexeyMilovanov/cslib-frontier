/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.LineProof
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The linear equational calculus

The *linear equational calculus* (LEC) [Krajíček, Section 1][Krajicek1997] reasons about linear
equations `a₁x₁ + ⋯ + aₙxₙ = b` (`Cslib.Logic.PL.LinearEquation`). Its rules add two equations and
multiply an equation by a scalar (`Cslib.Logic.PL.LinearEquationalCalculus.rules`), it has no
axioms, and a refutation of a system of equations derives `0 = 1`
(`Cslib.Logic.PL.LinearEquation.contra`). A proof from a set `Γ` of equations is a
`Cslib.Logic.PL.LineProof` from `Γ` with these rules, a list of lines from the last to the first.

Krajíček takes the coefficients in a finite field or in `ℚ`; the definitions here take them in any
semiring. As in [Krajíček, Section 6][Krajicek1997], variables take the values `0` and `1`.
Completeness of the calculus is not treated.

`Cslib.Logic.PL.AffineEquation` and `Cslib.Logic.PL.ParityEquation` are equations over `𝔽₂` given
by their variables, and `Cslib.Logic.PL.Ineq` is an inequality with finitely many integer
coefficients. The calculus needs equations with coefficients from an arbitrary semiring, and scalar
multiples of them.

## Main definitions

* `Cslib.Logic.PL.LinearEquation`: linear equations with finitely many nonzero coefficients, with
  `Cslib.Logic.PL.LinearEquation.Holds` their satisfaction by 0/1 assignments.
* `Cslib.Logic.PL.LinearEquation.contra`: the contradiction `0 = 1`.
* `Cslib.Logic.PL.LinearEquation.relabel`: renaming the variables.
* `Cslib.Logic.PL.LinearEquationalCalculus.rules`: the inference rules of the calculus.

## Main results

* `Cslib.Logic.PL.LinearEquationalCalculus.rules_sound`: the rules are sound.

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*, Section 1][Krajicek1997]
-/

public section

namespace Cslib.Logic.PL

noncomputable section

/-- A **linear equation** `∑ᵥ aᵥ xᵥ = b` in the variables `V` with coefficients in `R`, finitely
many of them nonzero. -/
@[ext]
structure LinearEquation (R V : Type*) [Zero R] where
  /-- The coefficients `aᵥ`. -/
  coeff : V →₀ R
  /-- The right-hand side `b`. -/
  rhs : R

namespace LinearEquation

variable {R V W : Type*} [Semiring R]

/-- The sum of two equations adds their coefficients and their right-hand sides. -/
instance : Add (LinearEquation R V) := ⟨fun E F => ⟨E.coeff + F.coeff, E.rhs + F.rhs⟩⟩

/-- The multiple of an equation by `c` multiplies its coefficients and its right-hand side by `c`
on the left. -/
instance : SMul R (LinearEquation R V) := ⟨fun c E => ⟨c • E.coeff, c * E.rhs⟩⟩

@[simp] theorem coeff_add (E F : LinearEquation R V) : (E + F).coeff = E.coeff + F.coeff := rfl

@[simp] theorem rhs_add (E F : LinearEquation R V) : (E + F).rhs = E.rhs + F.rhs := rfl

@[simp] theorem coeff_smul (c : R) (E : LinearEquation R V) : (c • E).coeff = c • E.coeff := rfl

@[simp] theorem rhs_smul (c : R) (E : LinearEquation R V) : (c • E).rhs = c * E.rhs := rfl

/-- The value `∑ᵥ aᵥ σ(v)` of the left-hand side of `E` under a 0/1 assignment `σ`. -/
def lhs (σ : V → Bool) (E : LinearEquation R V) : R :=
  Finsupp.linearCombination R (fun v => ((σ v).toNat : R)) E.coeff

/-- The 0/1 assignment `σ` **satisfies** `E`: `∑ᵥ aᵥ σ(v) = b`. -/
@[expose] def Holds (σ : V → Bool) (E : LinearEquation R V) : Prop := E.lhs σ = E.rhs

/-- The left-hand side as a sum over the nonzero coefficients. -/
theorem lhs_eq_finsuppSum (σ : V → Bool) (E : LinearEquation R V) :
    E.lhs σ = E.coeff.sum fun v a => a * ((σ v).toNat : R) := by
  simp [lhs, Finsupp.linearCombination_apply]

@[simp] theorem lhs_add (σ : V → Bool) (E F : LinearEquation R V) :
    (E + F).lhs σ = E.lhs σ + F.lhs σ :=
  map_add _ _ _

@[simp] theorem lhs_smul (σ : V → Bool) (c : R) (E : LinearEquation R V) :
    (c • E).lhs σ = c * E.lhs σ :=
  map_smul (Finsupp.linearCombination R fun v => ((σ v).toNat : R)) c E.coeff

/-- The left-hand side is additive in assignments whose values add up. -/
theorem lhs_eq_add (E : LinearEquation R V) {σ τ ρ : V → Bool}
    (h : ∀ v, (σ v).toNat = (τ v).toNat + (ρ v).toNat) : E.lhs σ = E.lhs τ + E.lhs ρ := by
  simp only [lhs_eq_finsuppSum, h, Nat.cast_add, mul_add, Finsupp.sum_add]

/-- The left-hand side splits into the contribution of the first block of variables and that of the
second. -/
theorem lhs_sumElim {X : Type*} [Fintype X] (E : LinearEquation R (X ⊕ W)) (u : X → Bool)
    (w : W → Bool) : E.lhs (Sum.elim u w) =
      ∑ x, E.coeff (.inl x) * ((u x).toNat : R) + E.lhs (Sum.elim (fun _ => false) w) := by
  have h (u' : X → Bool) : E.lhs (Sum.elim u' w) = ∑ x, E.coeff (.inl x) * ((u' x).toNat : R) +
      (E.coeff.comapDomain Sum.inr Sum.inr_injective.injOn).sum
        fun y a => a * ((w y).toNat : R) := by
    conv_lhs => rw [lhs_eq_finsuppSum, ← E.coeff.comapDomain_sumElim_comapDomain]
    rw [Finsupp.sum_sumElim, Finsupp.sum_fintype _ _ (by simp)]
    simp [Function.comp_def]
  rw [h u, h fun _ => false]
  simp

/-- The contradiction `0 = 1`. -/
@[expose] def contra : LinearEquation R V := ⟨0, 1⟩

/-- No assignment satisfies `0 = 1` over a nontrivial semiring. -/
theorem not_holds_contra [Nontrivial R] (σ : V → Bool) :
    ¬ (contra : LinearEquation R V).Holds σ := by
  simp [Holds, lhs, contra]

/-- Renaming the variables of an equation along `f`; the coefficients of variables with the same
image add up. -/
@[expose] def relabel (f : V → W) (E : LinearEquation R V) : LinearEquation R W :=
  ⟨E.coeff.mapDomain f, E.rhs⟩

/-- `σ` satisfies a renamed equation iff `σ ∘ f` satisfies the original. -/
@[simp] theorem holds_relabel (f : V → W) (σ : W → Bool) (E : LinearEquation R V) :
    (E.relabel f).Holds σ ↔ E.Holds (σ ∘ f) := by
  simp [Holds, relabel, lhs, Finsupp.linearCombination_mapDomain, Function.comp_def]

end LinearEquation

namespace LinearEquationalCalculus

variable {R V : Type*} [Semiring R]

/-- The inference rules of the **linear equational calculus**
[Krajíček, Section 1][Krajicek1997]: add two equations, or multiply an equation by a scalar. There
are no axioms. -/
@[expose] def rules (R V : Type*) [Semiring R] : Set (LineRule (LinearEquation R V)) :=
  {r | (∃ E F, r = ⟨[E, F], E + F⟩) ∨ ∃ (E : LinearEquation R V) (c : R), r = ⟨[E], c • E⟩}

/-- Every rule of the linear equational calculus has at most two premises. -/
theorem rules_premises_length_le {r : LineRule (LinearEquation R V)} (hr : r ∈ rules R V) :
    r.premises.length ≤ 2 := by
  rcases hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

/-- Every rule of the linear equational calculus preserves satisfaction by a 0/1 assignment. -/
theorem rules_sound {r : LineRule (LinearEquation R V)} (hr : r ∈ rules R V) {σ : V → Bool}
    (hp : ∀ E ∈ r.premises, E.Holds σ) : r.concl.Holds σ := by
  rcases hr with ⟨E, F, rfl⟩ | ⟨E, c, rfl⟩
  · exact (LinearEquation.lhs_add σ E F).trans
      (congrArg₂ (· + ·) (hp E (by simp)) (hp F (by simp)))
  · exact (LinearEquation.lhs_smul σ c E).trans (congrArg (c * ·) (hp E (by simp)))

end LinearEquationalCalculus

end

end Cslib.Logic.PL
