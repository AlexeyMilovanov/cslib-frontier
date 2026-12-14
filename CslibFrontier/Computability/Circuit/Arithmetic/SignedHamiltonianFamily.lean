/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SignedCountingPolynomial
public import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycle
import CslibFrontier.Computability.Circuit.Arithmetic.SignedHamiltonianProjection
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import Cslib.Computability.Circuit.Full

/-!
# A polynomial-size Hamiltonian-cycle projection for the signed universal family

We build polynomial-size circuits for the nonzero and negative verdict bits on a
concatenated input and guess. The signed edge construction then gives the Section 19
projection.

## Main results

* `exists_polynomial_hamiltonian_projection` bounds the order by a polynomial in the
  input length. The directed edge labels are independent of the coefficient ring.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Turing.MultiTapeTM.Universal.Signed

open Cslib Cslib.Circuits

private theorem exists_verdict_bit (bit : SignType → Bool) :
    ∃ (p : ℕ → ℕ), PolynomiallyBounded p ∧ ∀ n,
      ∃ C : Circuit (fullSignature 2 Bool) (n + n ^ 100) 1, C.size ≤ p n ∧ ∀ g,
        C.eval fullInterpretation g 0 = bit (signedWordVerdict
          (List.ofFn (g ∘ Fin.castAdd (n ^ 100))) (List.ofFn (g ∘ Fin.natAdd n))) := by
  let V (y : List Bool × List Bool) := bit (signedWordVerdict y.1 y.2)
  have hv : ComputableInPolyTime V (encProd encBits encBits) encBool :=
    (ComputableInPolyTime.of_finite (encIn := encSign) bit).comp
      computableInPolyTime_signedWordVerdict
  obtain ⟨L, hL, hVL⟩ := Boolean.PPoly.exists_of_polyTime hv
  let q := fun N => complexity Boolean.interpretation (single (L.slice N))
  have hq : PolynomiallyBounded q := hL
  refine ⟨fun n => q (2 * n + 1 + n ^ 100) + 2, by fun_prop, fun n => ?_⟩
  let f := Boolean.framedSlice L n (n ^ 100)
  obtain ⟨c, hc, hs⟩ :=
    exists_computes_size_eq_complexity (I := Boolean.interpretation) (f := single f)
  obtain ⟨d, hd, hds⟩ := c.exists_simulation_le (fullInterpretation_simulatesWithCost
    Boolean.interpretation (k := 2) (fun op => by cases op <;> simp))
  refine ⟨d, (by simpa using hds : d.size ≤ c.size).trans
    (hs.le.trans (Boolean.complexity_substitute_le _ _)), fun g => ?_⟩
  let x := g ∘ Fin.castAdd (n ^ 100)
  let r := g ∘ Fin.natAdd n
  have he : Fin.append x r = g := Fin.append_castAdd_natAdd (f := g)
  have hh := Boolean.verifier_eq_true_iff hVL (a := List.ofFn x) (x := x) rfl
    (List.ofFn r) r rfl
  rw [hd, hc]
  change f g = V (List.ofFn x, List.ofFn r)
  exact Bool.eq_iff_iff.mpr (by simpa only [he, f] using hh.symm)

/-- The signed universal polynomial is a projection of Hamiltonian-cycle polynomials of
polynomial order. One labeling works over every commutative ring, and every signed or variable
label occurs on exactly one directed edge. -/
theorem exists_polynomial_hamiltonian_projection :
    ∃ (p : ℕ → ℕ), PolynomiallyBounded p ∧ ∀ n, ∃ m ≤ p n,
      ∃ lab : Fin m → Fin m → Option (Fin n × Bool) ⊕ Bool,
        (∀ j, ∃! pq : Fin m × Fin m, lab pq.1 pq.2 = .inl j) ∧
        ∀ (R : Type*) [CommRing R],
          (Matrix.of fun i j => Sum.elim (Option.elim' (-1) MvPolynomial.X)
            (fun b => if b then 1 else 0) (lab i j)).hamiltonianCycleSum =
            MvPolynomial.map (Int.castRingHom R) (polynomial n) := by
  obtain ⟨a, ha, hA⟩ := exists_verdict_bit (fun z => decide (z ≠ .zero))
  obtain ⟨b, hb, hB⟩ := exists_verdict_bit (fun z => decide (z = .neg))
  refine ⟨fun n => 148 * (a n + b n + 2 * n + (n + n ^ 100) + (2 * n + 1) + 1),
    by fun_prop, fun n => ?_⟩
  obtain ⟨A, hAs, hAv⟩ := hA n
  obtain ⟨B, hBs, hBv⟩ := hB n
  obtain ⟨m, hm, h⟩ := exists_hamiltonian_projection_of_verdict_circuit (A.append B)
    (fun g => by
      rw [Circuit.eval_append]
      let a := A.eval fullInterpretation g
      let b := B.eval fullInterpretation g
      exact ⟨(Fin.append_left a b 0).trans (hAv g), (Fin.append_right a b 0).trans (hBv g)⟩)
  refine ⟨m, hm.trans ?_, h⟩
  simp only [Circuit.size_append]
  gcongr

end Turing.MultiTapeTM.Universal.Signed
