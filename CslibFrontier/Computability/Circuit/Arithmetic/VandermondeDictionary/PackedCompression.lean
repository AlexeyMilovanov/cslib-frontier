/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedVandermonde
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Compress

/-!
# Compressing the packed tensor to the retained alphabet

The first excluded row loses the tail mass throughout the unit ball. This yields upper and lower
weighted price bounds on the small alphabet [OpenAI2026HamiltonianPermanent, Theorem 11.2].

## Main results

* `weightedPrice_retained_le` and `le_weightedPrice_retained` bound the retained price.
* `packedVandermonde_witness_at_scales` combines these bounds for the packed witness.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.Circuits

open Matrix Cslib.PartyTensor RowLetters

variable {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X] {d q b k : ℕ}

/-- Normalize by the unit-radius partition bound. Shrinking the radius then decreases
each normalized exponential because the normalized log weights are nonpositive. -/
private theorem legBound_le_of_sum_exp_le {α : Type} {V : Finset α} (hV : V.Nonempty)
    {w : α → ℝ} {r B : ℝ} (hr : r ≤ 1) (h : ∑ v ∈ V, Real.exp (w v) ≤ Real.exp B) :
    PricedSpace.legBound r V hV w ≤ B := by
  have hw (v) (hv : v ∈ V) : w v ≤ B :=
    Real.exp_le_exp.mp ((single_le_sum (f := fun i => Real.exp (w i))
      (fun _ _ => (Real.exp_pos _).le) hv).trans h)
  rw [PricedSpace.legBound]
  split_ifs with hpos
  · rw [← le_div_iff₀' hpos, Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) hV),
      ← div_le_one (Real.exp_pos _), sum_div]
    refine le_trans (sum_le_sum fun v hv => ?_) ((sum_div V _ _).ge.trans
      ((div_le_one (Real.exp_pos _)).mpr h))
    rw [← Real.exp_sub, ← Real.exp_sub, ← sub_div, Real.exp_le_exp, div_le_iff₀ hpos]
    simpa only [mul_one] using mul_le_mul_of_nonpos_left hr (sub_nonpos.mpr (hw v hv))
  · exact sup'_le _ _ hw

private theorem legBound_unit_le (θ : Fin q → ℝ) (V : Finset (Fin q → Fin b → Bool))
    (hV : V.Nonempty) {r : ℝ} (hr : r ≤ 1) :
    PricedSpace.legBound r V hV (weight θ) ≤ budget θ b 1 := by
  apply legBound_le_of_sum_exp_le hV hr
  rw [← mul_log_sum_exp_weight θ b 1]
  simp only [one_mul, div_one, Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le

private theorem sum_legBound_excluded (θ : Fin q → ℝ) (a : ℝ)
    (i : Fin d) (r : Fin d → ℝ) (hr : ∀ p, r p ≤ 1) :
    let V := retained θ b a
    let A := fun p : Fin d => if p < i then V else if p = i then Vᶜ else univ
    ∀ hA : ∀ p, (A p).Nonempty,
      ∑ p, PricedSpace.legBound (r p) (A p) (hA p) (weight θ) ≤
        d * budget θ b 1 - (budget θ b 1 - (-a / 2 + budget θ b 2 / 2)) := by
  intro V A hA
  calc _ ≤ ∑ p : Fin d, (if p = i then -a / 2 + budget θ b 2 / 2 else budget θ b 1) := by
            refine sum_le_sum fun p _ => ?_
            by_cases hp : p = i
            · subst p
              rw [ite_eq_left rfl]
              apply legBound_le_of_sum_exp_le (hA i) (hr i)
              simpa [A, V, compl_eq_univ_sdiff] using sum_exp_excluded_le (b := b) θ a
            · simpa only [ite_eq_right hp] using legBound_unit_le θ (A p) (hA p) (hr p)
       _ = _ := by
            rw [show (fun p : Fin d => if p = i then -a / 2 + budget θ b 2 / 2 else budget θ b 1) =
              (fun p => budget θ b 1 + (if p = i then
                -a / 2 + budget θ b 2 / 2 - budget θ b 1 else 0)) by
                  funext p
                  split <;> ring]
            simp [sum_add_distrib]
            ring

/-- The price on the retained alphabet has its full unit-radius upper bound. -/
theorem weightedPrice_retained_le (P : PricedSpace K X)
    (C : Matrix (Fin k) (Fin (d * q)) K) (u : Fin d → X) (o : X)
    (hu : ∀ i, dist (u i) o ≤ 1) (θ : Fin q → ℝ) (a : ℝ) :
    P.weightedPrice u ((packedExterior C b).restrictIndex fun _ => retained θ b a)
        (fun _ v => weight θ v.val) ≤ ((d * budget θ b 1 : ℝ) : EReal) := by
  let U := packedExterior C b
  let V := retained θ b a
  rw [← P.weightedPrice_restrictLetters_eq u U (fun _ => weight θ) (fun _ => V)]
  have hzero : P.price (fun _ : Fin d => o) (U.restrictLetters fun _ => V) ≤ 0 := by
    by_cases hz : ∀ x, (U.restrictLetters fun _ => V).entry x = 0
    · rw [PricedSpace.price, (P.point _).toUpperFunctional.eq_zero hz, Real.log_zero, mul_zero]
    · obtain ⟨_, hx⟩ := not_forall.mp hz
      exact (P.price_const o hx).le
  have hall : (univ : Finset (Fin q → Fin b → Bool)).Nonempty := univ_nonempty
  refine (P.weightedPrice_le u (fun _ => o) (U.restrictLetters (fun _ => V))
    (fun _ => weight θ) (fun _ => univ) (fun _ => hall)
    (fun _ _ _ => mem_univ _) hzero).trans (EReal.coe_le_coe_iff.2 ?_)
  rw [zero_add]
  calc _ ≤ ∑ _ : Fin d, budget θ b 1 :=
          sum_le_sum fun i _ => legBound_unit_le θ _ hall (hu i)
       _ = _ := by simp

/-- Compression costs the logarithmic sum-rule term once the first-excluded-row bound is
strictly below the desired retained price. With zero rows no tail estimate is needed. -/
theorem le_weightedPrice_retained (P : PricedSpace K X) (C : Matrix (Fin k) (Fin (d * q)) K)
    (u : Fin d → X) (o : X) (hu : ∀ i, dist (u i) o ≤ 1) (θ : Fin q → ℝ)
    (a β : ℝ)
    (hexc : 0 < d → d * budget θ b 1 - (budget θ b 1 - (-a / 2 + budget θ b 2 / 2)) < β)
    (hfull : ((β + P.scale u * Real.log (d + 1) : ℝ) : EReal) ≤
      P.weightedPrice u (packedExterior C b) (fun _ => weight θ)) :
    (β : EReal) ≤ P.weightedPrice u ((packedExterior C b).restrictIndex fun _ => retained θ b a)
        (fun _ v => weight θ v.val) := by
  let U := packedExterior C b
  let V := retained θ b a
  rw [← P.weightedPrice_restrictLetters_eq u U (fun _ => weight θ) (fun _ => V)]
  by_contra! h
  obtain ⟨γ, hγ, hγβ⟩ := EReal.exists_between_coe_real h
  apply not_lt_of_ge hfull
  refine lt_of_le_of_lt (P.weightedPrice_le_of_restrictLetters
    (β' := if 0 < d then d * budget θ b 1 - (budget θ b 1 - (-a / 2 + budget θ b 2 / 2))
           else γ)
    u o U (fun _ => weight θ) (fun _ => V) hγ.le (fun i hA => ?_))
    (EReal.coe_lt_coe_iff.2 ?_)
  · rw [ite_eq_left i.pos]
    exact sum_legBound_excluded θ a i (fun p => dist (u p) o) hu hA
  · have hγ' := EReal.coe_lt_coe_iff.1 hγβ
    apply add_lt_add_left (max_lt hγ' ?_)
    split_ifs with hd
    · exact hexc hd
    · exact hγ'

/-- The packed witness at fixed scales. Its input is a lower bound on the matrix exterior
value together with the scalar tail inequality. Its output is a restriction of one binary
tensor with the asserted two-sided weighted price for any placement in the closed unit ball. -/
theorem packedVandermonde_witness_at_scales [Infinite K]
    (P : PricedSpace K X) (i₀ : Fin d) (ξ : Fin (d * q) → K) (u : Fin d → X) (o : X)
    (hu : ∀ i, dist (u i) o ≤ 1) (θ : Fin q → ℝ) (hb : 0 < b) (a : ℝ)
    (β : ℝ) (hexc : d * budget θ b 1 - (budget θ b 1 - (-a / 2 + budget θ b 2 / 2)) < β)
    (hext : ((β + P.scale u * Real.log (d + 1) + d * Real.log 2 : ℝ) : EReal) ≤
      (b : EReal) * (exteriorValue P
        (rectVandermonde ξ 1 (d * q / 2)).transpose (u ∘ siteOf)
        (fun l => θ (finProdFinEquiv.symm l).2) - ((d * ∑ j, max (θ j) 0 : ℝ) : EReal))) :
    let V := fun _ : Fin d => retained θ b a
    let U := (packedExterior (rectVandermonde ξ 1 (d * q / 2)).transpose b).restrictIndex V
    U ≤ packedVandermondeBinary i₀ V ∧
      (β : EReal) ≤ P.weightedPrice u U (fun _ v => weight θ v.val) ∧
      P.weightedPrice u U (fun _ v => weight θ v.val) ≤
        ((d * budget θ b 1 : ℝ) : EReal) := by
  refine ⟨packedVandermonde_le_binary i₀ ξ _, ?_, weightedPrice_retained_le _ _ u o hu θ a⟩
  apply le_weightedPrice_retained _ _ u o hu θ a β (fun _ => hexc)
  apply (EReal.addLECancellable_coe (d * Real.log 2)).add_le_add_iff_right.1
  rw [← EReal.coe_add]
  exact hext.trans (exteriorValue_le_packed P _ u o hu θ hb)

end Cslib.Circuits
