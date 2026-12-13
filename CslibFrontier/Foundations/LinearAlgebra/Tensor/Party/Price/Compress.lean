/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.WeightedSum

/-!
# Compressing the alphabets of a tensor

**[OpenAI2026HamiltonianPermanent, proof of Theorem 11.2, "Compressing the row alphabet"].** Let
`t` be a tensor over the legs `0, …, d - 1` and `V p` an alphabet on the leg `p`. Write `t` as its
restriction `t̂` to the alphabets (`Cslib.PartyTensor.restrictLetters`) plus `d` tensors, one for
each possible first leg `i` carrying a letter outside `V i`. With every leg at a point `o`, such a
tensor costs nothing, so by transport its weighted price with the legs at `x` is at most
`∑_p legBound (d(x_p, o)) S_p`, the alphabet `S_p` being `V p` before `i`, the complement of
`V i` at `i`, and all letters after `i`. By the sum rule, if `t̂` has weighted price at most `β`
and the excluded terms at most `β'`, then `t` has weighted price at most
`max β β' + r(x) log (d + 1)` for the rate `r(x)` of the placement
(`Cslib.PartyTensor.PricedSpace.weightedPrice_le_of_restrictLetters`).
The paper takes the contrapositive: a large weighted price of `t` forces a large weighted price of
`t̂`.

## Main definitions

* `Cslib.PartyTensor.restrictLetters`: the restriction of the array to the letters in `V p`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 11.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.PartyTensor

variable {K : Type*} {I : Type}

/-- The array of `t` restricted to the letters in `V p` on each leg. -/
@[expose] noncomputable def restrictLetters (t : PartyTensor K I) [Zero K]
    (V : ∀ p, Finset (t.Index p)) : PartyTensor K I :=
  open Classical in t.withEntry fun x => if ∀ p, x p ∈ V p then t.entry x else 0

namespace PricedSpace

variable [Field K] {d : ℕ} {X : Type*} [PseudoMetricSpace X] (P : PricedSpace K X)

/-- A tensor whose array is zero has no nonzero sector. -/
private theorem weightedPrice_le_of_entry_eq_zero [Fintype I] [DecidableEq I] (z : I → X)
    (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) (ht : ∀ y, t.entry y = 0) (β : EReal) :
    P.weightedPrice z t wt ≤ β := by
  classical
  refine (P.weightedPrice_le_iff z t wt).mpr fun h hh w hw => ?_
  obtain ⟨x, hx⟩ := hw
  refine absurd ?_ hx
  have : (t ^ h).entry x = 0 := by
    change ∏ e : Fin h, t.entry (fun p => x p e) = 0
    exact prod_eq_zero (mem_univ ⟨0, hh⟩) (ht _)
  simp only [sector, withEntry_entry, this, ite_self]

/-- **Compressing the alphabets** [OpenAI2026HamiltonianPermanent, proof of Theorem 11.2]. If the
restriction of `t` to the alphabets `V p` has weighted price at most `β`, and each tensor whose
first letter outside the alphabets is on the leg `i` has the transport bound at most `β'`, then
`t` has weighted price at most `max β β' + r(x) log (d + 1)`. -/
theorem weightedPrice_le_of_restrictLetters (x : Fin d → X) (o : X)
    (t : PartyTensor K (Fin d)) (wt : ∀ p, t.Index p → ℝ) (V : ∀ p, Finset (t.Index p))
    {β β' : ℝ}
    (hhat : P.weightedPrice x (t.restrictLetters V) wt ≤ β)
    (hexc : ∀ i : Fin d,
      let S (p : Fin d) := if p < i then V p else if p = i then (V p)ᶜ else univ
      ∀ hS : ∀ p, (S p).Nonempty,
        ∑ p, legBound (dist (x p) o) (S p) (hS p) (wt p) ≤ β') :
    P.weightedPrice x t wt ≤ ((max β β' + P.scale x * Real.log (d + 1) : ℝ) : EReal) := by
  classical
  -- the pieces: the restriction, and the tensors whose first excluded letter is on the leg `i`
  let v : Fin (d + 1) → (∀ p, t.Index p) → K := Fin.cases (t.restrictLetters V).entry
    (fun i y => if (∀ p, p < i → y p ∈ V p) ∧ y i ∉ V i then t.entry y else 0)
  have hsum (y : ∀ p, t.Index p) : t.entry y = ∑ k, v k y := by
    rw [Fin.sum_univ_succ]
    simp only [v, Fin.cases_zero, Fin.cases_succ, restrictLetters, withEntry_entry]
    by_cases hall : ∀ p, y p ∈ V p
    · rw [ite_eq_left hall, sum_eq_zero fun i _ => ite_eq_right fun h => h.2 (hall i), add_zero]
    · rw [ite_eq_right hall, zero_add]
      push Not at hall
      have hfirst (i : Fin d) :
          ((∀ p, p < i → y p ∈ V p) ∧ y i ∉ V i) ↔ Fin.find (fun p => y p ∉ V p) hall = i := by
        rw [Fin.find_eq_iff]
        simp only [not_not, and_comm]
      simp [hfirst]
  have hv (i : Fin d) (y : ∀ p, t.Index p) :
      (t.withEntry (v i.succ)).entry y =
        if (∀ p, p < i → y p ∈ V p) ∧ y i ∉ V i then t.entry y else 0 := by
    rfl
  -- bounds on the pieces
  have hpiece (k : Fin (d + 1)) : P.weightedPrice x (t.withEntry (v k)) wt ≤ max β β' := by
    refine Fin.cases ?_ (fun i => ?_) k
    · exact hhat.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))
    · by_cases hz : ∀ y, (t.withEntry (v i.succ)).entry y = 0
      · exact P.weightedPrice_le_of_entry_eq_zero x (t.withEntry (v i.succ)) wt hz _
      push Not at hz
      obtain ⟨z, hz⟩ := hz
      let S (p : Fin d) := if p < i then V p else if p = i then (V p)ᶜ else univ
      have hsupp : ∀ y, (t.withEntry (v i.succ)).entry y ≠ 0 → ∀ p, y p ∈ S p := by
        intro y hy p
        have hy' : ((∀ p, p < i → y p ∈ V p) ∧ y i ∉ V i) := by
          by_contra h
          exact hy ((hv i y).trans (ite_eq_right h))
        change y p ∈ (if p < i then V p else if p = i then (V p)ᶜ else univ)
        split_ifs with h1 h2
        · exact hy'.1 p h1
        · subst h2
          exact mem_compl.2 hy'.2
        · exact mem_univ _
      have hS (p : Fin d) : (S p).Nonempty := ⟨z p, hsupp z hz p⟩
      refine (P.weightedPrice_le x (fun _ => o) (t.withEntry (v i.succ)) wt S hS hsupp
        (P.price_const o hz).le).trans ?_
      rw [zero_add]
      exact EReal.coe_le_coe_iff.2 ((hexc i hS).trans (le_max_right _ _))
  have h := P.weightedPrice_sum_le x t wt (Nat.le_add_left 1 d) v hpiece
  have hf : (fun y => ∑ k, v k y) = t.entry := funext fun y => (hsum y).symm
  rw [hf] at h
  refine h.trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_))
  push_cast
  ring

end PricedSpace

end Cslib.PartyTensor
